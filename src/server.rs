//! The LSP server: stdio transport, document sync, debounced analysis and
//! request dispatch.

use std::collections::HashMap;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::Duration;

use crossbeam_channel::RecvTimeoutError;
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, RequestId, Response};
use lsp_types::notification::Notification as _;
use lsp_types::request::Request as _;
use lsp_types::*;
use serde_json::Value;

use crate::check::{Analysis, ModId, Severity};
use crate::ide::line_index::{str_units, Encoding, LineIndex};
use crate::ide::{self, ItemKind, SymKind};
use crate::project::{collect_tl_files, norm_path, Workspace};
use crate::syntax::Span;

const DEBOUNCE: Duration = Duration::from_millis(200);

struct Doc {
    uri: Url,
    version: i32,
    text: String,
}

pub struct Server {
    conn: Connection,
    ws: Workspace,
    docs: HashMap<PathBuf, Doc>,
    enc: Encoding,
    stdlib: PathBuf,
    /// Analysis of the open documents (and their dependencies).
    an: Option<Analysis>,
    /// Analysis of the whole workspace (for references / rename / symbols).
    full: Option<Analysis>,
    dirty: bool,
    published: HashMap<Url, u64>,
}

pub fn run() -> Result<(), Box<dyn std::error::Error + Sync + Send>> {
    let (conn, io) = Connection::stdio();
    let (id, params) = conn.initialize_start()?;
    let init: InitializeParams = serde_json::from_value(params)?;

    let utf8 = init
        .capabilities
        .general
        .as_ref()
        .and_then(|g| g.position_encodings.as_ref())
        .is_some_and(|encs| encs.contains(&PositionEncodingKind::UTF8));
    let enc = if utf8 {
        Encoding::Utf8
    } else {
        Encoding::Utf16
    };

    let mut roots: Vec<PathBuf> = Vec::new();
    if let Some(folders) = &init.workspace_folders {
        roots.extend(folders.iter().filter_map(|f| f.uri.to_file_path().ok()));
    }
    #[allow(deprecated)]
    if roots.is_empty() {
        if let Some(p) = init.root_uri.as_ref().and_then(|u| u.to_file_path().ok()) {
            roots.push(p);
        }
    }

    let caps = ServerCapabilities {
        position_encoding: Some(if utf8 {
            PositionEncodingKind::UTF8
        } else {
            PositionEncodingKind::UTF16
        }),
        text_document_sync: Some(TextDocumentSyncCapability::Options(
            TextDocumentSyncOptions {
                open_close: Some(true),
                change: Some(TextDocumentSyncKind::INCREMENTAL),
                save: Some(TextDocumentSyncSaveOptions::Supported(true)),
                ..Default::default()
            },
        )),
        hover_provider: Some(HoverProviderCapability::Simple(true)),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![".".into(), ":".into(), "\"".into(), "'".into()]),
            resolve_provider: Some(false),
            ..Default::default()
        }),
        signature_help_provider: Some(SignatureHelpOptions {
            trigger_characters: Some(vec!["(".into(), ",".into()]),
            retrigger_characters: None,
            work_done_progress_options: Default::default(),
        }),
        definition_provider: Some(OneOf::Left(true)),
        type_definition_provider: Some(TypeDefinitionProviderCapability::Simple(true)),
        references_provider: Some(OneOf::Left(true)),
        document_highlight_provider: Some(OneOf::Left(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        workspace_symbol_provider: Some(OneOf::Left(true)),
        rename_provider: Some(OneOf::Right(RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: Default::default(),
        })),
        inlay_hint_provider: Some(OneOf::Left(true)),
        workspace: Some(WorkspaceServerCapabilities {
            workspace_folders: Some(WorkspaceFoldersServerCapabilities {
                supported: Some(true),
                change_notifications: Some(OneOf::Left(true)),
            }),
            file_operations: None,
        }),
        ..Default::default()
    };
    let result = serde_json::json!({
        "capabilities": caps,
        "serverInfo": { "name": "teal-lsp", "version": env!("CARGO_PKG_VERSION") },
    });
    conn.initialize_finish(id, result)?;

    let watch = init
        .capabilities
        .workspace
        .as_ref()
        .and_then(|w| w.did_change_watched_files.as_ref())
        .and_then(|d| d.dynamic_registration)
        .unwrap_or(false);

    let mut server = Server {
        conn,
        ws: Workspace::new(roots),
        docs: HashMap::new(),
        enc,
        stdlib: crate::stdlib_path(),
        an: None,
        full: None,
        dirty: false,
        published: HashMap::new(),
    };
    if watch {
        server.register_watchers();
    }
    server.main_loop()?;
    drop(server);
    io.join()?;
    Ok(())
}

impl Server {
    fn register_watchers(&self) {
        let opts = DidChangeWatchedFilesRegistrationOptions {
            watchers: vec![
                FileSystemWatcher {
                    glob_pattern: GlobPattern::String("**/*.tl".into()),
                    kind: None,
                },
                FileSystemWatcher {
                    glob_pattern: GlobPattern::String("**/tlconfig.lua".into()),
                    kind: None,
                },
            ],
        };
        let params = RegistrationParams {
            registrations: vec![Registration {
                id: "teal-lsp-watch".into(),
                method: "workspace/didChangeWatchedFiles".into(),
                register_options: serde_json::to_value(opts).ok(),
            }],
        };
        let req = Request::new(
            RequestId::from("teal-lsp/register".to_string()),
            "client/registerCapability".into(),
            params,
        );
        let _ = self.conn.sender.send(Message::Request(req));
    }

    fn main_loop(&mut self) -> Result<(), Box<dyn std::error::Error + Sync + Send>> {
        loop {
            let msg = if self.dirty {
                match self.conn.receiver.recv_timeout(DEBOUNCE) {
                    Ok(m) => Some(m),
                    Err(RecvTimeoutError::Timeout) => None,
                    Err(RecvTimeoutError::Disconnected) => return Ok(()),
                }
            } else {
                match self.conn.receiver.recv() {
                    Ok(m) => Some(m),
                    Err(_) => return Ok(()),
                }
            };
            match msg {
                None => self.refresh(),
                Some(Message::Request(req)) => {
                    if self.conn.handle_shutdown(&req)? {
                        return Ok(());
                    }
                    self.handle_request(req);
                }
                Some(Message::Notification(n)) => {
                    if n.method == "exit" {
                        return Ok(());
                    }
                    self.handle_notification(n);
                }
                Some(Message::Response(_)) => {}
            }
        }
    }

    // ------------------------------------------------------------- analysis

    /// Re-analyzes open documents and publishes diagnostics.
    fn refresh(&mut self) {
        self.dirty = false;
        self.full = None;
        let result = catch_unwind(AssertUnwindSafe(|| self.analyze_open()));
        match result {
            Ok(an) => {
                self.an = Some(an);
                self.publish_all();
            }
            Err(_) => {
                self.an = None;
                eprintln!("teal-lsp: internal error during analysis");
            }
        }
    }

    fn analyze_open(&self) -> Analysis {
        let mut an = Analysis::new(&self.ws, self.stdlib.clone());
        let mut paths: Vec<&PathBuf> = self.docs.keys().filter(|p| is_teal(p)).collect();
        paths.sort();
        for p in paths {
            an.load(&self.ws, p);
        }
        an
    }

    fn ensure_analysis(&mut self) {
        if self.dirty || self.an.is_none() {
            self.refresh();
        }
    }

    fn ensure_full(&mut self) {
        self.ensure_analysis();
        if self.full.is_some() {
            return;
        }
        let result = catch_unwind(AssertUnwindSafe(|| {
            let mut an = self.analyze_open();
            let mut files = Vec::new();
            for r in &self.ws.roots {
                collect_tl_files(r, &mut files, 12);
            }
            for f in files {
                an.load(&self.ws, &f);
            }
            an
        }));
        self.full = result.ok();
    }

    fn publish_all(&mut self) {
        let Some(an) = &self.an else { return };
        let mut notes = Vec::new();
        for (path, doc) in &self.docs {
            let Some(m) = an.module(path) else { continue };
            let li = LineIndex::new(&m.text, self.enc);
            let mut diags: Vec<&crate::check::Diag> = m.diagnostics.iter().collect();
            diags.sort_by_key(|d| (d.span.start, d.span.end));
            let diagnostics: Vec<Diagnostic> = diags
                .into_iter()
                .map(|d| Diagnostic {
                    range: range(&li, d.span),
                    severity: Some(match d.severity {
                        Severity::Error => DiagnosticSeverity::ERROR,
                        Severity::Warning => DiagnosticSeverity::WARNING,
                        Severity::Hint => DiagnosticSeverity::HINT,
                    }),
                    source: Some("teal".into()),
                    message: d.msg.clone(),
                    tags: d.unnecessary.then(|| vec![DiagnosticTag::UNNECESSARY]),
                    ..Default::default()
                })
                .collect();
            let hash = {
                use std::hash::{Hash, Hasher};
                let mut h = std::collections::hash_map::DefaultHasher::new();
                for d in &diagnostics {
                    d.message.hash(&mut h);
                    (
                        d.range.start.line,
                        d.range.start.character,
                        d.range.end.line,
                        d.range.end.character,
                    )
                        .hash(&mut h);
                }
                h.finish()
            };
            if self.published.get(&doc.uri) == Some(&hash) {
                continue;
            }
            self.published.insert(doc.uri.clone(), hash);
            notes.push(PublishDiagnosticsParams {
                uri: doc.uri.clone(),
                diagnostics,
                version: Some(doc.version),
            });
        }
        for p in notes {
            self.notify::<notification::PublishDiagnostics>(p);
        }
    }

    fn notify<N: notification::Notification>(&self, params: N::Params) {
        let n = Notification::new(N::METHOD.to_string(), params);
        let _ = self.conn.sender.send(Message::Notification(n));
    }

    // ------------------------------------------------------------- notifications

    fn handle_notification(&mut self, n: Notification) {
        match n.method.as_str() {
            notification::DidOpenTextDocument::METHOD => {
                let Ok(p) = serde_json::from_value::<DidOpenTextDocumentParams>(n.params) else {
                    return;
                };
                let path = uri_path(&p.text_document.uri);
                self.ws
                    .set_overlay(&path, Rc::from(p.text_document.text.as_str()));
                self.docs.insert(
                    path,
                    Doc {
                        uri: p.text_document.uri,
                        version: p.text_document.version,
                        text: p.text_document.text,
                    },
                );
                self.dirty = true;
            }
            notification::DidChangeTextDocument::METHOD => {
                let Ok(p) = serde_json::from_value::<DidChangeTextDocumentParams>(n.params) else {
                    return;
                };
                let path = uri_path(&p.text_document.uri);
                let enc = self.enc;
                let Some(doc) = self.docs.get_mut(&path) else {
                    return;
                };
                for change in p.content_changes {
                    match change.range {
                        Some(r) => {
                            let li = LineIndex::new(&doc.text, enc);
                            let s = li.offset(r.start.line, r.start.character) as usize;
                            let e = li.offset(r.end.line, r.end.character) as usize;
                            let (s, e) = (s.min(e), e.max(s).min(doc.text.len()));
                            doc.text.replace_range(s..e, &change.text);
                        }
                        None => doc.text = change.text,
                    }
                }
                doc.version = p.text_document.version;
                let text: Rc<str> = Rc::from(doc.text.as_str());
                self.ws.set_overlay(&path, text);
                self.dirty = true;
            }
            notification::DidCloseTextDocument::METHOD => {
                let Ok(p) = serde_json::from_value::<DidCloseTextDocumentParams>(n.params) else {
                    return;
                };
                let path = uri_path(&p.text_document.uri);
                self.docs.remove(&path);
                self.ws.remove_overlay(&path);
                self.published.remove(&p.text_document.uri);
                self.notify::<notification::PublishDiagnostics>(PublishDiagnosticsParams {
                    uri: p.text_document.uri,
                    diagnostics: Vec::new(),
                    version: None,
                });
                self.dirty = true;
            }
            notification::DidSaveTextDocument::METHOD => {
                let Ok(p) = serde_json::from_value::<DidSaveTextDocumentParams>(n.params) else {
                    return;
                };
                let path = uri_path(&p.text_document.uri);
                self.ws.file_changed(&path);
                self.dirty = true;
            }
            notification::DidChangeWatchedFiles::METHOD => {
                let Ok(p) = serde_json::from_value::<DidChangeWatchedFilesParams>(n.params) else {
                    return;
                };
                for c in p.changes {
                    self.ws.file_changed(&uri_path(&c.uri));
                }
                self.dirty = true;
            }
            notification::DidChangeWorkspaceFolders::METHOD => {
                let Ok(p) = serde_json::from_value::<DidChangeWorkspaceFoldersParams>(n.params)
                else {
                    return;
                };
                let mut roots = self.ws.roots.clone();
                for r in p.event.removed {
                    let path = uri_path(&r.uri);
                    roots.retain(|x| *x != path);
                }
                for a in p.event.added {
                    roots.push(uri_path(&a.uri));
                }
                self.ws.set_roots(roots);
                self.dirty = true;
            }
            _ => {}
        }
    }

    // ------------------------------------------------------------- requests

    fn handle_request(&mut self, req: Request) {
        let id = req.id.clone();
        let method = req.method.clone();
        self.ensure_analysis();
        let result = catch_unwind(AssertUnwindSafe(|| self.dispatch(req)));
        let resp = match result {
            Ok(Ok(v)) => Response {
                id,
                result: Some(v),
                error: None,
            },
            Ok(Err((code, msg))) => Response::new_err(id, code as i32, msg),
            Err(_) => {
                eprintln!("teal-lsp: internal error while handling {method}");
                self.an = None;
                self.full = None;
                Response::new_err(
                    id,
                    ErrorCode::InternalError as i32,
                    format!("internal error in {method}"),
                )
            }
        };
        let _ = self.conn.sender.send(Message::Response(resp));
    }

    fn dispatch(&mut self, req: Request) -> Result<Value, (ErrorCode, String)> {
        fn params<P: serde::de::DeserializeOwned>(v: Value) -> Result<P, (ErrorCode, String)> {
            serde_json::from_value(v).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))
        }
        fn ok<T: serde::Serialize>(v: T) -> Result<Value, (ErrorCode, String)> {
            Ok(serde_json::to_value(v).unwrap_or(Value::Null))
        }
        match req.method.as_str() {
            request::HoverRequest::METHOD => ok(self.hover(params(req.params)?)),
            request::GotoDefinition::METHOD => ok(self.definition(params(req.params)?)),
            request::GotoTypeDefinition::METHOD => ok(self.type_definition(params(req.params)?)),
            request::References::METHOD => ok(self.references(params(req.params)?)),
            request::DocumentHighlightRequest::METHOD => ok(self.highlight(params(req.params)?)),
            request::DocumentSymbolRequest::METHOD => {
                ok(self.document_symbols(params(req.params)?))
            }
            request::WorkspaceSymbolRequest::METHOD => {
                ok(self.workspace_symbols(params(req.params)?))
            }
            request::Completion::METHOD => ok(self.completion(params(req.params)?)),
            request::SignatureHelpRequest::METHOD => ok(self.signature_help(params(req.params)?)),
            request::PrepareRenameRequest::METHOD => ok(self.prepare_rename(params(req.params)?)),
            request::Rename::METHOD => self.rename(params(req.params)?).and_then(ok),
            request::InlayHintRequest::METHOD => ok(self.inlay_hints(params(req.params)?)),
            _ => Err((
                ErrorCode::MethodNotFound,
                format!("unhandled method {}", req.method),
            )),
        }
    }

    /// Module and byte offset for a document position in the given analysis.
    fn locate(&self, an: &Analysis, uri: &Url, pos: Position) -> Option<(ModId, u32)> {
        let path = uri_path(uri);
        let m = an.module_id(&path)?;
        let li = LineIndex::new(&an.modules[m as usize].text, self.enc);
        Some((m, li.offset(pos.line, pos.character)))
    }

    fn location(&self, an: &Analysis, m: ModId, span: Span) -> Option<Location> {
        let info = &an.modules[m as usize];
        let uri = path_uri(&info.path)?;
        let li = LineIndex::new(&info.text, self.enc);
        Some(Location {
            uri,
            range: range(&li, span),
        })
    }

    fn def_locations(&self, an: &Analysis, def: crate::check::DefId) -> Option<Location> {
        let d = &an.defs[def as usize];
        if d.span.is_empty() {
            return None;
        }
        self.location(an, d.module, d.span)
    }

    fn hover(&self, p: HoverParams) -> Option<Hover> {
        let an = self.an.as_ref()?;
        let (m, off) = self.locate(
            an,
            &p.text_document_position_params.text_document.uri,
            p.text_document_position_params.position,
        )?;
        let (span, md) = ide::hover(an, m, off)?;
        let li = LineIndex::new(&an.modules[m as usize].text, self.enc);
        Some(Hover {
            contents: HoverContents::Markup(MarkupContent {
                kind: MarkupKind::Markdown,
                value: md,
            }),
            range: Some(range(&li, span)),
        })
    }

    fn definition(&self, p: GotoDefinitionParams) -> Option<GotoDefinitionResponse> {
        let an = self.an.as_ref()?;
        let tdp = &p.text_document_position_params;
        let (m, off) = self.locate(an, &tdp.text_document.uri, tdp.position)?;
        if let Some((_, _, Some(path))) = ide::require_at(an, m, off) {
            let uri = path_uri(&path)?;
            return Some(GotoDefinitionResponse::Scalar(Location {
                uri,
                range: Range::default(),
            }));
        }
        let (def, _) = ide::def_at(an, m, off)?;
        Some(GotoDefinitionResponse::Scalar(self.def_locations(an, def)?))
    }

    fn type_definition(
        &self,
        p: request::GotoTypeDefinitionParams,
    ) -> Option<GotoDefinitionResponse> {
        let an = self.an.as_ref()?;
        let tdp = &p.text_document_position_params;
        let (m, off) = self.locate(an, &tdp.text_document.uri, tdp.position)?;
        let (def, _) = ide::def_at(an, m, off)?;
        let tdef = ide::type_def(an, def)?;
        Some(GotoDefinitionResponse::Scalar(
            self.def_locations(an, tdef)?,
        ))
    }

    fn references(&mut self, p: ReferenceParams) -> Option<Vec<Location>> {
        self.ensure_full();
        let an = self.full.as_ref()?;
        let tdp = &p.text_document_position;
        let (m, off) = self.locate(an, &tdp.text_document.uri, tdp.position)?;
        let (def, _) = ide::def_at(an, m, off)?;
        let refs = ide::references(an, def, p.context.include_declaration);
        Some(
            refs.into_iter()
                .filter_map(|(m, s, _)| self.location(an, m, s))
                .collect(),
        )
    }

    fn highlight(&self, p: DocumentHighlightParams) -> Option<Vec<DocumentHighlight>> {
        let an = self.an.as_ref()?;
        let tdp = &p.text_document_position_params;
        let (m, off) = self.locate(an, &tdp.text_document.uri, tdp.position)?;
        let (def, _) = ide::def_at(an, m, off)?;
        let li = LineIndex::new(&an.modules[m as usize].text, self.enc);
        Some(
            ide::references(an, def, true)
                .into_iter()
                .filter(|(mm, _, _)| *mm == m)
                .map(|(_, s, k)| DocumentHighlight {
                    range: range(&li, s),
                    kind: Some(match k {
                        crate::check::RefKind::Read => DocumentHighlightKind::READ,
                        _ => DocumentHighlightKind::WRITE,
                    }),
                })
                .collect(),
        )
    }

    fn document_symbols(&self, p: DocumentSymbolParams) -> Option<DocumentSymbolResponse> {
        let path = uri_path(&p.text_document.uri);
        let (text, ast) = match self.an.as_ref().and_then(|an| an.module(&path)) {
            Some(m) => (m.text.to_string(), m.ast.clone()),
            None => {
                let text = self.docs.get(&path).map(|d| d.text.clone())?;
                let ast = Rc::new(crate::syntax::parse(&text).block);
                (text, ast)
            }
        };
        let li = LineIndex::new(&text, self.enc);
        #[allow(deprecated)]
        fn conv(li: &LineIndex, s: ide::Symbol) -> DocumentSymbol {
            let range = range(li, s.range);
            let mut sel = self::range(li, s.selection);
            if sel.start < range.start || sel.end > range.end {
                sel = range;
            }
            DocumentSymbol {
                name: if s.name.is_empty() {
                    "?".into()
                } else {
                    s.name
                },
                detail: s.detail,
                kind: match s.kind {
                    SymKind::Function => SymbolKind::FUNCTION,
                    SymKind::Method => SymbolKind::METHOD,
                    SymKind::Variable => SymbolKind::VARIABLE,
                    SymKind::Constant => SymbolKind::CONSTANT,
                    SymKind::Record => SymbolKind::STRUCT,
                    SymKind::Interface => SymbolKind::INTERFACE,
                    SymKind::Enum => SymbolKind::ENUM,
                    SymKind::TypeAlias => SymbolKind::TYPE_PARAMETER,
                    SymKind::Field => SymbolKind::FIELD,
                    SymKind::EnumMember => SymbolKind::ENUM_MEMBER,
                },
                tags: None,
                deprecated: None,
                range,
                selection_range: sel,
                children: Some(s.children.into_iter().map(|c| conv(li, c)).collect()),
            }
        }
        Some(DocumentSymbolResponse::Nested(
            ide::document_symbols(&ast.stmts)
                .into_iter()
                .map(|s| conv(&li, s))
                .collect(),
        ))
    }

    fn workspace_symbols(&mut self, p: WorkspaceSymbolParams) -> Option<Vec<SymbolInformation>> {
        self.ensure_full();
        let an = self.full.as_ref()?;
        let mut out = Vec::new();
        for def in ide::workspace_symbols(an, &p.query) {
            let d = &an.defs[def as usize];
            let Some(location) = self.def_locations(an, def) else {
                continue;
            };
            let kind = match (&d.kind, &d.ty) {
                (_, crate::check::Type::TypeDecl(_)) => SymbolKind::STRUCT,
                (_, crate::check::Type::Function(_)) => SymbolKind::FUNCTION,
                _ => SymbolKind::VARIABLE,
            };
            #[allow(deprecated)]
            out.push(SymbolInformation {
                name: d.name.to_string(),
                kind,
                tags: None,
                deprecated: None,
                location,
                container_name: d.container.as_ref().map(|c| c.to_string()),
            });
        }
        Some(out)
    }

    fn completion(&self, p: CompletionParams) -> Option<CompletionResponse> {
        let an = self.an.as_ref()?;
        let tdp = &p.text_document_position;
        let (m, off) = self.locate(an, &tdp.text_document.uri, tdp.position)?;
        let path = an.modules[m as usize].path.clone();
        let ws = &self.ws;
        let modules = move || {
            ws.module_names(&path)
                .into_iter()
                .map(|(n, _)| n)
                .collect::<Vec<_>>()
        };
        let items = ide::completion(an, m, off, &modules);
        let items = items
            .into_iter()
            .map(|it| {
                let documentation = it.def.and_then(|d| ide::doc_comment(an, d)).map(|doc| {
                    Documentation::MarkupContent(MarkupContent {
                        kind: MarkupKind::Markdown,
                        value: doc,
                    })
                });
                CompletionItem {
                    sort_text: Some(format!("{}{}", it.rank, it.label)),
                    kind: Some(match it.kind {
                        ItemKind::Variable => CompletionItemKind::VARIABLE,
                        ItemKind::Function => CompletionItemKind::FUNCTION,
                        ItemKind::Method => CompletionItemKind::METHOD,
                        ItemKind::Field => CompletionItemKind::FIELD,
                        ItemKind::Record => CompletionItemKind::STRUCT,
                        ItemKind::Interface => CompletionItemKind::INTERFACE,
                        ItemKind::Enum => CompletionItemKind::ENUM,
                        ItemKind::TypeAlias => CompletionItemKind::TYPE_PARAMETER,
                        ItemKind::Keyword => CompletionItemKind::KEYWORD,
                        ItemKind::Module => CompletionItemKind::MODULE,
                        ItemKind::EnumMember => CompletionItemKind::ENUM_MEMBER,
                    }),
                    detail: it.detail,
                    documentation,
                    insert_text: it.insert,
                    label: it.label,
                    ..Default::default()
                }
            })
            .collect();
        Some(CompletionResponse::List(CompletionList {
            is_incomplete: false,
            items,
        }))
    }

    fn signature_help(&self, p: SignatureHelpParams) -> Option<lsp_types::SignatureHelp> {
        let an = self.an.as_ref()?;
        let tdp = &p.text_document_position_params;
        let (m, off) = self.locate(an, &tdp.text_document.uri, tdp.position)?;
        let sh = ide::signature_help(an, m, off)?;
        let enc = self.enc;
        let signatures = sh
            .signatures
            .into_iter()
            .map(|s| {
                let params = s
                    .params
                    .iter()
                    .map(|&(a, b)| ParameterInformation {
                        label: ParameterLabel::LabelOffsets([
                            str_units(&s.label[..a], enc),
                            str_units(&s.label[..b], enc),
                        ]),
                        documentation: None,
                    })
                    .collect();
                SignatureInformation {
                    label: s.label,
                    documentation: s.doc.map(Documentation::String),
                    parameters: Some(params),
                    active_parameter: None,
                }
            })
            .collect();
        Some(lsp_types::SignatureHelp {
            signatures,
            active_signature: Some(sh.active_signature as u32),
            active_parameter: Some(sh.active_param as u32),
        })
    }

    fn prepare_rename(&self, p: TextDocumentPositionParams) -> Option<PrepareRenameResponse> {
        let an = self.an.as_ref()?;
        let (m, off) = self.locate(an, &p.text_document.uri, p.position)?;
        let (def, span) = ide::def_at(an, m, off)?;
        let d = &an.defs[def as usize];
        if an.modules[d.module as usize].is_builtin || d.span.is_empty() {
            return None;
        }
        let li = LineIndex::new(&an.modules[m as usize].text, self.enc);
        Some(PrepareRenameResponse::Range(range(&li, span)))
    }

    fn rename(&mut self, p: RenameParams) -> Result<Option<WorkspaceEdit>, (ErrorCode, String)> {
        if !ide::is_valid_identifier(&p.new_name) {
            return Err((
                ErrorCode::InvalidParams,
                format!("'{}' is not a valid identifier", p.new_name),
            ));
        }
        self.ensure_full();
        let Some(an) = self.full.as_ref() else {
            return Ok(None);
        };
        let tdp = &p.text_document_position;
        let Some((m, off)) = self.locate(an, &tdp.text_document.uri, tdp.position) else {
            return Ok(None);
        };
        let Some((def, _)) = ide::def_at(an, m, off) else {
            return Ok(None);
        };
        let d = &an.defs[def as usize];
        if an.modules[d.module as usize].is_builtin {
            return Err((
                ErrorCode::InvalidRequest,
                "cannot rename a standard library definition".into(),
            ));
        }
        let mut changes: HashMap<Url, Vec<TextEdit>> = HashMap::new();
        for (mm, span, _) in ide::references(an, def, true) {
            let info = &an.modules[mm as usize];
            if info.is_builtin || an.modules[mm as usize].text[span.range()] != *d.name {
                continue;
            }
            let Some(uri) = path_uri(&info.path) else {
                continue;
            };
            let li = LineIndex::new(&info.text, self.enc);
            changes.entry(uri).or_default().push(TextEdit {
                range: range(&li, span),
                new_text: p.new_name.clone(),
            });
        }
        Ok(Some(WorkspaceEdit {
            changes: Some(changes),
            ..Default::default()
        }))
    }

    fn inlay_hints(&self, p: InlayHintParams) -> Option<Vec<InlayHint>> {
        let an = self.an.as_ref()?;
        let path = uri_path(&p.text_document.uri);
        let m = an.module(&path)?;
        let li = LineIndex::new(&m.text, self.enc);
        let start = li.offset(p.range.start.line, p.range.start.character);
        let end = li.offset(p.range.end.line, p.range.end.character);
        Some(
            m.inlays
                .iter()
                .filter(|(o, _)| *o >= start && *o <= end)
                .map(|(o, label)| {
                    let (line, character) = li.position(*o);
                    InlayHint {
                        position: Position { line, character },
                        label: InlayHintLabel::String(label.clone()),
                        kind: Some(InlayHintKind::TYPE),
                        text_edits: None,
                        tooltip: None,
                        padding_left: Some(false),
                        padding_right: Some(false),
                        data: None,
                    }
                })
                .collect(),
        )
    }
}

fn is_teal(p: &Path) -> bool {
    p.extension().is_some_and(|e| e == "tl")
}

fn range(li: &LineIndex, s: Span) -> Range {
    let (l1, c1) = li.position(s.start);
    let (l2, c2) = li.position(s.end);
    Range {
        start: Position {
            line: l1,
            character: c1,
        },
        end: Position {
            line: l2,
            character: c2,
        },
    }
}

fn uri_path(uri: &Url) -> PathBuf {
    match uri.to_file_path() {
        Ok(p) => norm_path(&p),
        Err(_) => PathBuf::from(uri.as_str()),
    }
}

fn path_uri(p: &Path) -> Option<Url> {
    Url::from_file_path(p).ok()
}
