//! A language server for Teal.

pub mod check;
pub mod ide;
pub mod project;
pub mod server;
pub mod syntax;

use std::path::{Path, PathBuf};

/// Path under which the bundled standard library definitions are exposed
/// (so "go to definition" can open them).
pub fn stdlib_path() -> PathBuf {
    let dir = std::env::temp_dir().join("teal-lsp");
    let path = dir.join("stdlib.d.tl");
    let up_to_date = std::fs::read_to_string(&path)
        .map(|s| s == check::STDLIB)
        .unwrap_or(false);
    if !up_to_date {
        let _ = std::fs::create_dir_all(&dir);
        let _ = std::fs::write(&path, check::STDLIB);
    }
    project::norm_path(&path)
}

/// Formats a byte offset as 1-based `line:col` (columns in characters).
pub fn line_col(text: &str, offset: u32) -> (usize, usize) {
    let offset = (offset as usize).min(text.len());
    let before = &text[..offset];
    let line = before.matches('\n').count() + 1;
    let line_start = before.rfind('\n').map(|p| p + 1).unwrap_or(0);
    (line, text[line_start..offset].chars().count() + 1)
}

/// Runs a batch check of `files` and prints diagnostics in `tl check` style.
/// Returns the number of errors.
pub fn check_files(files: &[PathBuf]) -> usize {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let ws = project::Workspace::new(vec![cwd.clone()]);
    let mut an = check::Analysis::new(&ws, stdlib_path());
    let mut errors = 0;
    for f in files {
        let abs = project::norm_path(&cwd.join(f));
        let Some(id) = an.load(&ws, &abs) else {
            eprintln!("cannot read {}", f.display());
            errors += 1;
            continue;
        };
        let m = &an.modules[id as usize];
        let mut diags = m.diagnostics.clone();
        diags.sort_by_key(|d| d.span.start);
        let shown = display_path(f);
        for d in &diags {
            let (l, c) = line_col(&m.text, d.span.start);
            let sev = match d.severity {
                check::Severity::Error => {
                    errors += 1;
                    "error"
                }
                check::Severity::Warning => "warning",
                check::Severity::Hint => "hint",
            };
            println!("{shown}:{l}:{c}: {sev}: {}", d.msg);
        }
    }
    errors
}

fn display_path(p: &Path) -> String {
    p.display().to_string()
}
