//! Type checker regression tests, run against in-memory modules.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use teal_lsp::check::{Analysis, Host};

struct Files {
    root: PathBuf,
    files: HashMap<PathBuf, Rc<str>>,
}

impl Files {
    fn new(files: &[(&str, &str)]) -> Self {
        let root = std::env::temp_dir().join("teal-lsp-tests");
        let files = files
            .iter()
            .map(|(name, text)| (root.join(name), Rc::from(*text)))
            .collect();
        Files { root, files }
    }

    /// Diagnostics of `name`, as `line:col: message` (1-based).
    fn check(&self, name: &str) -> Vec<String> {
        let mut an = Analysis::new(self, teal_lsp::stdlib_path());
        let path = self.root.join(name);
        an.load(self, &path).expect("module loads");
        let m = an.module(&path).expect("module analyzed");
        m.diagnostics
            .iter()
            .map(|d| {
                let (line, col) = teal_lsp::line_col(&m.text, d.span.start);
                format!("{line}:{col}: {}", d.msg)
            })
            .collect()
    }
}

impl Host for Files {
    fn read_file(&self, path: &Path) -> Option<Rc<str>> {
        self.files.get(path).cloned()
    }

    fn resolve_module(&self, name: &str, _from: &Path) -> Option<PathBuf> {
        let rel = name.replace('.', "/");
        [format!("{rel}.tl"), format!("{rel}.d.tl")]
            .into_iter()
            .map(|f| self.root.join(f))
            .find(|p| self.files.contains_key(p))
    }

    fn find_global(&self, _name: &str) -> Option<PathBuf> {
        None
    }
}

const FFI: &str = "local record ffi
   record CData
   end
   new: function(string): CData
end
return ffi
";

/// A local type alias can refer to a nested type of a module stored in a
/// local declared earlier in the same block.
#[test]
fn type_alias_through_required_module() {
    let files = Files::new(&[
        ("ffi.d.tl", FFI),
        (
            "main.tl",
            "local ffi = require(\"ffi\")
local type CData = ffi.CData
local record Lib
   open: function(string): CData
   close: function(CData)
end
function Lib.extra(x: integer): string
   return tostring(x)
end
local lib: Lib = { open = ffi.new, close = print }
lib.close(lib.open(\"x\"))
print(Lib.extra(1))
",
        ),
    ]);
    assert_eq!(files.check("main.tl"), Vec::<String>::new());
}

#[test]
fn deferred_types_still_report_errors() {
    let files = Files::new(&[
        ("ffi.d.tl", FFI),
        (
            "main.tl",
            "local ffi = require(\"ffi\")
local type CData = ffi.CData
local type Bad = ffi.Nope
local record Lib
   close: function(CData)
end
local lib: Lib = { close = print }
lib.close(1)
print(Bad)
",
        ),
    ]);
    assert_eq!(
        files.check("main.tl"),
        vec![
            "3:22: unknown type ffi.Nope",
            "8:11: argument 1: got integer, expected CData",
        ]
    );
}

/// Types that do not depend on locals are still hoisted.
#[test]
fn types_are_hoisted() {
    let files = Files::new(&[(
        "main.tl",
        "local function f(p: Point): number
   return p.x
end
local record Point
   x: number
end
print(f({ x = 1 }))
",
    )]);
    assert_eq!(files.check("main.tl"), Vec::<String>::new());
}
