use teal_lsp::syntax::parse;

fn assert_parses(name: &str, src: &str) {
    let r = parse(src);
    if !r.errors.is_empty() {
        let mut msg = format!("{} syntax errors in {name}:\n", r.errors.len());
        for (span, e) in r.errors.iter().take(20) {
            let line = src[..span.start as usize].matches('\n').count() + 1;
            msg += &format!("  line {line}: {e}\n");
        }
        panic!("{msg}");
    }
}

#[test]
fn stdlib_parses() {
    assert_parses("stdlib.d.tl", include_str!("../src/check/stdlib.d.tl"));
    assert_parses("prelude.d.tl", include_str!("../src/check/prelude.d.tl"));
}

/// Set TEAL_CORPUS to a directory (e.g. the luarocks share dir holding tl.tl)
/// to parse every `.tl` file in it.
#[test]
fn corpus_parses() {
    let Ok(dir) = std::env::var("TEAL_CORPUS") else {
        return;
    };
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|e| e == "tl") {
            let src = std::fs::read_to_string(&path).unwrap();
            assert_parses(&path.display().to_string(), &src);
        }
    }
}
