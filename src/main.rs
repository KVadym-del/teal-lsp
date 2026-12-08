use std::path::PathBuf;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("--version") | Some("-V") => {
            println!("teal-lsp {}", env!("CARGO_PKG_VERSION"));
        }
        Some("--help") | Some("-h") => {
            println!(
                "teal-lsp {}\n\nUSAGE:\n  teal-lsp [--stdio]        run the language server over stdio\n  teal-lsp check <files>    type-check files and print diagnostics",
                env!("CARGO_PKG_VERSION")
            );
        }
        Some("check") => {
            let files: Vec<PathBuf> = args[1..].iter().map(PathBuf::from).collect();
            let errors = teal_lsp::check_files(&files);
            std::process::exit(if errors > 0 { 1 } else { 0 });
        }
        _ => {
            if let Err(e) = teal_lsp::server::run() {
                eprintln!("teal-lsp: {e}");
                std::process::exit(1);
            }
        }
    }
}
