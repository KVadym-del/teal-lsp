# teal-lsp

A language server for [Teal](https://github.com/teal-language/tl), written in
Rust.

> This project was written entirely by AI. Expect rough edges and

## Features

- **Diagnostics**: syntax errors and type errors, worded like `tl check`
  (`in local declaration: x: got A, expected B`, `wrong number of arguments`,
  `unknown variable`, `unused variable`, ...).
- **Hover** with types and `---` doc comments.
- **Completion**: record fields and methods after `.`/`:`, variables in scope,
  keywords, and module names inside `require("...")`.
- **Signature help** for function calls.
- **Go to definition / type definition**, including from `require("mod")` to
  the module file and into the standard library.
- **Find references**, **document highlight** and **rename**, across the
  workspace.
- **Document and workspace symbols**.
- **Inlay hints** with the inferred type of local variables.

Under the hood it has its own error-tolerant parser for the Teal 0.24 grammar
(records, interfaces, enums, generics, `where` clauses, macroexp, attributes)
and its own type checker with flow typing (`is` narrowing, `assert`, early
returns). It follows `require` into other files and reads `tlconfig.lua`
(`source_dir`, `include_dir`, `global_env_def`).

## Building

Requires a recent stable Rust toolchain.

```sh
cargo build --release
```

The binary is `target/release/teal-lsp` (`teal-lsp.exe` on Windows).

## Usage

Run with no arguments to start the language server on stdin/stdout:

```sh
teal-lsp
```

Type-check files from the command line (exits with status 1 if there are
errors):

```sh
teal-lsp check src/main.tl src/util.tl
```

Output has the form `file:line:col: error|warning|hint: message`.

## Limitations

The checker is deliberately conservative: when it cannot work out a type it
treats it as unknown and reports nothing, so it shows fewer false errors than
`tl check` but can also miss real ones. In particular:

- function parameters without a type annotation are not checked;
- tables started as `local M = {}` accept any field;
- variables that are assigned but never read, and unused loop variables, are
  not reported.

Argument-count checks can be turned off per file with `--#pragma arity off`.

## License

MIT, see [LICENSE.txt](LICENSE.txt). The bundled standard library
definitions are derived from the Teal compiler; see
[THIRD_PARTY_LICENSES.md](THIRD_PARTY_LICENSES.md).
