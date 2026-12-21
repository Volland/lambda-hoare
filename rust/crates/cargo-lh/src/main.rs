// @tg: implements:: [[openspec:rs-translator#cargo lh command line]]
//! `cargo lh`: see `cargo lh --help`.
#![forbid(unsafe_code)]

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // `cargo lh …` runs `cargo-lh lh …`.
    let args = if args.first().map(String::as_str) == Some("lh") {
        &args[1..]
    } else {
        &args[..]
    };
    ExitCode::from(cargo_lh::cli::run(args))
}
