// @tg: implements:: [[openspec:lh-workspace#Rust sub-package skeleton]]
//! `cargo lh`: λHoare's front end for safe Rust. It runs the pinned Charon, maps its JSON to ELPI
//! terms, runs the ELPI translator (`rust/elpi/lh_rs_translate.elpi`, through `lake exe lh-rs`) and
//! writes the crate's image as Lean definitions under `rust/out/<crate>/`. Every translation
//! decision is an ELPI clause; this crate knows Charon only by its version, crate name, files and
//! function names. UNTRUSTED: Lean elaborates the output, and conformance runs it.
#![forbid(unsafe_code)]

pub mod charon;
pub mod cli;
pub mod diag;
pub mod jterm;
pub mod opaque;
pub mod spec;
pub mod translate;
