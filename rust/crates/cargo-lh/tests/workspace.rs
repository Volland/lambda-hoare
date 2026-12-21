//! The Cargo workspace skeleton: every crate root forbids `unsafe`.

use std::path::Path;

// @tg: verifies:: [[openspec:lh-workspace#Rust sub-package skeleton#Empty Cargo workspace checks]]
// @tg: verifies:: [[openspec:rs-translator#cargo lh command line#Crate hygiene]]
#[test]
fn every_crate_root_forbids_unsafe() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    for (krate, root) in [("cargo-lh", "src/main.rs"), ("lh-spec", "src/lib.rs")] {
        let src = std::fs::read_to_string(crates.join(krate).join(root)).expect("crate root");
        assert!(
            src.contains("#![forbid(unsafe_code)]"),
            "{krate}/{root} must hold #![forbid(unsafe_code)]"
        );
    }
}
