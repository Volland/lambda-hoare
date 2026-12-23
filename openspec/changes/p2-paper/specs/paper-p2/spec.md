## ADDED Requirements

### Requirement: P2 builds reproducibly
`paper/p2/build.sh` SHALL build `paper/p2/build/p2.pdf` with XeLaTeX and BibTeX alone, with no network access, as A4 with every font embedded. It SHALL exit non-zero on an undefined reference or citation.

#### Scenario: Undefined citation fails the build
- **WHEN** a section cites a key that `refs.bib` lacks and `build.sh` runs
- **THEN** it exits non-zero

### Requirement: P2 numbers come from results or sources
Every measurement in P2 SHALL be written `\res{<key>}`, with a value that `scripts/results.py` reads from `bench/results/*.json` or counts from the source it describes. A key without a value SHALL print as a pending marker, and `build.sh --final` SHALL refuse it. The runs behind the `adler32` bug are cited from the case study's `REPORT.md`.

#### Scenario: Unknown key is pending
- **WHEN** the text uses `\res{no.such.key}` and `build.sh --final` runs
- **THEN** it exits non-zero and names the key

### Requirement: P2 states its limits
P2 SHALL say that conformance is testing and not a proof of adequacy, that `std` contracts are assumptions, who has reviewed them, and that the main loops of `adler32` and `adler2` are not verified for as long as that is so.

#### Scenario: Abstract names the unverified loops
- **WHEN** neither crate's checksum loop is proved
- **THEN** the abstract says so beside the count of proved functions
