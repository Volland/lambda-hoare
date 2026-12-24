## ADDED Requirements

### Requirement: Reproducible print build
`paper/p1/build.sh` SHALL build `paper/p1/build/p1.pdf` from the sources in `paper/p1/` with XeLaTeX and BibTeX alone, with no network access. The PDF SHALL be A4, with every font embedded and every figure drawn as vector graphics.

#### Scenario: Fonts are embedded
- **WHEN** `build.sh` has built `p1.pdf`
- **THEN** `pdffonts build/p1.pdf` lists no font whose `emb` column is `no`

#### Scenario: No undefined references
- **WHEN** `build.sh` has built `p1.pdf`
- **THEN** the build log reports no undefined reference or citation, and `build.sh` exits non-zero if it does

### Requirement: Results come only from result files
Every number in the Results section and the abstract that reports a measurement SHALL be written with `\res{<key>}`, whose value `scripts/results.py` reads from a named path in `bench/results/*.json`. A key whose file or path is missing SHALL print as a visible pending marker that shows the key.

#### Scenario: Missing result shows as pending
- **WHEN** `bench/results/M5-nollm.json` does not exist and the paper is built
- **THEN** every `\res{nollm.…}` prints as a pending marker that names its key

#### Scenario: Final build refuses pending values
- **WHEN** `build.sh --final` runs while any key is pending
- **THEN** it exits non-zero and names the pending keys

### Requirement: Claims trace to evidence
Each claim in the paper that a property holds SHALL cite the theorem, test or result key that establishes it. A refutation claim SHALL be stated as a kernel-checked theorem `¬ LHL.Holds S P`. The absence of a refutation SHALL NOT be presented as evidence of correctness.

#### Scenario: Not refuted is not correct
- **WHEN** the paper reports tasks on which the refutation search found nothing
- **THEN** the text states the domain and fuel searched and that this is not a claim of correctness

### Requirement: LLM results are gated
The section that reports agent effort (RQ5) SHALL appear only with a value for key `llm.status` that records an accepted licence decision. Without that value it SHALL state that the experiment has not been run.

#### Scenario: No licence decision
- **WHEN** `bench/results/M5-llm.json` is absent
- **THEN** the results say that RQ5 was not run and why, and report H4 as not tested
