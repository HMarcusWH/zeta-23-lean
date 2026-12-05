# Documentation audit of the December referee edition

The starting point was the [5 December publication merge](https://github.com/HMarcusWH/zeta-23-lean/commit/1da0bcb38aad454cb84682053bccc2118dcfe065), with 7,393 tracked files and 701 Markdown documents. The first [documentation draft](https://github.com/HMarcusWH/zeta-23-lean/commit/06ec6e0d4f8c338b7a813c4173984dda288500c8) contained 7,395 tracked files and 703 Markdown documents. Release dates, manuscript identities and proof claims were checked against the dated archives, Git objects and recorded verification jobs.

## Where to read and what to cite

| Reader question | Evidence |
| --- | --- |
| Which paper is current? | The catalog has 17 foundational tools and Papers I–XXXV. The latest copies come from 4 December (40), 29 November (6), 26 November (3) and 21 November (3). The 95 individual archived PDFs have 91 distinct Git blob IDs. The four master volumes are separately identified. [Latest editions](../papers/README.md#latest-editions) |
| What changed in the papers? | The December set totals 854 pages, including 30 correction sheets. Four papers retain their original bytes. The crosswalk records corrected hypotheses, statements and page locators alongside their original checkpoint. [Release proofread](../papers/2026-12-04/RELEASE_PROOFREAD.md) · [Result crosswalk](RESULTS_AND_FORMALIZATION.md) |
| Which Roman number should I cite? | The number printed or referenced in the manuscripts identifies the chain. December attachments 18, 20, 19, 22, 21 and 23 are I–VI, respectively. The A-identifiers describe the original 43-item November inventory. [December table](../papers/2026-12-04/README.md) |
| What did the checkers verify? | The 1 December native spectral and displacement receipts apply to their staged sources at `4af99494`. Both record formal validation PASS and project admission PENDING. The manuscripts are dated 4 December. PR #338 brought them to the default branch on 5 December. The journal and companion have 842 numbered entries with separately identified formal or conventional relationships. [Citation record](../CITATION.cff) · [Verification index](../verification/README.md) · [Correspondence report](../papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md) |
| Where is the complete companion? | The [assembly job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/47437026697) published the 642-page PDF. The verified seven-part reconstruction gives the same bytes. The four volumes total 712 pages. [Companion](../papers/2026-12-04/master/companion-download/README.md) · [Source ZIP and layout recipe](../papers/2026-12-04/master/REPRODUCE.md) |

## Small files and historical evidence

The publication and first draft have the same 49 tracked plain-text files with a `.txt` suffix and 12 extensionless paths (including Git control files). The scan included short and long files, source notices, toolchain pins, archived instructions, README files at every depth, receipts, and reference text inside the editable publication ZIP. In particular, `README_CORE_DOWNLOAD.txt` describes the contents of the October OPICA core-only delivery. Its paths and instructions belong to that kit. The live research, control, R003 and runner guides identify the scope of those older materials. The 14 historical renderer blocks, original source notices and protected contributor instructions retain their recorded text. [Documentation authority](../research/RHRC/DOCUMENTATION_AUTHORITY.md) · [Historical download note](../research/RHRC/integration/opica_followup/continuation/2026-10-22/provided/README_CORE_DOWNLOAD.txt)

## Source policy and generated indexes

At the publication merge, the file census listed 7,297 paths. It omitted all 96 new publication files and had old Git blobs for two guides. On the first draft it omitted 98 paths and had 36 old source blob IDs. The source-scope step failed on both revisions before reaching the reader checks. [Publication job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/47438778099/job/145410718014) · [First draft job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/47457984660/job/145476175241)

The December policy binds the 96 additions and two guide edits to the publication tree and separately authenticates the documentation changes. Classification rules cover all 96 files, including 43 PDFs, 31 TeX files, seven segments, two manifests, ten Markdown guides, the editable ZIP, the statement map and the companion assembly utility. The audit-only roles distinguish publications, data and executable helpers. [Source policy](../research/RHRC/integration/documentation_combined/DECEMBER_PUBLICATION_SCOPE.json) · [Classification](../research/RHRC/graph/FILE_CLASSES.json)

The documentation workflow checks the selected commit, runs both reader checks and records a diagnostic log even if source validation fails. The canonical job builds the Lean exporters, runs the ordered materializer and checks the committed products. Its receipt records the input tree and generated hashes. A nonempty generated patch requires review and a new check on the resulting commit. The isolated review ref holds only authenticated generated changes. [Workflow](../.github/workflows/documentation.yml) · [Coverage](../research/RHRC/graph/generated/REPOSITORY_COVERAGE.json) · [Document index](../research/RHRC/graph/generated/DOCUMENT_SEMANTIC_CLOSURE.json)

## Reproducing the reader audit

From a full-history checkout, run:

```sh
python3 -B -m research.RHRC.integration.documentation_combined.check_publication --fetch-pins
python3 -B -m research.RHRC.integration.documentation_2026_11_21.check_documentation
python3 -B research/RHRC/control_v2/render_current_state.py --check
```

The December check verifies the five manifests, all original-to-release hash pairs, the catalog’s edition and series choices, the seven-part companion, the public ZIP and all 842 TeX locators. The ZIP’s statement map uses a UTF-8 byte-order mark and CRLF endings. Its parsed fields match the repository CSV. It checks local Markdown destinations and immutable repository links, including numeric line ranges, in current reader and release files. The November checker retains its original reader list. The separate review of the CSV’s repository-local Lean ranges used the 1 December source revision. Private Drive permissions and availability of third-party URLs were outside the audit. The [reproduction guide](REPRODUCIBILITY.md) records the commands and evidence needed for historical proof replay.
