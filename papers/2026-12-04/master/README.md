# Canonical Weil Forms and Arithmetic Rate Transfer

Marcus Hermansson · 4 December 2026

The [manuscript-to-Lean correspondence report](Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md) identifies the proof used at each RH endpoint. The [statement map](Canonical_Weil_Statement_Map_2026-12-04.csv) gives a source and mathematical disposition for every numbered entry in the journal and companion.

Open the [journal](https://github.com/HMarcusWH/zeta-23-lean/blob/d23cd95e4f0feb8d180f1d8746d8092c5cdc9549/papers/2026-12-04/master/Canonical_Weil_Journal.pdf) for the main article. Each shared result identifies its proof or supporting discussion in the [642-page companion PDF](https://github.com/HMarcusWH/zeta-23-lean/blob/e95830b45ce0c4d0e0999936e5ac92eaa267a966/publication-transfer/companion/Canonical_Weil_Companion.pdf). The [formal supplement](Canonical_Weil_Formal_Supplement.pdf) documents the historical Lean checks and indexes all 55 shared results.

The [five-page overview](Canonical_Weil_Short_Version.pdf) is available with its [editable TeX](Canonical_Weil_Short_Version.tex). For cross-volume navigation, download the three main PDFs to the same directory and keep their supplied filenames. The journal also prints the companion references for readers using paper copies or a viewer that disables file links.

The companion gives a conventional derivation of the fixed-modulus estimate from lower geometric results. For each prime d ≡ 9239 (mod 18480) and each 0 < η < 1/100, it obtains R_d(x) ≤ x^(−1/2+8η) for every sufficiently large real x, with leading constant one. The threshold may depend on d and η. Companion pp. 553–556 give the determinant calculation and two ways to pass to real cutoffs. The second uses every sufficiently large integer and the monotonicity of the uncentered prime sum. This proof supplies the arithmetic input to both analytic deductions. The journal retains the direct application of the cited fixed-modulus theorem for comparison.

The [independent review](Canonical_Weil_Independent_Review_2026-12-04.md) records the proof repairs and remaining geometric questions for the preceding 711-page edition. The [publication readiness report](Publication_Readiness.md) covers the 712-page public edition. Independent mathematical certification remains open.

## Building the four PDFs

Download and extract the [editable source ZIP](Canonical_Weil_Editable_Source.zip) into a new directory. From its root, run `python3 reproduce_publication.py .` with the TeX Live packages specified in the [layout recipe](REPRODUCE.md). The helper writes all four PDFs under `build_publication/`. The extracted archive contains the build scripts, the manuscript inputs and bibliography under `source/`, and `SHA256SUMS`. The [volume manifest](MANIFEST.json) records the published PDF digests. The reports inside the ZIP use links relative to the release folder. Open the reports here for links to the published PDFs and ZIP, or open the PDFs produced by the build.

The release proofread clarified the journal’s energy bound and regularity assumption, the trial norm, and the companion’s mixed-form argument. [Editorial changes and the 40-paper index](Canonical_Weil_Release_Proofread.md).

## Public research archive

[Corrected 40-paper archive](https://github.com/HMarcusWH/zeta-23-lean/tree/fcd12ecdaef817b70d16bb48e705e84ed5751894/papers/2026-12-04) · [Publication readiness](Publication_Readiness.md) · [Historical CI run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003)

The public package includes editable publication sources, the statement map and the correspondence report. The author-held evidence archive contains detailed source-locator and staged proof records, including mirrored analytic modules. [Public and author-held evidence](Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md)

For offline reconstruction, [the seven verified segments and assembly script](companion-download/README.md) reproduce the published companion PDF. The [GitHub assembly job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/47437026697) verified its SHA-256 digest and Git blob identity on 4 December.
