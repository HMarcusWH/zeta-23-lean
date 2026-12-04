# Canonical Weil Forms and Arithmetic Rate Transfer

Marcus Hermansson · 4 December 2026

The [manuscript-to-Lean correspondence report](Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md) identifies the proof used at each RH endpoint. The [statement map](Canonical_Weil_Statement_Map_2026-12-04.csv) gives a source and mathematical disposition for every numbered entry in the journal and companion.

Open the [journal](https://github.com/HMarcusWH/zeta-23-lean/blob/d23cd95e4f0feb8d180f1d8746d8092c5cdc9549/papers/2026-12-04/master/Canonical_Weil_Journal.pdf) for the main article. Each shared result identifies where to find its proof or supporting discussion in **Canonical_Weil_Companion.pdf**. The formal supplement documents the historical Lean checks and indexes all 55 shared results.

The five-page overview and its editable TeX are also included. For cross-volume navigation, extract the three main PDFs to the same directory and keep their supplied filenames. The journal also prints the companion references for readers using paper copies or a viewer that disables file links.

The companion gives a conventional derivation of the fixed-modulus estimate from lower geometric results. For each prime d ≡ 9239 (mod 18480) and each 0 < η < 1/100, it obtains R_d(x) ≤ x^(−1/2+8η) for every sufficiently large real x, with leading constant one. The threshold may depend on d and η. Companion pp. 553–556 give the determinant calculation and two ways to pass to real cutoffs. The second uses every sufficiently large integer and the monotonicity of the uncentered prime sum. This proof supplies the arithmetic input to both analytic deductions. The journal retains the direct application of the cited fixed-modulus theorem for comparison.

The independent review records the exact sources checked, the proof repairs, and the remaining geometric verification. Strict independent mathematical certification remains open. See [the review](Canonical_Weil_Independent_Review_2026-12-04.md) and [publication readiness](Publication_Readiness.md).

## Building the four PDFs

Run `python3 reproduce_publication.py .` from this directory using the package versions in [the layout recipe](REPRODUCE.md). Use Python 3, pdfLaTeX and BibTeX with TeX Live packages for AMS, Latin Modern, microtype, mathtools, mathrsfs, booktabs, longtable, hyperref, geometry and xurl. The three-volume build is also available through `build_publication.py`. The manuscripts use the Computer Modern Unicode glyph table distributed with the TeX Live pdfx package. The build places the three PDFs together in `build_publication/`. It derives the journal’s companion locators and the supplement’s concordance from compiled labels.

The editable manuscript inputs and cited references are in `source/`. The supplement identifies the source revisions and historical checks behind the formal declarations. SHA256SUMS gives the digest of each other file in this archive.

The release proofread clarified the journal’s energy bound and regularity assumption, the trial norm, and the companion’s mixed-form argument. [Editorial changes and the 40-paper index](Canonical_Weil_Release_Proofread.md).

## Public research archive

[Corrected 40-paper archive](https://github.com/HMarcusWH/zeta-23-lean/tree/fcd12ecdaef817b70d16bb48e705e84ed5751894/papers/2026-12-04) · [Publication readiness](Publication_Readiness.md) · [Historical CI run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003)

The full author evidence archive is retained privately; the public package contains the manuscripts, editable publication sources and correspondence records, not the mirrored analytic modules.

The full companion bytes are available in [companion-download](https://github.com/HMarcusWH/zeta-23-lean/blob/d23cd95e4f0feb8d180f1d8746d8092c5cdc9549/papers/2026-12-04/master/companion-download/README.md) with SHA-256-checked reconstruction. This is a byte-for-byte transfer of the single 642-page PDF; use it for the named cross-volume destinations.
