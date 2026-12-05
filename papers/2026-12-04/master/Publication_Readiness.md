# Publication readiness

**Canonical Weil Forms and Arithmetic Rate Transfer**  
Marcus Hermansson · 4 December 2026

**The end-to-end manuscript correspondence audit is complete for the current referee edition.** All 68 numbered journal entries and all 774 numbered companion entries have an individual disposition. The map gives each statement’s source, page, proof role, relevant Lean result or conventional argument, and the limits of that identification. Both formal endpoints prove the pinned Mathlib statement of the Riemann hypothesis. Strict independent certification of the conventional mathematics remains open.

[Journal, 58 pages](Canonical_Weil_Journal.pdf) · [Companion, 642 pages](https://github.com/HMarcusWH/zeta-23-lean/blob/e95830b45ce0c4d0e0999936e5ac92eaa267a966/publication-transfer/companion/Canonical_Weil_Companion.pdf) · [Correspondence report](Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md) · [Statement map](Canonical_Weil_Statement_Map_2026-12-04.csv)

## Manuscript-to-Lean correspondence

The compact proof fixes the CM constant before choosing the numerical data. For each sufficiently large real cutoff it replaces the second scale, constructs the short family on this replacement datum and applies the long-form bound with the same family, rank, index and covolume evidence. The fitted twists are constructed on the same datum. The resulting one-sided prime estimate is the common arithmetic input to the two journal endpoints.

The revised text makes explicit the submodule hypothesis for double annihilation and the completed coefficient field used by the index. It corrects the integral tame polynomial, the target of the Poincaré map, the powers and signs in the fitted twists, the proof of full matrix symmetry, and the two moment subspaces of the spectral argument. The companion’s alternative fourth-power and integer derivations and the exact energy-limit corollary have separately described relationships to the formal source.

## Independent mathematical review

The companion derives the signed estimate for the discrepancy from specified lower geometric theorems. For each prime $d\equiv9239\pmod{18480}$ and each $0<\eta<1/100$, it obtains $R_d(x)\le x^{-1/2+8\eta}$ for every sufficiently large real $x$. The independent review of the preceding 711-page edition sets out the remaining questions about integral period normalization, the tested Selmer projection, and the local exchange identities and measures. The compact source proves its formal propositions on its selected rows. Acceptance of the full conventional argument, including the differently organized use of Li's results, is a matter for independent mathematical review. [Independent mathematical review](Canonical_Weil_Independent_Review_2026-12-04.md)

## Formal and publication checks

The historical Lean and Nanoda runs accepted both endpoint declarations, with the recorded axiom dependencies Classical.choice, Quot.sound and propext. The current check verified the staged sources, inspected the two declaration bodies and followed both sets of proof-body references back to the geometric and arithmetic inputs. Four checkers also replayed the supplementary integer-weight and ceiling proof exports in this review. The latest full endpoint kernel runs are the historical CI jobs. Their receipts record formal validation **PASS** and project admission **PENDING**. [Checked revision](https://github.com/HMarcusWH/zeta-23-lean/tree/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af) · [Historical workflow](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003)

Separate builds of the submission and evidence sources agreed on all 712 rendered pages and their text and links. All 55 shared proof destinations, 44 supplementary locators and 243 cross-volume links resolved. All 108 historical CI-step links matched the recorded steps. Both editable packages contain the report and the statement map. [Editable submission](Canonical_Weil_Editable_Source.zip) · [Historical CI evidence](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003)

The source-and-evidence archive is the author’s copy. It includes the upstream licenses, notices and attributions. Redistribution rights for the 27 analytic modules mirrored in the original release remain unresolved. [Original mirror notice](https://github.com/HMarcusWH/riemann-hypothesis/blob/668e62327f5e2b65b20a8d7a98dcd901e29f6cd8/README.md#license)

[Formal supplement, 7 pages](Canonical_Weil_Formal_Supplement.pdf) · [Short version, 5 pages](Canonical_Weil_Short_Version.pdf) · [Short account TeX](Canonical_Weil_Short_Version.tex) · [Referee folder](README.md)

## Final release proofread

The final copy edit specifies the exponent in the journal abstract’s energy bound, the regularity needed for two integrations by parts and the unit $L^2$ norm of the separated trial. The companion identifies the hypotheses behind its alternate arithmetic derivation and explains how the full mixed identity controls terms left undetermined on a hyperplane. The overview states what independent geometric review still needs to establish. The submission and evidence sources rebuilt to the same text, annotations and 120 dpi images on all 712 pages. All 842 numbered manuscript entries retained their pages, and all 99 proof and detail locators resolved. The two historical Lean endpoint receipts retain their original scope.

A separate proofread covers the 40 attached earlier papers and preserves their original printed page numbers. [Corrected papers](https://github.com/HMarcusWH/zeta-23-lean/tree/fcd12ecdaef817b70d16bb48e705e84ed5751894/papers/2026-12-04) · [Release proofread and paper index](https://github.com/HMarcusWH/zeta-23-lean/blob/fcd12ecdaef817b70d16bb48e705e84ed5751894/papers/2026-12-04/RELEASE_PROOFREAD.md)

## Public GitHub archive

The [4 December 2026 corrected corpus](https://github.com/HMarcusWH/zeta-23-lean/tree/fcd12ecdaef817b70d16bb48e705e84ed5751894/papers/2026-12-04) preserves all 40 papers, including 36 revised copies and four byte-identical copies, and links the original archive versions. The mathematical source pin and historical verification scope are unchanged. Public paper references use immutable GitHub commits; local cross-volume links retain their PDF destinations. The author-held full evidence archive is not included in the public repository because redistribution rights for mirrored analytic modules remain unresolved.

The public-link revision rebuilt the four PDFs with 712 total pages, checked all 842 numbered statement destinations and 99 proof locators, and resolved all 243 local named-destination cross-volume links. There are no Drive URLs in the final TeX/BibTeX or PDF link annotations. The journal, supplement and short account are available directly in the release folder. The [assembly job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/47437026697) verified and published the [complete companion PDF](https://github.com/HMarcusWH/zeta-23-lean/blob/e95830b45ce0c4d0e0999936e5ac92eaa267a966/publication-transfer/companion/Canonical_Weil_Companion.pdf) on 4 December. The [segments and assembly script](companion-download/README.md) reproduce those bytes locally. This changes neither the historical proof receipts nor the mathematical claim boundary.
