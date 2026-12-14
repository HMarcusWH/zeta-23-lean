# Original 22 S3 units — source-audit disposition

Assigned base: `9f62bf89b4e86adcdfea155c2322859bed000bdd`. Frozen original registry remains unchanged. This table is a source inventory; this audit ran no Lean replay or actual closure qualification.

| Unit | Frozen role | Actual root (S3 namespace) | Actual module | Frozen proof status | Effective mapping | Audit disposition |
|---|---|---|---|---|---|---|
| S3.01 | SUPPORT_PROOF | `average_range_projection_psd_le_one` | `S3.ProjectionGeometry` | NOT_COMPILED | yes | source present; qualification NOT_RUN |
| S3.02 | SUPPORT_PROOF | `rank_gain_ge_trace` | `S3.ProjectionGeometry` | NOT_COMPILED | yes | source present; qualification NOT_RUN |
| S3.03 | SUPPORT_PROOF | `exists_translate_gain_of_coverage` | `S3.ProjectionGeometry` | NOT_COMPILED | yes | source present; qualification NOT_RUN |
| S3.04 | SUPPORT_PROOF | `greedy_orbit_coverage` | `S3.GreedyGeometry` | NOT_COMPILED | yes | source present; qualification NOT_RUN |
| S3.05 | CONDITIONAL_PROOF | `enough_forms_of_spectral_coverage` | `S3.GreedyGeometry` | NOT_COMPILED | yes | source present; qualification NOT_RUN |
| S3.06 | CONDITIONAL_PROOF | `orbit_average_block_formula` | `S3.IsotypicSpectrum` | NOT_COMPILED | yes | source present; qualification NOT_RUN |
| S3.07 | CONDITIONAL_PROOF | `coverage_of_block_tail_count` | `S3.IsotypicSpectrum` | NOT_COMPILED | yes | source present; qualification NOT_RUN |
| S3.08 | OPEN_SOURCE_JOIN_TARGET | `data_projected_covariance` | `S3.SourceMatch` | OPEN | no | source present; qualification NOT_RUN |
| S3.09 | OPEN_SUPPLIER_TARGET | `data_rowdim_pos_independent` | `S3.IndependentSupplier` | OPEN | no | source present; qualification NOT_RUN |
| S3.10::direct | OPEN_SUPPLIER_TARGET | `data_projected_orbit_coverage` | `S3.IndependentSupplier` | OPEN | no | source present; qualification NOT_RUN |
| S3.10::isotypic | OPEN_SUPPLIER_TARGET | `data_projected_orbit_coverage_isotypic` | `S3.IndependentSupplier` | OPEN | no | source present; qualification NOT_RUN |
| S3.11::coverage-direct | BLOCKED_REPLACEMENT | `enough_forms_via_projected_coverage` | `S3.IndependentSupplier` | BLOCKED | no | source present; qualification NOT_RUN |
| S3.11::coverage-isotypic | BLOCKED_REPLACEMENT | `enough_forms_via_projected_coverage_isotypic` | `S3.IndependentSupplier` | BLOCKED | no | source present; qualification NOT_RUN |
| S3.11::direct-enough | OPEN_SUPPLIER_TARGET | `enough_forms_via_projected_coverage_direct` | `S3.IndependentSupplier` | OPEN | no | source present; qualification NOT_RUN |
| S3.12::coverage-direct | BLOCKED_REPLACEMENT | `exists_family_covolumeSq_le_via_projected_coverage` | `S3.IndependentSupplier` | BLOCKED | no | source present; qualification NOT_RUN |
| S3.12::coverage-isotypic | BLOCKED_REPLACEMENT | `exists_family_covolumeSq_le_via_projected_coverage_isotypic` | `S3.IndependentSupplier` | BLOCKED | no | source present; qualification NOT_RUN |
| S3.12::direct-enough | BLOCKED_REPLACEMENT | `exists_family_covolumeSq_le_via_projected_coverage_direct` | `S3.IndependentSupplier` | BLOCKED | no | source present; qualification NOT_RUN |
| I333.S3.C::coverage | CONDITIONAL_PROOF | `rh_of_projected_coverage_supplier` | `S3.SpectralClosure` | NOT_COMPILED | yes | source present; qualification NOT_RUN |
| I333.S3.C::direct-enough | CONDITIONAL_PROOF | `rh_of_projected_coverage_supplier_of_enough` | `S3.ConditionalClosure` | NOT_COMPILED | yes | source present; qualification NOT_RUN |
| I333.S3.T::coverage-direct | TERMINAL_CANDIDATE | `riemannHypothesis_s3_projected_coverage` | `S3.Terminal` | BLOCKED | no | source present; qualification NOT_RUN |
| I333.S3.T::coverage-isotypic | TERMINAL_CANDIDATE | `riemannHypothesis_s3_projected_coverage_isotypic` | `S3.Terminal` | BLOCKED | no | source present; qualification NOT_RUN |
| I333.S3.T::direct-enough | TERMINAL_CANDIDATE | `riemannHypothesis_s3_projected_coverage_direct` | `S3.Terminal` | BLOCKED | no | source present; qualification NOT_RUN |

## Fixture and policy boundary

The JSON ledger retains each complete original contract row, exact source identities, historical effective mappings, expectation identities, and static fixture provenance checks. Nine original units have historical effective mappings; the other thirteen have source declarations but no mapping in that historical routing file.

The three R2 S3 expectations are separate retrospective supplements for existing roots. They do not increase the original 22-unit census or create new original proof claims.

The two conditional receiving roots retain explicit supplier premises and historical long-form support. The three independent terminal candidates instead pass their own enough-forms row-positivity witness into the reconstructed long-form receiver.

All three exact-family variants retain the explicitly allowed and attributed `Data.short_forms` normalization input. This narrow S3 allowance does not establish strict independent M48.
