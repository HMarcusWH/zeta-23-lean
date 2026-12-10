# Independent physical-lift and coordinate review

**Reviewed source:** `repo/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalLiftCoordinates.lean`.

**SHA-256:** `eb45c11dc7a26de2056e7bf4559101034c0a7323aec0cad026a33f0c140c0c3e`.

**Disposition:** no mathematical obstruction or definite Lean API misuse found in this paper/source review. No compilation, candidate edit or commit was performed; this is not a qualification receipt.

The actual source defines `Data.Θ ϑ = Data.iotaAtLevel ϑ ∘ₗ rows.subtype` in `New/Rows/RowVolume.lean`. `Data.iotaAtLevel_injective` in `New/Exchange/ChainNorms.lean` therefore supplies the asserted injectivity for every multifold twist. `m47LiftedRows` is the actual range of `Θ 1`, and `m47LiftMap` is its range restriction. The candidate's finite-family lift equality, kernel equality and range-finrank equality follow through those literal maps, including q=0 and empty or repeated translate families. It does not assert injectivity of projected Poincare itself.

For `e : rows ≃ₗ[ℂ] coordinates`, the candidate correctly defines

\[
N_c=(\Theta_\vartheta\circ e^{-1})^{-1}(\mathrm{integralForms}(\iota)).
\]

Thus `Nc = e(N)` for the actual theta-integral row submodule N, with the original twist ϑ retained. This target need not be the standard coordinate lattice. The proved source preimage equality is exact. The quotient map induced by e and its inverse are correctly oriented, so the resulting O-linear quotient equivalence has the displayed action on classes.

The `IndexDvd` forward direction uses `IndexDvd.map e`; the reverse uses `IndexDvd.comap e`. Their source-image and target conditions match the actual API in `New/Core/ModuleIndex.lean`. The final recombination equivalence uses the same matrix U under the O-linear coordinate map. Hence there is no new coefficient determinant or additional lift/coordinate charge. This statement remains valid over the actual valuation ring and introduces no DVR or p-uniformizer assumption.

The conditional rank adapter uses q≠0 to identify the scaled and unscaled projected ranges, then the actual coordinate equivalence to preserve range finrank. Its quantitative inequality remains the supplied hRank. The supplied hPos and source basis imply at least one nonzero complex coordinate entry: if every basis entry vanished, the entire linear map would be zero, contradicting positive range finrank. The proof does not infer a quantitative pivot size, integrality, denominator mass, or affordability from complex nonvanishing.

The frozen fixture was inspected alongside the candidate; the displayed mathematical interfaces agree. No elaborated literal-type comparison or complete transitive dependency analysis was performed. Attribution and the explicit unqualified R3-01 input boundary are appropriate.
