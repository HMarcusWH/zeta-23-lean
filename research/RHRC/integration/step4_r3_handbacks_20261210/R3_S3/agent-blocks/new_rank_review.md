# Independent review of the proposed actual-map rank candidate

**Result:** I found no mathematical error in the proposed rank argument. It retains a stronger image-rank conclusion than the existing ambient row-rank theorem, and the coefficient **5001/1000** is correct. If the literal types and intended dependency cut qualify, it supplies the nonzero prerequisite for every actual `D.projectedPoincare s`. It does not yet supply the physical lift identification, an indexed physical pivot, or affordability.

This is an independent paper/source review, with **no Lean or Lake execution**. Candidate status remains `CANDIDATE_UNCOMPILED`. I did not edit the candidate, checkout, fixtures, or policy.

## Reviewed identity and expectation

Reviewed candidate: [M47ActualMapRank.lean](sandbox:/workspace/scratch/a579a155ea87/agent-rank/M47ActualMapRank.lean), 11,330 bytes, SHA-256 `8a28a126224622241f14fd06277487044b60390c22e950f0e3bcf9960d44ee8b`, Git blob `6e8d234e37b3e9e1361396eafa8e441639be89c4`. The copy in the isolated checkout is byte-identical.

The literal fixture at `e7d644a733554b784d97940821125b3f6a0f6efb` matches its working copy, SHA-256 `c838fb8fab64c0827257f6f98dfa8ac689f9e3321b7a36b084119ab1ea07d84e`. Its parent is the assigned base `9f62bf89b4e86adcdfea155c2322859bed000bdd`, and the candidate module is absent from that freeze. Its three literal propositions use the actual map: the rank bound, positive rank, and nonzero map. The visible candidate statements match those propositions; elaborated equality and binder checks remain unexecuted.

## Derivation checked

Write \(c=\dim_{\mathbb C}D.\mathrm{Column}\), \(\varepsilon=(D.b^4)^{-1}\), \(Q=D.\mathrm{filling\_fits.poincareMap}.1\), and \(R=\rho(e_0)\).

1. **F1/F2 keep image rank.** `Fits.m21_normalized_gram` gives a nonzero real normalizing scalar \(t\) and Gram defect at most \(\varepsilon c\). `Fits.m21_bad_mass` bounds rejected energy by \(4\varepsilon c\). `m47_good_image_rank` therefore gives
   \[
   \operatorname{rank}(R\circ(tQ))\ge (1-5\varepsilon)c.
   \]
   The proof converts \(t\ne0\) to a nonzero complex scalar, proves the map identity, and removes that scalar using range equality. It never replaces this image rank by the larger ambient projector rank.

2. **Actual coordinates preserve the range.** The immutable `New/Filling/FillingTheorem.lean` defines `D.poincare` as `Q ∘ₗ D.columnCoords`. The latter is an actual linear equivalence, so precomposing with it preserves the range. The candidate uses the same finite group-algebra reindex as the existing M47 actual source join. This is the literal column map, not an arbitrary frame or surrogate matrix.

3. **Every actual translate has the same unramified rank.** `New/Seesaw/BesselGeneric.lean` defines `goodProjTranslate s` with the scalar \(\kappa=|D.G|\), the good-projector range restriction, and the principal action. Centrality gives \(R\rho(s)=\rho(s)R\), with the same orientation as `m47_good_commute`. Thus the actual row inclusion composed with \(B_s=\mathrm{goodProjTranslate}(s)\circ\mathrm{poincare}\) equals \(\kappa\rho(s)R\mathrm{poincare}\). The group is finite and nonempty, so \(\kappa\ne0\); \(\rho(s)\) is bijective; the row inclusion is injective. These facts preserve rank and give \(\operatorname{rank}B_s\ge(1-5\varepsilon)c\) for **every** \(s\).

4. **F4 pays the correct loss on that same map.** Specializing `m24_actual_gain_of_comap` to the zero row subspace, then using rank-nullity for \(B_s\), gives
   \[
   \operatorname{rank}(D.\mathrm{projectedPoincare}\ s)
   \ge \operatorname{rank}B_s-D.f(D.N-1)^{-1}c.
   \]
   This helper uses the actual ramifying-comap estimate and the nonzero seesaw scalar in `scaledInclusion`. It does not assume the ramifying operator is orthogonal or self-adjoint. The existing scalar lemma applies to the actual bounds \(b\ge1000\), \(f\le b/1000\), \(N-1\ge b^9\), obtaining loss at most \(c/(1000b^4)\). Consequently
   \[
   \operatorname{rank}(D.\mathrm{projectedPoincare}\ s)
   \ge\left(1-\frac{5001}{1000}\varepsilon\right)c.
   \]
   The arithmetic is exactly \(5+1/1000=5001/1000\); no extra Gram loss, group-order denominator, or row-dimension division is missing.

5. **Actual column positivity is independent of old row positivity.** `Filling.Classes` is explicitly nonempty in `New/Filling/Setup.lean`; `BesselCoord` is a product of the nonempty index types supplied by `BesselSystem`. Their Euclidean coordinate space is nontrivial, and `D.columnCoords` transfers that nontriviality to the finite-dimensional actual column space. Therefore \(c>0\). Since \(b\ge1000\), the displayed rank coefficient is strictly positive. Positive natural-number rank implies the literal map is nonzero.

The checked source inputs are M21PreSpreadCandidates, M47FrameRank, M24SourceRankTransport, the original column/Poincare/row definitions, `ChainValuation.ramifyingOp_finrank_comap_and_short`, and the Bessel-system nonemptiness definitions. The retained arithmetic remains attributed to Alpöge / Claude / Anthropic, Apache-2.0, upstream `72fead102f663d5c7a407964a13dc0cf9d977207`.

## R3-02 handoff and limitations

The candidate rigorously identifies a paper-level reduction of the **literal-map nonzero** prerequisite. It avoids any need to infer a particular map's nonvanishing merely from positivity of the ambient row dimension. Its intended argument uses F1/F2 and F4, with no F3, row-mass, spread, or existing row-positive theorem value. That exclusion must still be established by the actual four-channel declaration closure; imported old theorem files do not establish or refute it.

For a physical map \(L\circ D.\mathrm{projectedPoincare}\ s\), the remaining precise obligation is to identify the production map with that composition and authenticate injectivity of **that same** lift \(L\). Algebraically, injectivity then preserves the nonzero conclusion. The source already contains relevant theta-lift injections, but this new file neither instantiates nor authenticates their application to R3-02's chosen physical carrier.

An indexed pivot also requires the exact source and target basis/coordinate transports. Over a field, a nonzero map represented in genuine bases has a nonzero matrix entry; this candidate does not name such an entry, prove the production matrix identity, or choose the required indexed pivot. Quantitative pivot size, integrality, finite-place expenditure, selected-family affordability, coverage, and terminal conclusions are additional obligations. None follows from nonzero complex rank alone.

No concrete elaboration failure was identified by this read-only review. All stock elaboration, literal receiving-term/type/binder checks, axiom checks, dependency exclusions, fresh rebuild/repeat, and alternate-kernel gates remain pending. The prior generic-fixture resource barrier is not evidence that this new candidate has a source defect.
