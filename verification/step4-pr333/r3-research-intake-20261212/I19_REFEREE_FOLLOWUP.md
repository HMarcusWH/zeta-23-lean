# I19 and L2 referee follow-up

The local cup-depth proof checks at paper level under the integral period and
lattice inputs specified in the referee addendum. The same three extensions,
completion and Kummer chart serve the two deep-point orientations, the third
projection and all four cup tests. The proof uses the common frame span and
the coefficient retraction on the actual lattices. The resulting exponent is
`51 * κ`, with two `25 * κ` lifts and one `κ` third-side test. The cut
calculation retains empty letter fibres, the size implication for `p ≥ 5`,
and the shifted centre at the exceptional position.

The exact Lean cut-to-cup consumer
[`SidePairing.scaledCupBounds_of_points_at_cuts`](../../../Zeta23Arithmetic/New/Lift/LongGap.lean#L281)
and its
[cut-window specialization](../../../Zeta23Arithmetic/New/Lift/SparseThickLetters.lean#L207)
already implement this implication. The same dependency chain includes the
[frame theorem](../../../Zeta23Arithmetic/Lib/PadicHodge/WachKisin/FrameTheorem.lean#L60),
[crystalline defect bound](../../../Zeta23Arithmetic/New/Selmer/CrystallineBound.lean#L25),
and [one-place receiver](../../../Zeta23Arithmetic/New/Selmer/OnePlaceDefect.lean#L23).
All 65 Lean blobs compared by the addendum match both the research
pin `c5d71d97c666d04e58a57371be2f29f633045434` and the replay base
`0ef9bda1fd0ea8c3793f1f35e28b36e6dab517ee`.

## One-sided moment criterion

The weaker paper criterion on the same updated arithmetic record uses
the actual **orthogonal** good projector `R` commuting with the unitary
action. Write `q` for the full column dimension and `A = L₀ L₀*`
with the same normalized Poincaré map, including the unipotent covolume.
The three normalized constants bound the positive part of `I − L₀* L₀`,
the complementary trace `tr((I − R) A)`, and the averaged
Hilbert–Schmidt energy with bounds `a₁ q`, `a₂ q`, and
`(1 + a₃) q²/M`, respectively. Keep `rank R ≤ M` and the original
ramifier kernel estimate. If the total error
`a₁ + a₂ + a₃/2 + f/(N − 1)` is at most `b⁻²`, the chosen translate
has normalized preimage dimension at most `(1 + φ)/2 + b⁻²`.
This suffices for the existing filling consumer. See
[`Fits.exists_translate_finrank_comap_le`](../../../Zeta23Arithmetic/New/Filling/Moments.lean#L309)
and
[`Data.ramifiedColumns_fill_rows`](../../../Zeta23Arithmetic/New/Filling/FillingTheorem.lean#L30).

The orthogonality premise is required for the decomposition of the tested
image into the chosen subspace and the orthogonal complement. To see the
failure with commutation and idempotence alone, take the trivial unitary
action on `ℂ⁶` and let `L₀` be the coordinate inclusion from `ℂ³` into
the first three coordinates. Set `R` to zero on the first two coordinates,
the matrix `[[3, −6], [1, −2]]` on coordinates 3 and 4, and the identity on
the last two. Then `R² = R` and `rank R = 3`. Both trace errors vanish
and `3‖A‖²HS = 9`. With the identity ramifier, `φ = 0`, `b = 3` and
`f/(N − 1) = 1/99`, the three displayed inputs hold with all `aᵢ = 0`.
The actual preimage of zero has dimension 2, above the proposed bound
`11/6`. The two central orthogonal projectors in the arithmetic construction
satisfy the premise needed by the paper argument.

## Verification and outstanding inputs

Replayed the addendum archive checker and its finite diagnostics. Both JSON
outputs matched the supplied bytes. The archive checks tie 791 complete port
blobs, ten receipt hashes and eleven direct dependency chains per historical
terminal to the cited proof sources. The finite checks cover 448 group-order
calculations and 181,937 cut, cost, shift and sparse-orbit cases. These replays
exercise archive structure and arithmetic. The four additive Lean sketches
in the addendum have no fresh kernel run.

The integral comparison matrices, common-kernel and coefficient retraction
laws for the joint period frame, and the global attachment remain conditional
inputs awaiting independent verification. For the compact
real-scale application, the actual orbital-moment estimates and auxiliary
spanning comparison still require independent verification on the same
updated arithmetic record.

| Source | SHA-256 |
| --- | --- |
| `I19-Referee-Addendum-PR333.pdf` | `c0777edffc8e508417e680ce92751d5b5d3ced59b8132490aa7ec399ef2061a4` |
| `I19-Referee-Addendum-PR333-sources.zip` | `6f879d3ef79467061ef19e88a3262505569649715ec6d467b858237718117207` |
| `results.json` in the source package | `a45de567b15a893a003a348f23aba650710487229b4404e54edf2694f14349c5` |
| `diagnostic-results.json` in the source package | `9a54a968058ab2f7540a6824d0f9fc7e838fb4c33955cf652340586572a9da50` |
