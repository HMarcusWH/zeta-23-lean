# Step 4 paper implementations

The `Step 4 paper proofs` workflow stages the draft's sources with the pinned
Lean 4.35.0 compact arithmetic package. Its four jobs check the following paths.

| Job | Entry point | Inputs and scope |
|---|---|---|
| Long | `S34Plus.long_forms_independent` | Arbitrary caller-supplied prefix, including zero dimension. The trace completion, forward determinant height, reciprocal row-positive comparison and eighth-price estimate give coefficient 5/2, then the frozen coefficient 3. |
| Selector | `Continuation.FixedPrimeBalancedSelector` | The absolute residual at the fixed choices 24T and T² is at most exp(−T) eventually, uniformly over the allowed coefficient. These estimates follow from power and stretched-exponential tails respectively. The existing generic polar theorem supplies an unconditional arithmetic selector. The cofinal window comparison preserves the order of the coefficient, the scale and the prime. |
| Prime | `Continuation.BoundaryPrimePopulation` and `Continuation.AttributedPrimePopulation` | Finite Abel summation identifies the centered prime sum with its exact partial-sum integral for real x≥1. The 7/8 boundary estimates give the restricted population results once the actual shifted formula, line bound, zero strip and local counts are supplied. The separate all-exponent population theorem uses the credited geometric estimate in ArithmeticOnly. |
| Normalization | `Continuation.M48HybridNormalization` | One rational scale gives zero local index on eligible unmarked primes, including the ramified prime. The witness feeds the existing trace-to-tagged equivalence. The served and level-prime bounds retain their source attribution. |

## Remaining arithmetic

For the independent prime calculation, identify the primitive zero occurrences and
their signed coefficients in the repository's `primeError`, prove its shifted
contour identity including centering, and bound the shifted integral. Family 003
provides nonvanishing separately at its own compiler pin. The bound at the
closed exponent uses the summability calculation in `ResidueSummability`.
The classical deterministic selector still needs the actual fixed-conductor
Vinogradov–Korobov remainder estimate. [OpenAI's implementation](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean) · [Khale's zero-free region](https://doi.org/10.1093/qmath/haae010)

The module `M48ProjectedRank` derives a determinant index dividing p^(hr) from r generators modulo integral rows, each killed by p^h. For a finite set of translates the exponent multiplies by its cardinality.

For strict M48, the remaining task is to bound the actual projected denominator
cost at the served primes in the same normalization that controls the ordinary
norm. The numerical example uses d = 9239 and p = 535919. Keep the level-prime
and ordinary-place dependencies visible in the final audit. S5 and S5.P are on
hold. Formal receipts identify their own commit, compiler and scope.
