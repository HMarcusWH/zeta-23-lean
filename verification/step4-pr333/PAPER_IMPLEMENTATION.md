# Step 4 paper implementations

The `Step 4 paper proofs` workflow stages the draft's sources with the pinned
Lean 4.35.0 compact arithmetic package. Four jobs check the original paper claims.

| Job | Entry point | Inputs and scope |
|---|---|---|
| Long | `S34Plus.long_forms_independent` | Arbitrary caller-supplied prefix, including zero dimension. The trace completion, forward determinant height, reciprocal row-positive comparison and eighth-price estimate give coefficient 5/2, then the frozen coefficient 3. |
| Selector | `Continuation.FixedPrimeBalancedSelector` | The absolute residual at the fixed choices 24T and T² is at most exp(−T) eventually, uniformly over the allowed coefficient. These estimates follow from power and stretched-exponential tails respectively. The existing generic polar theorem supplies an unconditional arithmetic selector. The cofinal window comparison preserves the order of the coefficient, the scale and the prime. |
| Prime | `Continuation.BoundaryPrimePopulation` and `Continuation.AttributedPrimePopulation` | Finite Abel summation identifies the centered prime sum with its exact partial-sum integral for real x≥1. The 7/8 boundary estimates give the restricted population results once the actual shifted formula, line bound, zero strip and local counts are supplied. The separate all-exponent population theorem uses the credited geometric estimate in ArithmeticOnly. |
| Normalization | `Continuation.M48HybridNormalization` | One rational scale gives zero local index on eligible unmarked primes, including the ramified prime. The witness feeds the existing trace-to-tagged equivalence. The served and level-prime bounds retain their source attribution. |

## Assembled routes

Five further jobs compile the registered route compositions against that same compiler. The statement registry and independently recorded source for the checks are pinned to `d9113866290e030b5445d1766d052cc77a712e1b`. The 54 in-scope registration rows comprise 51 implementations at the planned names and three hybrid alternatives. Four source joins have prose specifications. Their Lean bodies and axioms are checked, and the receiving frozen endpoints have separate type comparisons. The historical ledger records admission separately from source assembly.

| Job | Registered roles | What the assembled route uses |
|---|---:|---|
| Weighted | 7 | S1 all-exponent, null-sequence and selected-prime cofinal suppliers and terminals, plus the S2 pointwise supplier. An additional S2 terminal uses the selected-prime Landau argument. They share the M48 hybrid, the row-positive M49 bound at 23/2, M50 rebasing and the M51 selector. |
| Spectral | 13 | M47 supplies direct coverage. M43 supplies the physical inner product, covariance and repeated eigenvalues for the isotypic coverage calculation. Each spectral branch uses its own coverage witness with the permitted S3 short normalization. |
| Completion | 18 | S4, S4.Q and S34 take the determinant, reciprocal height and local price from the selected prefix. The S34 joint receipt exposes one tag, row family and local index for both the quotient and defect, together with the quarter-price and 23/2 bounds. Four terminals consume the corresponding defect, quotient and principal-upper receivers. The hybrid normalization retains the served-prime and level-prime inputs. |
| Covolume | 10 | S34P combines a common quotient receipt, the selected-family lower bound, aggregate budget and positive row dimension. For exact short, its prime upper and its terminal, the code exposes separately named hybrid instantiations and a conditional exact terminal accepting a normalization on every arithmetic datum. |
| Rebasing | 6 | S34S has relaxed-power and balanced-window suppliers on the rebased data. Each has a Gamma-selector terminal and a retained-selector terminal. A separate comparison checks the M51 signed selector against the original signed-window proposition. |

The implemented strict-to-hybrid substitutions are `short_family_covolume_via_hybrid`, `prime_error_via_joint_covolume_hybrid` and `riemannHypothesis_s34plus_joint_covolume_hybrid`. A future independent M48 normalization can enter `riemannHypothesis_s34plus_joint_covolume_of_normalization` directly. The mathematical inputs shared by several terminal declarations must be counted when assessing independence.

Run `python3 -B verification/step4-pr333/test_assembly.py` for the source registration and dependency-log tests. For full Lean checks, the hosted workflow builds each group in a clean arithmetic stage, checks declaration types and axioms, traverses the proof dependencies, and compares independent kernel exports. Each receipt records its own commit and compiler. [Frozen contracts](CONTRACTS.json) · [Assembly checks](qualify_assembly.py)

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
