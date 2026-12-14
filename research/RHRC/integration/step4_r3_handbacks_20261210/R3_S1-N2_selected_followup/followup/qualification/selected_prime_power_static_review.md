# Independent static review: selected-prime power arithmetic

Reviewer: `/root/selection_math`, independent of the candidate author `/root/qualification`.

| Reviewed item | SHA-256 |
|---|---|
| `source/Zeta23/Step4Compression/Weighted/S1/SelectedPrimePowerArithmetic.lean` | `9b2da69033a24834d26e5941d33e16abd929e79289c586a8b69a2c073a312f86` |
| `source/verification/step4-pr333/r3-s1-n2-selected-20261210/ExpectedSelectedPrimePowers.lean` | `f43da723f70dc0e0959ef75acb5923475332cd3e56622cf77d9cc3163fd85b79` |

The three public theorem propositions match the three literal fixture definitions in their mathematical assumptions, quantifiers, and conclusions. No mathematical gap, hidden supplier assumption, weakened target, or visible cast/API mismatch was found in the candidate proof source.

The review checked the exact retained source at base `9f62bf89b4e86adcdfea155c2322859bed000bdd` and the pinned Mathlib source:

- `chiK_cases` in `Zeta23Arithmetic/Lib/General/NumberTheory/QuadFieldSplitting.lean` has precisely the disjunction used by the private dichotomy helper and the ramified proof. `PolarLandau.lean`, imported by actual `PrimeError.lean`, imports that module.
- `chiK` is a multiplicative character on `ZMod d`. The private natural-power helper matches the natural cast-power rewrite and `map_pow`.
- `ArithmeticFunction.vonMangoldt.residueClass` in `Mathlib/NumberTheory/LSeries/PrimesInAP.lean` is the indicator of the cast equality used in each `simp` branch.
- `even_iff_exists_two_mul` produces `k=2*j`. `Nat.not_even_iff_odd` produces an `Odd` witness `k=2*j+1`. The candidate's `pow_mul` and `pow_add` rewrites match those forms.
- `vonMangoldt_apply_pow` takes the nonzero-exponent hypothesis, and `vonMangoldt_apply_prime` takes primality. The candidate supplies both. The positive-exponent premise in the ramified root excludes the zero-power exception; the unramified root correctly includes exponent zero.
- The prime-input branch excludes `p=d` by the literal allowed residue `9239≠1` in `ZMod 18480`. The symmetry of `chiK_eq_legendreSym` matches the integer-valued symbol in the literal fixture, and coercion into the real weight preserves the two/zero alternatives.

This is a static mathematical and API review. The reviewer did not invoke Lean, check an exported theorem, or rebuild dependencies. It is not a compilation receipt, an axiom audit, a proof of the cubic counting bound, or a selected-prime supplier.
