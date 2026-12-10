# R3 S2: height-independent selection and the finite-height density boundary

Base: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
Status: rigorous derivation; Lean source and qualification are tracked separately.

## New actual-source reduction

Let `S` be the literal original S2.04 supplier:

For every `1/2 < beta < 1` and `T >= 0`, there is an allowed prime `d`
with `TwistsAvoid d beta T` and the eventual same-prime upper
`primeError d 18480 x <= x^(beta-1)`.

Then `S` is equivalent to the following apparently stronger statement `H`:

For every `1/2 < beta < 1`, there is one allowed prime `d` satisfying
`TwistsAvoid d beta T` for **every** `T >= 0`, together with the same eventual
pointwise upper at exponent `beta-1`.

This changes the prime/height quantifier order, not the exponent family. The
prime may still depend on beta; neither a common prime for all beta nor a
CountRich population is asserted. The eventual cutoff is for the same selected
prime and does not change with the finite-height parameter.

### Proof of S => H

1. The existing actual `untwisted_nonvanishing_of_selected_prime_pointwise_supplier`
   implies that every `entireL chi` at modulus 18480 is nonzero throughout
   `Re rho > 1/2`. This uses the full supplier, not one selected instance.
2. Fix beta and choose `1/2 < alpha < beta`. Apply S at `(alpha, 0)` to obtain
   one allowed prime d, its real-axis avoidance, and its eventual upper.
3. The actual polar/Landau receiver
   `weightedResidue_eq_zero_of_selected_prime_upper` forces
   `weightedResidue d rho = 0` at **all heights** whenever `alpha < Re rho`.
4. Fix any rho with `beta <= Re rho`. If `1 <= Re rho`, use the existing
   `entireL_ne_zero` directly for each twisted character. Otherwise
   `0 < Re rho < 1`, so rho is neither 0 nor 1. The actual normalized
   residue identity and `weightedResidue_eq_zero_iff_total_orders_eq` give
   equality of the untwisted and twisted total natural-number orders.
   Every untwisted summand is zero by step 1. Thus the twisted total is zero,
   and nonnegativity forces every twisted summand to be zero. The actual
   order-zero/nonvanishing equivalence then proves every twisted entireL is
   nonzero at rho. This conclusion is independent of its imaginary part.
5. Hence the same d satisfies `TwistsAvoid d beta T` for every nonnegative T.
   For x >= 1, `x^(alpha-1) <= x^(beta-1)`; the original eventual upper at
   alpha therefore supplies the required upper at beta. No fixed amplitude
   absorption at an equality endpoint is used.

### Proof of H => S

For a requested beta and T, choose the prime from H at beta and instantiate
its universal finite-height avoidance at T. Preserve its eventual upper.

### Arithmetic and provenance limits

There is **no** `SevenEighthsNonvanishing` premise in this equivalence. Its
necessary direction uses the inherited actual polar/Landau argument, the exact
order formula and the existing actual order/nonvanishing theorem. It does not
import the hybrid supplier or its historical calibration. Their declarations
must still be excluded by a full closure audit before any independence claim.

Coincident zeros are handled by total orders. Once the untwisted total is zero,
there are no negative natural-number orders available to cancel a positive
twisted order. Pairwise matching of characters is never assumed. The actual
`entireL` definitions already regularize the principal character at one; the
proof handles Re rho >= 1 through its actual nonvanishing theorem and excludes
rho=0,1 in the algebraic quotient step. No Euler factor is divided out.

This equivalence does not prove S, H, or any all-height zero-free estimate. It
shows that successful full-range S2 supply necessarily supports a selected
all-height zero-free quadratic-twist family. It is not a reduction to untwisted
fixed-modulus nonvanishing alone: step 3 still uses the selected pointwise upper.

## Exact finite-height density audit

The authenticated source `Zeta23Arithmetic/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean`
contains `zero_density_quadTwist` and `exists_entireL_quadTwist_ne_zero`.
Its provenance is Alpoge / Claude / Anthropic, lsernau/grh-lean revision
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0. The source cites Jutila,
*On mean values of Dirichlet polynomials with real characters*, Acta Arith.
27 (1975), 191-198. This audit is of the checked-in derivation and makes no
independent claim that this source alone fully formalizes every literature input.

For each fixed character, eta > 0 and fixed real height y, the declaration gives

`#{d <= X : a twisted zero has Re rho >= 1/2 + 9 eta and |Im rho| <= y}`
`= O(X^(1-eta/2))`.

The height is fixed **before** the big-O witness. The proof explicitly obtains
a positive lower bound `c` for `norm gaussianMellin` on the compact rectangle
`[1/2,1] x [-y,y]`, through `exists_pos_le_norm_gaussianMellin`. It then takes
the prime-size threshold from `T^(2 eta) > K / c^2`. Consequently the threshold
depends on the height-dependent compact minimum. The declaration contains no
uniform estimate in y for c or for the resulting cutoff.

The final existence proof chooses eta with `9 eta < min(1,beta-1/2)`, sums the
fixed-height bad-prime bounds over the finite group of 3840 characters, and
contradicts divergence of the allowed prime residue-class sum. This proves a
prime for each fixed y. It neither fixes that prime as y increases nor bounds
the union of the increasing bad-prime sets at all heights.

A logical diagnostic makes the missing step precise: even if each increasing
bad set is finite (hence has a power-saving counting bound), their union may
contain every allowed prime. For example, take the bad set at height n to be
the first n allowed primes. This is a counterexample to the quantifier inference,
not an assertion about actual zeros or the actual exceptional sets.

An all-height passage would need a further uniform or summable exceptional-set
estimate, or a genuinely compact finite candidate pool with every finite
intersection nonempty. None is supplied by the displayed fixed-height density
theorems. No convergence argument based only on selecting a fresh prime at each
height is justified.

Finally, `SevenEighthsNonvanishing` in `PrimitiveCharacterOrders.lean` quantifies
over **all moduli**, with its principal-character exception. Untwisted
nonvanishing only at modulus 18480 cannot discharge that separate premise.

Source byte identities are recorded in `source_identities.json`.
