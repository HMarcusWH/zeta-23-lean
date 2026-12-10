# R3-03: uniform tested depths, filtered-rank cost, and the sharp covolume gain

Source bound: `HMarcusWH/zeta-23-lean@9f62bf89b4e86adcdfea155c2322859bed000bdd`.
This note proves mathematical statements on the literal source carrier. It does not
assert an actual affordable selected family or completed Lean qualification.

## 1. The source quantifiers

`Continuation/M48PhysicalIndexTransfer.lean:m48_marked_family_pivot_matrix`
chooses a vector of natural exponents bounded by `D.jetCeil p` before the
multifold twist. It chooses that vector **after** the p-adic place. The lattice
`Data.integralColumns`, `embValRing`, marked set, and kernel quotient used by the
proof can depend on that place. Its least source-lattice depth is an upper bound
for physical row clearing, not a proof of minimum physical depth. Its local
pivots and matrices can depend on the twist.

For global selection, a row price must be fixed before every place and twist.
It is therefore not sound to assign the exponent obtained at one place to all
places, or to choose a different selected row family at each prime.

## 2. Least uniform physical prime-power depth exists

Fix one datum, the rational scale `q`, a translate set `t`, and an actual row
`v = m48ScaledMap D q s phi` with `s` in `t` and `phi` in `D.integralRamified`.
Assume the literal hybrid scale law. For an exceptional nonlevel prime p put

`Clear_p(v,e) := for every PadicPlace p and every allowed MFoldTwist theta,
Theta theta (p^e v) is integral at that place`.

`M48ServedClearance.m48_clear_projected_row` proves `Clear_p(v,h_p)` for
`h_p = D.m48ProjectedClearance p`. The nonempty subset of natural numbers
satisfying `Clear_p(v,e)` has a least element `e_p(v)`, and

`0 <= e_p(v) <= h_p`.

This is the minimum all-place/all-twist **rowwise natural prime-power** clearing
exponent. It is not the least determinant cost of a matrix acting on several
rows. In particular, this definition leaves quotient relations and non-diagonal
matrices available for further savings.

Clearing is monotone in the exponent: if `a <= b`, multiply the integral row at
exponent a by `p^(b-a)`, an element of the relevant valuation ring. The public
marked physical transfer theorem consequently also gives
`Clear_p(v,D.jetCeil p)` after monotone extension at each place. Thus
`e_p(v) <= min(h_p,D.jetCeil p)` if that source is retained and qualified. The
minimal-depth construction needed here uses only the first, unmarked-clearance
upper bound and does not import the forbidden marked-index price theorem.

## 3. Exact determinant price on one actual selected family

Let `w : M48SelectedPrefix D`. Suppose integers `e(p,i)` are selected before the
place and twist, with `Clear_p(w.y i,e(p,i))` for every nonlevel exceptional p.
At a fixed place and twist take the diagonal matrix with entries `p^e(p,i)`.
It acts on every row of the same family. Its determinant and normalized norm are

`det A_p = p^(sum_i e(p,i))`,

`norm(det A_p) = exp(-(sum_i e(p,i))*log p)`.

The exponent sum includes each row once. The logarithm is indispensable.
Together with the existing level Fourier matrix and the existing identity
receiver away from exceptional places, this proves

`IndexLe w.y (L_N(w.t) + sum_(p in E) sum_i e(p,i)*log p)`,

where `E = (m48ExceptionalPlaces D).erase D.N` and
`L_N(t) = card(t)*dim(Column)*allowedLoss(N)*log N`.

The level is charged exactly once. When the displayed price is at most
`C_D = 5*rowDim*log(1+b^2)*budget`,
`m48_exact_short_of_selected_index` gives the original `ExactShort D` without
adding either a sign premise on delta or a positive-dimension premise. The
fact that this particular construction has nonnegative price does not alter
the target's binders.

Existing quotient pivots can produce a smaller determinant price: their
`sum_(i in J) min(v_i,h_p)` is bounded by the sum of any uniformly clearing
nonnegative row exponents usable on those pivots. A diagonal row-cost criterion
is therefore sufficient, not necessary, for `M48SelectedIndexSupply`.

## 4. A source-specific necessary rank-depth condition

Fix a finite candidate set F of actual short projected rows with the same q
and translates. Retain the source's rowwise norm bound. Let each candidate have
the least uniform depths above (or other uniformly tested nonnegative depths).
For each p and integer k define

`r_p(k) = dim span_C {v in F : e_p(v) <= k}`.

For any independent n-row subset B of F, its rows of depth at most k are an
independent subset of that subspace, so there are at most `r_p(k)` of them.
Therefore

`#{v in B : e_p(v) > k} >= max(0,n-r_p(k))`.

If all these exponents are bounded by `H_p`, the exact layer-cake identity
for natural numbers gives

`sum_(v in B) e_p(v) = sum_(k=0)^(H_p-1) #{v in B : e_p(v)>k}`.

Combining the two displays and summing after multiplication by `log p > 0`,

`sum_p log p * sum_(k=0)^(H_p-1) max(0,n-r_p(k))
 <= sum_p log p * sum_(v in B) e_p(v)`.

Thus a strict affordable diagonal selection at fixed t must satisfy

`sum_p log p * sum_k max(0,n-r_p(k)) <= C_D-L_N(t)`.

For each positive integer a, the simpler necessary inequality is

`a*log p*max(0,n-r_p(a-1)) <= C_D-L_N(t)`.

These are real cost-versus-coverage restrictions on the actual candidate rows.
They go beyond knowing a uniform annihilator and a total rank. They remain
restrictions on the specified rowwise certificate, not lower bounds on the
optimum arbitrary local matrix index. Also, the sum of per-prime minimum row
costs need not be attained by one common family. The simultaneous weighted-rank
criterion developed in the parallel selection note is needed for sufficiency.

The near-spanning threshold is relative to `D.rowDim`, not to the full
candidate span. The existing source only guarantees that the full span reaches
that threshold; it need not leave one whole dimension of additional slack.
A filtering argument must prove the retained rank explicitly.

## 5. The sharp ordinary covolume gain

`m48_selected_prefix_sharp` supplies the bound

`V_sharp = n*(H-mr+L-2*log d)`.

If a new selection uses actual short generators with that rowwise norm, the
same bound survives by the source's Gram determinant inequality. It is not
valid to transfer this bound to arbitrary low-cost linear combinations.

For the strict selected-index receiver the cap remains exactly `C_D`; the
`2*n*log d` ordinary gain does not authorize replacing it by a larger number.

For a separate aggregate route the gain can be retained. The generic
`fixedCompletion_of_relative_span` accepts an arbitrary V and its actual
covolume proof, hence can take `V_sharp` on the same prefix and index. In the
paired aggregate cancellation the short contribution is then

`J_short = 2*delta - 2*n*log d`.

The resulting aggregate expression equals the old expression with
`delta_eff = delta - n*log d`. Consequently the existing scalar near-aggregate
budget applies under `delta_eff <= C_D`, or equivalently
`delta <= C_D+n*log d`, provided the sharpened same-family completion and
remaining retained hypotheses have been established. This is an aggregate-only
price allowance; the actual `IndexLe` still carries delta, never delta_eff.
It does not repair the strict supplier or allow choosing a second witness.

## 6. Served diagnostic, and what it does not measure

The exact finite checks in `served_diagnostic.json` verify primality of 9239 and
535919 by trial division, `-535919 = 1 mod 18480`, and
`535919^((9239-1)/2) = -1 mod 9239`. They also verify
`64^6 > 18480*535919` and `64^39 = 2^234`.

These are consistent with the literal served-prime source fixture. They do
not instantiate an admissible Data object, compute any actual short generator,
or evaluate any physical row depth/rank profile. The source lower bound for
`h_535919` remains a bound on the unmarked uniform clearance construction.
It must not be substituted for a lower bound on `e_535919(v)`.

## 7. Exact outstanding arithmetic

The newly useful target is an upper bound on the rank deficit of the actual
simultaneously cheap candidate set at enough joint cost levels to make the
weighted selection total fit `C_D-L_N(t)`. The definitions of q, actual
short-generator membership, the all-embedding norm, and p/place/twist order
remain fixed. No measured rank-depth distribution is supplied by the existing
uniform-clearance or source-lattice depth existence statements.

All source references in this note are relative to the immutable source bound
at the top. Qualification of those retained arithmetic roots remains separate
from this paper derivation and from compilation of new adapters.
