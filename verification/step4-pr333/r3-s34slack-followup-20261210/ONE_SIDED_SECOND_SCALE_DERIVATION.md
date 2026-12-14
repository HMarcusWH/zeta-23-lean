# R3-05 follow-up — actual balanced windows from a one-sided lower tail

## Result and source boundary

The missing adapter from the actual source's `FixedPowerTail (5/48)` to the original balanced-window definition is mathematically valid. It does not need an eighth-power tail, an estimate for the modulus-one error, or a favorable choice of one second scale. It works uniformly for every second scale in the original interval, with the coefficient A_x=0 chosen before u.

Six candidate roots are supplied in two modules. The generic two-root module imports only narrow Mathlib modules. The four-root actual module uses the actual `primeError`, the existing `PointwiseWindowGood`, the frozen `balancedGood`, and the existing conditional 43/48 contour theorem. Compilation and later qualification phases must be reported from their actual receipts; this derivation does not assert that they ran.

Independent expectations were authored at 2026-12-10T01:55:13Z, before candidate source was written at 2026-12-10T01:56:37Z. The actual expectations expand the complete residual, fixed-prime, fixed-amplitude, complete-window and A-before-u quantifiers. They also expand the full Family003 nonvanishing premise and the actual absolute exponent 5/48. Explicit hypothesis binders avoid the previous arrow/equivalence-precedence defect.

## 1. Exact target and the required sign

The frozen target has t(x)=10^6 log x and requires

exists A_x, 0<=A_x<=exp(t(x)), for every u in [t(x),t(x)^2],

R_M(x)-R_M(exp u)+A_x R_1(exp u) <= C x^(-1/2+s).

Choose A_x=0. This admissible choice is made before u, and the same prime d still occurs in both actual error functions. The term that needs second-scale control is **-R_M(exp u)**. Thus only a lower bound for R_M is needed. An upper tail for R_M or any tail for R_1 is unnecessary for this construction.

Suppose a fixed D>=0 and exponent alpha>=0 satisfy

-R(y) <= D y^(-alpha) for all sufficiently large y.

If

10^6 alpha >= 1/2-s,

then for all sufficiently large x, simultaneously for every u>=10^6 log x,

-R(exp u) <= D exp(-alpha u)
           <= D exp(-10^6 alpha log x)
           =  D x^(-10^6 alpha)
           <= D x^(-1/2+s).

The quantified statement is stronger than the original closed interval requirement because it controls every u above the original left endpoint. It never replaces `exists A_x forall u` by `forall u exists A` or by a favorable selector.

The threshold is fixed before x and u. For example, if the original lower tail holds for y>=Y0 with Y0>=1, one can take X=max(2,Y0^(1/10^6)). For x>=X and u>=10^6 log x, exp u>=x^(10^6)>=Y0. The Lean proof uses the equivalent eventual/filter construction, first choosing a logarithmic tail threshold U and then a first-scale threshold X.

The exponent-margin equality is allowed: the amplitude D is kept explicitly instead of being absorbed into a coefficient-one bound. Strict exponent slack is therefore not necessary for this fixed-amplitude target. If a separate receiver needs coefficient one, its strict-slack absorption must be performed separately.

## 2. Smallest power exponent for this zero-coefficient conversion

For a fixed requested 0<s<1/2, the critical lower-tail exponent is

beta_s=(1/2-s)/10^6.

Taking alpha=beta_s gives the previous bound with equality in the margin. A single exponent

alpha_critical=1/2000000

suffices for every s>0. The second generic root is this explicit specialization.

Here “critical” is sharp **among single fixed pure-power lower bounds used to guarantee this conversion for all s>0 from that bound alone**. If 0<=alpha<1/2000000, choose 0<s<1/2-10^6 alpha. For the model R(y)=-y^(-alpha), the left-endpoint ratio to the desired second-scale rate is x^(1/2-s-10^6 alpha), which tends to infinity. This is a statement about what the given envelope implies; it is not an actual-prime-error counterexample.

It is not a globally weakest functional tail condition. For example, a fixed logarithmic loss at the critical exponent,

-R(y) <= D y^(-1/2000000) (log y)^m, with fixed m>=0,

still suffices for each s>0. Choose 0<epsilon<min(s/10^6,1/2000000). Eventually (log y)^m<=y^epsilon, so the resulting nonnegative power exponent alpha=1/2000000-epsilon satisfies 10^6 alpha>1/2-s. The generic conversion applies with a threshold that may depend on s. Thus the critical pure-power comparison does not exclude weaker functional bounds with absorbable logarithmic losses.

There is also a paper-level necessity statement for the **uniform zero-coefficient second-scale-error bound**, not for the unrestricted balanced target. Suppose one fixed D bounds -R(exp u) by D x^(-1/2+s) for every sufficiently large x and all u in the literal interval. At sufficiently large x, u=t(x) is in that interval. Given a sufficiently large y, choose x=y^(1/10^6) and u=log y=t(x). This yields

-R(y) <= D y^(-(1/2-s)/10^6).

Therefore, for 0<s<1/2, existence of a fixed-amplitude lower tail at beta_s is equivalent at paper level to existence of the stated uniform second-scale error bound with A=0. The converse is the generic candidate at the equality margin. This necessity direction is not one of the six Lean roots and is not claimed compiled.

The threshold is not a minimality assertion for general nonzero A_x. Actual cancellation involving R_1 could allow a different mechanism, and this work neither excludes nor supplies such cancellation.

## 3. Complete cofinal windows with the same prime and fixed amplitude

Assume `PointwiseWindowGood s d`: d is allowed, and some fixed C_d>0 supplies arbitrarily late complete intervals [Y,Y^(3/2)] on which

R_{d,18480}(x) <= C_d x^(-1/2+s).

Assume additionally a one-sided lower tail for the same actual function, with fixed D_d>0 and alpha satisfying the displayed margin. Obtain its first-scale threshold X. Given any requested B, use the original pointwise-window hypothesis at max(B,X). This selects one complete window beyond X; no window is truncated or replaced by a single point.

For every x in that window, take A_x=0. For every u in the original second-scale interval,

R_{d,18480}(x)-R_{d,18480}(exp u)+0*R_{d,1}(exp u)
 <= (C_d+D_d) x^(-1/2+s).

The balanced amplitude C_d+D_d is fixed before all later windows, x and u. It may depend on the fixed prime and the requested tolerance, as the frozen target permits. This proves the literal `balancedGood s d` conclusion without changing a quantifier.

An eventual one-sided first-scale upper is a sufficient special case: choose Y beyond its threshold, giving complete windows. The new receiver accepts the weaker existing cofinal-complete-window hypothesis. A bound for one favorable first-scale point remains insufficient.

## 4. The actual exponent 5/48 and the Family003 premise

The source definition is

FixedPowerTail alpha R := exists D>0, eventually |R(y)|<=D y^(-alpha).

The existing actual source theorem is

`Continuation.primeError_power_tail_of_seven_eighths`

with declared parameters and hypotheses:

- `hNV : SevenEighthsNonvanishing`;
- natural d and M, instances `[Fact d.Prime]` and `[NeZero M]`;
- d % 8 = 7;
- Nat.Coprime M d.

Its conclusion is `FixedPowerTail (5/48) (primeError d M)`.

The explicit nonvanishing interface is

for every nonzero natural q, every Dirichlet character chi modulo q, and every complex z,
if Re(z)>7/8 and not (chi=1 and z=1), then chi.LFunction(z) is nonzero.

This is the repository's Family003 interface. The new work does not prove or admit it. Current source-only or historical receipts are not substituted for exact dependency and kernel qualification.

The source proof applies the actual 43/48 left-line estimate, the upper and lower horizontal limits, the actual right-line identity, and the contour shift. Its displayed amplitude is fixed by the contour estimate before x. For an allowed prime and M=18480, the mod-eight and coprimality hypotheses come from `allowed_prime_facts`.

At the original second scale,

10^6*(5/48)=312500/3 > 1/2.

Hence this actual exponent is more than sufficient for every s>0. The absolute bound gives the required lower bound by -R<=|R|, after which the new uniform-u adapter applies. **The exponent remains 5/48 throughout. No EighthPowerTail conclusion is inferred or used.**

### A subpower envelope does not by itself give uniform second-scale control

Let K=10^6. Suppose the only available lower-tail information is an envelope

-R(y) <= D exp(-c (log y)^beta), with c>0 and 0<beta<1.

At the original left endpoint u=K log x, this envelope becomes D exp(-c K^beta (log x)^beta). For 0<s<1/2, its ratio to the desired rate x^(-1/2+s), apart from the fixed amplitude D, is

exp((1/2-s) log x - c K^beta (log x)^beta) -> infinity.

Indeed, (log x)^beta/log x tends to zero, so the positive linear term in log x dominates. No fixed change of amplitude makes this envelope imply the required left-endpoint power bound. This diagnoses the strength of the envelope only: it does not show that the actual primeError violates the required bound, since the actual error can be smaller or have a favorable sign. It also makes no impossibility assertion about the unrestricted balanced residual with nonzero A_x.

An estimate obtained by selecting a favorable u=T^2, with T=K log x, establishes only that selected-time bound. It cannot replace the frozen requirement for every u in [T,T^2], which includes u=T once T>=1. Any classical APVK route providing such a subpower envelope therefore remains distinct from the explicit Family003 power-tail route above. The latter's actual exponent 5/48 supplies the uniform comparison already at the original left endpoint; the subpower envelope alone does not.

## 5. Exact current receiving chain

The first two generic roots control the second scale and its critical specialization. The first actual root accepts the minimal displayed one-sided lower-power premise. The next actual root consumes the existing absolute `FixedPowerTail (5/48)` at its literal exponent.

The actual equivalence

balancedGood(s,d) iff PointwiseWindowGood(s,d)

then follows under explicit `SevenEighthsNonvanishing`. Its balanced-to-pointwise direction reuses `pointwise_window_good_of_balanced`, retaining the original M51 signed-selector dependency. Its pointwise-to-balanced direction uses the new zero-coefficient adapter and the actual conditional contour theorem. This does not equate the original Gamma and retained-window qualification groups.

The final root gives the exact S34S.08 balanced supplier iff, for every s>0,

CountRich {d | PointwiseWindowGood s d},

under the same explicit Family003 premise. Equality of the actual prime sets, not a reversal of MassInf implication or a selected-prime argument, supplies the population equivalence. The CountRich first-scale population is still open mathematics.

The already delivered clipped-grid arithmetic reduction can feed `PointwiseWindowGood`; it is not reconstructed or counted again here. Likewise, the signed uniform-price obstruction is unchanged. The new work specifically resolves the mismatch between the available conditional 5/48 contour tail and the older receiver's hardcoded eighth-power premise.

## 6. What remains

1. Qualify the actual contour and retained M51 dependency chains on the exact source, including the Family003 supplier where available. The new generic adapter does not prove those analytic inputs.
2. Prove a rich population of fixed-prime cofinal complete first-scale windows, or the already reduced finite-grid arithmetic input, with fixed positive amplitudes. A selected prime alone does not give CountRich.
3. Run exact fixture/candidate comparisons and all required qualification phases for these new roots. Generic narrow qualification, actual-source qualification and central admission are separate.

The original S34S.08 suppliers and terminal dispositions remain unchanged until those obligations are met.
