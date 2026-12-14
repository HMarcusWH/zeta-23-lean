# Fixed-prime selected arithmetic: source-specific investigation

## Disposition and scope

**The full target `I333.S1.SELECTED.TARGET` is still open. This investigation does not construct its required prime for arbitrary positive κ.** It identifies a concrete one-sided estimate for an actual prime sum that would supply one fixed prime, and checks why the available finite-height zero-density, residue-cancellation, and finite-family averaging mechanisms do not prove that estimate.

This is a mathematical source review and paper derivation, not a Lean compilation or dependency-closure receipt. The source review is based on published follow-up base `5adaf8ab001e84cfbb58b57dc46fcbcdbf47bb04`. The original assigned base was `9f62bf89b4e86adcdfea155c2322859bed000bdd`. Missing retained compact files were read individually from the pinned materialization `699ae49d3838f555eeb4f687d1e083fa3cd5208c` or the exact blob recorded by `SOURCE_LOCK.json`; no broad materialization or cache-writing build was performed.

R2 character-energy obstruction, R3 finite-cutoff saturation, and the previous selection transfer results are reused as existing inputs. They are not presented as new results here. No new population predicate or supplier registry object is introduced. The prime-power parity calculation is concurrent work owned by the parent/qualification lane; this note uses its displayed inequality and derives the fixed-prime implications without duplicating that proof.

## 1. The target and the exact energy

For each κ > 0, b > 1/2, and T ≥ 0, the target requests one prime d such that

\[
d\equiv9239\pmod {18480},\qquad
\operatorname{TwistsAvoid}(d,b,T),
\]

and one constant C > 0 such that, for every real B, some real Y ≥ max(B,2) satisfies

\[
E_d(Y)\le C Y^\kappa.
\tag{1}
\]

The order is `κ,b,T → d,C → B → Y`. The prime and amplitude must stay fixed. No CountRich hypothesis is needed merely to state or use this target. The original source already has a direct theorem `exists_allowed_twistsAvoid` supplying the first two conditions for each finite rectangle; its conclusion contains no energy estimate.

Put M = 18480, φ = φ(M) = 3840, and a = 1/φ. Write R_d(x) for the actual `primeError d M x`. The source defines `weightedRamp d x = x R_d(x)` and

\[
\operatorname{positiveWindowEnergy}(f,Y)
 =\int_Y^{Y^{3/2}}\frac{(f(x)_+)^2}{x^2}\,dx.
\]

Consequently, because x > 0 throughout a window with Y ≥ 2,

\[
\boxed{E_d(Y)=\int_Y^{Y^{3/2}} (R_d(x)_+)^2\,dx.}
\tag{2}
\]

This is a complete-window positive second moment. Small signed averages, small values at isolated x, or a changing prime d(Y) do not establish (1). Source: `S1/Targets.lean`, `Weighted/PrimeErrorSource.lean`, and the locked `PositiveEnergyWindow.lean` blob listed in the source appendix.

## 2. The arithmetic source before spectral transformation

The retained arithmetic definitions are

\[
\lambda_d(n)
 =\Lambda(n)\mathbf1_{n\equiv1\ (M)}(1-\chi_d(n)),
\quad \chi_d(n)=\left(\frac nd\right),
\]

\[
\Psi_d(t)=\sum_{n\le t}\lambda_d(n),
\qquad
c_d=\Re\operatorname{logDerivMean}(d,M,1),
\]

and the exact finite identity is

\[
R_d(x)
 =\sum_{n\le x}\lambda_d(n)\left(\frac1n-\frac1x\right)
 -a\log x-c_d.
\tag{3}
\]

The coefficient identity is present independently as `lambdaClass_character_coefficient`; the finite Abel identity is `primeError_centered_integral`:

\[
R_d(x)=\int_1^x \frac{\Psi_d(t)-at}{t^2}\,dt-c_d
\quad(x\ge1).
\tag{4}
\]

All prime powers, the congruence class, and the actual logarithmic-derivative constant are retained here. The constant is not an optimization parameter.

### 2.1 Centering follows from the one-sided arithmetic input itself

There is a source-specific way to justify the tail normalization under either sufficient arithmetic estimate in §4, without an additional PNT or M51 premise. Set Δ(t)=Ψ_d(t)−at. Suppose first that

\[
I_-:=\int_1^\infty\Delta(t)_-t^{-2}\,dt<\infty.
\tag{5a}
\]

The exact retained Dirichlet-series identity `lambdaClass_series_pole_and_regular` is

\[
F_d(s)=\sum_{n\ge1}\lambda_d(n)n^{-s}
 =\frac a{s-1}+\operatorname{logDerivMean}(d,M,s)+a
 =\frac{as}{s-1}+\operatorname{logDerivMean}(d,M,s).
\]

Because λ_d(n)≥0, Tonelli gives F_d(s)/s=∫_1^∞Ψ_d(t)t^{−s−1}dt for real s>1; the convergent source series makes the integral finite. Subtracting a/(s−1) and taking real parts therefore gives, without a PNT boundary estimate,

\[
\frac{\Re\operatorname{logDerivMean}(d,M,s)}s
 =\int_1^\infty\Delta(t)t^{-s-1}\,dt.
\tag{5b}
\]

The additive a in the Dirichlet-series formula is essential: it is what converts a/(s−1) into as/(s−1). The source's principal-character regularization and the −1 in `logDerivMean` must not be dropped. Absolute convergence on s>1 legitimizes the finite-valued Tonelli identity and subtraction. The actual `entireL_ne_zero` input at Re s=1 makes the finite sum of logarithmic derivatives continuous at 1; the left side tends to the actual c_d.

Take s_n=1+1/(n+1), decreasing to 1. On t≥1 the kernels t^{-s_n−1} increase to t^{-2}. Monotone convergence and (5a) give

\[
J_n^-:=\int_1^\infty\Delta(t)_-t^{-s_n-1}dt\longrightarrow I_-<\infty.
\]

Equation (5b) then gives

\[
J_n^+:=\int_1^\infty\Delta(t)_+t^{-s_n-1}dt
 =\frac{\Re\operatorname{logDerivMean}(d,M,s_n)}{s_n}+J_n^-
 \longrightarrow c_d+I_-<\infty.
\]

A second application of monotone convergence proves that the positive-part integral is finite and equals c_d+I_-. Hence Δ(t)t^{-2} is absolutely integrable and

\[
c_d=\int_1^\infty\Delta(t)t^{-2}dt,
\qquad
\boxed{R_d(x)=-\int_x^\infty\Delta(t)t^{-2}dt.}
\tag{5}
\]

The two estimates proposed in §4 imply (5a): the pointwise lower estimate gives an integrable negative-part power, and the dyadic mean estimate gives a convergent geometric sum by Cauchy–Schwarz. Also Ψ_d=P_d+H_d with H_d≥0, so the negative part of the full discrepancy is at most that of the prime-only discrepancy. Thus (5) follows from the proposed one-sided arithmetic estimate, the **existing exact Dirichlet-series normalization**, nonvanishing at 1, and monotone convergence. It does not silently add an all-height cancellation, fixed-strip, or PNT hypothesis to that estimate. This paper proof has not been exported as a new Lean theorem.

### 2.2 Independent classical justification for an arbitrary fixed d

For general fixed d, published prime distribution also justifies the normalization, independently of any square-root-scale estimate. Let q=Md and use the residues a₀ with a₀≡1 (M) and χ_d(a₀)=−1. Their number is (d−1)/2. Koukoulopoulos, Theorem 1.1, supplies

\[
\psi(x;q,a_0)=\frac{x}{\varphi(q)}
 +O\!\left(xe^{-c_A(\log x)^{3/5}(\log\log x)^{-1/5}}\right)
\quad\bigl(q\le(\log x)^A\bigr).
\]

For fixed q this range holds eventually. Sum over the stated residues with weight two; the remaining ramified powers contribute only O_d(log x). Since φ(q)=3840(d−1), this gives Ψ_d(x)=x/3840 plus an integrable, subpower error after division by x². The normalization then follows from (5b), or directly from the preceding argument. This is a cited paper-level implication, not a newly formalized project input: [Koukoulopoulos, *Pretentious multiplicative functions and the prime number theorem for arithmetic progressions*, Theorem 1.1](https://dms.umontreal.ca/~koukoulo/documents/publications/pnt.pdf).

Its role is limited. It proves exact centering and R_d(x)→0 for an arbitrary fixed d, and supports the wide-exponent statement in §5. It does **not** prove the small-κ arithmetic estimate. The sufficient implication in §4 already has the source-specific centering proof in §2.1 and does not need this external PNT theorem as an extra premise.

### Why approximate centering is dangerous

If c_d is replaced by c_d−e, the new error is R_d+e. Since the correctly centered R_d tends to zero, e > 0 gives, eventually,

\[
\int_Y^{Y^{3/2}}((R_d(x)+e)_+)^2dx
 \ge \frac{e^2}{4}(Y^{3/2}-Y).
\]

For e < 0 that artificial energy is eventually zero. Thus a fixed centering error can either manufacture a large energy or falsely manufacture a good prime. Estimates on finite character sums must include the exact d-dependent constant or the correctly normalized tail.

## 3. Use the actual parity cancellation to isolate primes

Let

\[
P_d(t)=\sum_{p\le t}\log p\,\mathbf1_{p\equiv1\ (M)}(1-\chi_d(p)),
\qquad H_d(t)=\Psi_d(t)-P_d(t).
\]

For an allowed d, the ramified prime p=d is not congruent to 1 modulo M. Therefore

\[
\boxed{P_d(t)=2\sum_{\substack{p\le t,\ p\equiv1\ (18480)\\(p/d)=-1}}\log p.}
\tag{6}
\]

The concurrent arithmetic audit establishes the specific simplification: every unramified even prime power is killed by 1−χ_d(p)^{2j}; among even powers only the ramified d^{2j} can survive. Using its stated higher-power estimate, for t ≥ 1,

\[
0\le H_d(t)\le t^{1/3}\log t+\tfrac12\log t.
\tag{7}
\]

This estimate is an actual arithmetic simplification, unlike replacing the full window by a selected subset. Its formal validation status belongs to that lane's separate receipt.

Define

\[
K_{d,\mathrm{hp}}=\int_1^\infty H_d(t)t^{-2}dt
 =\sum_{\substack{n=p^k,\ k\ge2}}\frac{\lambda_d(n)}n,
\qquad c_{d,\mathrm{prime}}=c_d-K_{d,\mathrm{hp}},
\]

and let R_{d,prime} be the prime-only version of (3) with this exact adjusted constant. Tonelli and (7) justify the finite correction. Then

\[
R_d(x)=R_{d,\mathrm{prime}}(x)-Q_d(x),
\qquad
Q_d(x)=\int_x^\infty H_d(t)t^{-2}dt\ge0,
\tag{8}
\]

This prime-power subtraction identity is **unconditional from the finite arithmetic identity and summability of the higher-power terms**. It does not use (5), PNT, an asserted limit for the full error, or the missing lower estimate. In contrast, writing the prime-only error itself as a centered integral from x to infinity requires the normalization proved in §2.1 under the proposed arithmetic estimate, or the published fixed-modulus input in §2.2.

The explicit bound for x≥1 is

\[
Q_d(x)\le
 \tfrac32x^{-2/3}(\log x+\tfrac32)
 +\tfrac12x^{-1}(\log x+1)
 \le2x^{-2/3}(\log x+\tfrac32).
\tag{9}
\]

In particular, the higher powers help the desired one-sided upper:

\[
(R_d(x))_+\le(R_{d,\mathrm{prime}}(x))_+.
\tag{10}
\]

The correction is also negligible in the actual energy norm. Writing L=log Y, the combined bound in (9) gives, for Y≥1,

\[
\begin{aligned}
0\le\int_Y^{Y^{3/2}}Q_d(x)^2dx
&\le4\int_Y^\infty x^{-4/3}(\log x+\tfrac32)^2dx\\
&=12Y^{-1/3}\left[(L+\tfrac32)^2+6(L+\tfrac32)+18\right]
\le351.
\end{aligned}
\tag{11}
\]

The middle expression tends to zero as Y→∞. It is the tail integral of a nonnegative function, so its maximum for Y≥1 is its value at Y=1, namely 351. Define the prime-only positive energy by

\[
J_{d,\mathrm{prime}}(Y)
 :=\int_Y^{Y^{3/2}}(R_{d,\mathrm{prime}}(x)_+)^2dx.
\]

Since R_{d,prime}=R_d+Q_d with Q_d≥0, positive parts satisfy

\[
(R_d)_+\le(R_{d,\mathrm{prime}})_+\le(R_d)_++Q_d.
\]

Squaring the upper inequality with (u+v)^2≤2u^2+2v^2 and integrating therefore gives

\[
\boxed{E_d(Y)\le J_{d,\mathrm{prime}}(Y)\le2E_d(Y)+702}
\qquad(Y\ge1).
\]

These correction-energy estimates are **paper derivations only**; they are not newly compiled Lean roots.

No cancellation between different primes d is used in this reduction. The remaining difficulty lies already in the prime-only count (6).

## 4. A concrete sufficient arithmetic estimate for one fixed prime

Fix κ > 0, b > 1/2 and T ≥ 0. Choose a number

\[
0<\eta<\tfrac12,\qquad3\eta\le\kappa.
\]

For example η = min(κ/6,1/8) always has the required strict room. A sufficient arithmetic assertion would be the existence of an allowed prime d satisfying the **requested** `TwistsAvoid d b T`, together with constants A > 0 and x₀, such that

\[
\boxed{
2\sum_{\substack{p\le t,\ p\equiv1\ (18480)\\(p/d)=-1}}\log p
 \ge\frac{t}{3840}-A t^{1/2+\eta}
\qquad(t\ge x_0).
}
\tag{12}
\]

This is a lower estimate for a concrete nonsplit-prime Chebyshev sum. It is not a CountRich premise and it does not change the conductor when t changes. It is a **sufficient estimate, not a necessary consequence of Good**. The available source does not prove (12) for the selected avoiding d at arbitrarily small η.

Here is the quantitative implication, including its sign. Put Δ_d(t)=P_d(t)−at. First, this estimate makes the prime-only negative discrepancy integrable against t^{-2}. Since H_d≥0, §2.1 applies to the full discrepancy. Subtracting the integrable H_d term and using c_{d,prime}=c_d−K_{d,hp} then proves, with the exact centering,

\[
R_{d,\mathrm{prime}}(x)=-\int_x^\infty\Delta_d(t)t^{-2}dt.
\]

The lower bound Δ_d(t) ≥ −A t^{1/2+η} therefore gives an upper bound on the error:

\[
R_d(x)\le R_{d,\mathrm{prime}}(x)
 \le\frac{A}{1/2-\eta}x^{-1/2+\eta}.
\tag{13}
\]

Consequently, for Y ≥ max(2,x₀),

\[
\begin{aligned}
E_d(Y)
&\le\frac{A^2}{(1/2-\eta)^2}
       \int_Y^{Y^{3/2}}x^{-1+2\eta}dx\\
&=\frac{A^2}{2\eta(1/2-\eta)^2}
       (Y^{3\eta}-Y^{2\eta})\\
&\le\frac{A^2}{2\eta(1/2-\eta)^2}Y^\kappa.
\end{aligned}
\tag{14}
\]

The same d and the displayed amplitude work for every sufficiently late window, which is stronger than the required cofinal statement. For a requested B, take Y ≥ max(B,2,x₀). No subsequent choice depends on another prime or another arithmetic estimate.

At η=0 a square-root lower error would give R_d(x) ≤ 2A x^{-1/2} and E_d(Y) ≤ 2A² log Y. This supplies every κ > 0 after absorbing the logarithm, but does not by itself supply a bounded κ=0 energy. At η=1/2 the tail integral used in (13) stops converging; that endpoint cannot be included in this argument.

### A weaker mean estimate with the same arithmetic content

A pointwise lower bound is not necessary for this method. A concrete weaker sufficient input is a dyadic mean-square bound on the **negative part of the actual prime-count discrepancy**:

\[
\int_u^{2u}(\Delta_d(t)_-)^2dt\le A u^{2+2\eta}
\qquad(u\ge u_0),\quad0<\eta<\tfrac12.
\tag{15}
\]

This is still an unproved arithmetic estimate for one fixed avoiding d, not a supplied assumption hidden inside a definition. Cauchy–Schwarz on [u,2u] gives

\[
\int_u^{2u}\Delta_d(t)_-t^{-2}dt
 \le\sqrt{7A/24}\,u^{-1/2+\eta},
\]

because the integral of t^{-4} is 7/(24u³). These bounds first establish the negative-part integrability needed by §2.1, without assuming any centered-tail formula. After that normalization is proved, summing the dyadic tail beginning at x yields

\[
(R_d(x))_+\le
 \frac{\sqrt{7A/24}}{1-2^{\eta-1/2}}x^{-1/2+\eta}.
\]

The corresponding fixed energy amplitude is

\[
\frac{7A}{48\eta(1-2^{\eta-1/2})^2}
\]

at exponent 3η. This calculation identifies a genuine one-sided prime-count second moment that would be enough; proving (15), jointly with the specified avoidance condition, remains the missing work. It does not merely repackage the target energy, since it controls the unsmoothed Chebyshev discrepancy on every dyadic interval and allows only its negative part to contribute.

## 5. What existing decay rates actually supply

For example, the fixed-d PNT input in §2.2 implies the convenient weaker tail estimate

\[
R_d(x)=O_d((1+\sqrt{\log x})e^{-c_d'\sqrt{\log x}}).
\]

Substituting this bound into (2) yields an upper of size Y^{3/2−o(1)}, not an upper at an arbitrary fixed exponent κ < 3/2. Keeping the sharper Vinogradov–Korobov error changes the subpower factor but does not remove this fixed-exponent gap. Since R_d(x) tends to zero, it does give Good(3/2,d) and hence Good(κ,d) for κ ≥ 3/2. Coupled with the already available `exists_allowed_twistsAvoid`, this supplies the wide-exponent selected instance at paper level without a CountRich prerequisite. It does not approach κ ↓ 0. No new Lean implementation of that classical fixed-d passage is claimed.

The retained `primeError_bound_of_weighted_residue_cancellation` gives a different conditional route. Under the explicit `SevenEighthsNonvanishing` premise and all-height cancellation of the net signed residue at Re ρ > θ, for θ ≥ 1/16, it yields

\[
|R_d(x)|\le K_d x^{\theta-1}.
\]

For θ > 1/2, the exact energy consequence is Good κ whenever κ ≥ 3(θ−1/2), including equality with amplitude K_d²/[2(θ−1/2)]. At θ=1/2, the energy bound is (K_d²/2)log Y, hence every positive κ. These are existing conditional mechanisms. In particular, `SevenEighthsNonvanishing` is the all-moduli nonvanishing statement displayed in `PrimitiveCharacterOrders.lean`, not an unconditional contour estimate to assume silently. The earlier conditional endpoint κ=9/8 remains unchanged.

## 6. The actual signed residue obstructs cancellation inside the avoided box

For ρ ≠ 0,1, the exact residue is

\[
r_d(\rho)=\frac{N_U(\rho)-N_{T,d}(\rho)}{\phi\,\rho(1-\rho)},
\]

where N_U is the total natural-number multiplicity over the untwisted characters modulo M and N_{T,d} is the total over their quadratic twists. Cancellation is equality of these two total multiplicities, not a matching of characters one by one. This is the existing `weightedResidue_eq_zero_iff_total_orders_eq`.

If d obeys TwistsAvoid(d,b,T), Re ρ ≥ b and |Im ρ| ≤ T, then N_{T,d}(ρ)=0. Thus at any untwisted zero in that rectangle,

\[
\boxed{r_d(\rho)=\frac{N_U(\rho)}{\phi\rho(1-\rho)}\ne0,}
\tag{16}
\]

and the right side is independent of d. The existing residue quantization gives

\[
|r_d(\rho)|\ge\frac1{3840|\rho(1-\rho)|}
 \ge\frac1{3840(1+T^2)}
\quad(0<\Re\rho<1).
\tag{17}
\]

Approximate numerical cancellation at finitely many heights cannot replace equality of multiplicity sums at every relevant zero. The strict subunit normalized bound in the R2 residue audit is sufficient for exact cancellation at an individual site; a non-strict bound permits a multiplicity imbalance of one.

### A necessary all-height consequence of a fixed good prime

There is a useful paper-level consequence of the same localization argument, stated here as a diagnostic rather than a new supplier criterion. Suppose d is allowed, TwistsAvoid(d,b,T), T ≥ 0, b > 1/2, and Good κ d with κ ≥ 0. Then

\[
r_d(\rho)=0\quad\text{whenever}\quad
\Re\rho>\max\{b,\tfrac12+\kappa/3\}.
\tag{18}
\]

This conclusion has no imaginary-height restriction. To check it, assume r_d(ρ) ≠ 0. The source's vanishing at Re ≥ 1 places ρ below 1. Choose κ < h < 3(Re ρ−1/2). The proof of `eventual_weighted_energy_growth_of_untwisted_zero` then applies with the assumed nonzero residue in place of its untwisted-zero lemma: the finite avoidance supplies positivity of real residues to the right of b, and the already assumed r_d(ρ) supplies the retained pole. It gives E_d(Y) ≥ Y^h eventually, contradicting the fixed Good amplitude on its cofinal windows. This is a paper proof adaptation, not a newly compiled root.

The strict inequalities matter. Neither Re ρ=b nor Re ρ=1/2+κ/3 is excluded by this argument. Formula (18) explains why all-height cancellation is strong: it is partly forced by the sought positive-energy bound, rather than a free independent input. Under avoidance, (16) prevents it at every untwisted zero lying in the prescribed rectangle beyond that threshold.

As already established by the R2 obstruction, a supplier for all positive κ and all finite rectangles would exclude every untwisted character zero to the right of 1/2. Choosing only one prime per rectangle removes a population requirement; it does not remove this arithmetic strength. This is a necessary consequence, not a nonexistence proof for the target.

## 7. Fixed finite families: exactly what averaging can and cannot do

Let D={d₁,…,d_r} be a nonempty **fixed** finite family, every member allowed and satisfying the requested rectangle avoidance. Let w_j > 0, Σw_j=1, fixed before Y.

An actual bound

\[
\sum_j w_j E_{d_j}(Y)\le C Y^\kappa
\]

on a cofinal set of horizons would indeed suffice: at each such horizon one member has E_{d_j}(Y) ≤ C Y^κ, and one of the finitely many members is selected on an unbounded subset. That member is the required fixed prime. This is only the elementary finite selection step; the displayed arithmetic energy estimate is not established by knowing a signed family average.

### The Jensen direction is the wrong one for a cancellation argument

The convexity of x↦(x_+)² gives

\[
\left(\sum_jw_jR_{d_j}(x)\right)_+^2
 \le\sum_jw_j(R_{d_j}(x)_+)^2.
\tag{19}
\]

A small left side does not upper-bound the right side. The elementary values A and −A with equal weights already give zero signed mean and positive mean energy A²/2. This example only audits an inequality direction; it is not asserted to model the actual arithmetic fields.

For the actual finite sums, put A_n=Λ(n)1_{n≡1 (M)} and k_n(x)=(1/n−1/x)1_{n≤x}. Define

\[
u=\phi^{-1}\Re\sum_\xi\frac{\widetilde L_\xi'}{\widetilde L_\xi}(1),
\quad
\tau_d=\phi^{-1}\Re\sum_\xi
 \frac{\widetilde L_{\xi\chi_d}'}{\widetilde L_{\xi\chi_d}}(1).
\]

The source constant is c_d=τ_d−u−a. Thus

\[
R_d(x)=U(x)-V_d(x),
\]

\[
U(x)=\sum_nA_nk_n(x)-a\log x+u+a,
\qquad
V_d(x)=\sum_nA_n\chi_d(n)k_n(x)+\tau_d.
\tag{20}
\]

U is the same untwisted component for every d. With V̄=Σw_jV_{d_j}, the exact full-square identity is

\[
\sum_jw_j R_{d_j}(x)^2
 =(U(x)-\bar V(x))^2
   +\sum_jw_j(V_{d_j}(x)-\bar V(x))^2.
\tag{21}
\]

A complete second-moment proof must control both the common centered component and the variance, including the exact constants τ_d. Orthogonality of some χ_d(n) values alone supplies neither.

### The common untwisted pole survives every normalized family average

At an untwisted zero inside the avoided rectangle, (16) holds for every d_j. Therefore

\[
\sum_j w_j r_{d_j}(\rho)=r_{d_1}(\rho),
\]

with the nonzero lower separation (17). In fact this equality holds for any weights summing to one, even if some are signed. Choosing weights summing to zero removes the common pole, but also removes the entire common untwisted component; it gives a relation between errors and does not bound any individual positive energy.

More quantitatively, reuse R2 with b < Re ρ and h < 3(Re ρ−1/2). Each d_j has a threshold beyond which E_{d_j}(Y) ≥ Y^h. Because the family is fixed and finite, take the maximum of those thresholds. Beyond it,

\[
\sum_j w_j E_{d_j}(Y)\ge Y^h.
\tag{22}
\]

For κ < h, no fixed amplitude C can satisfy the proposed upper at cofinally many Y. This does not refute finite-family averaging as a possible method if a new arithmetic inequality can be proved. It shows that such an inequality must confront the common untwisted obstruction, rather than cancel it by a family average.

## 8. Why standard quadratic mean values do not finish the fixed-family problem

The actual `ZeroFreeTwist.lean` proof uses a smoothed mean-square estimate for Jacobi-symbol theta sums, a three-lines estimate, and a compact-rectangle lower bound for its gamma factor. It derives a power-saving exceptional count at each **fixed** height, then selects an avoiding prime. It does not estimate the prime-error energy (2). Increasing the height changes the compact lower bound and the prime threshold; no one-prime passage to all heights is supplied.

A standard quadratic large sieve has the shape

\[
\sum_{\substack{m\le D\\m\text{ odd squarefree}}}
 \left|\sum_{\substack{n\le N\\n\text{ squarefree}}}
 a_n\left(\frac nm\right)\right|^2
 \ll_\epsilon(DN)^\epsilon(D+N)\sum_n|a_n|^2.
\tag{23}
\]

Heath-Brown's original paper is [Acta Arithmetica 72 (1995), 235–275](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/72/3/108575/a-mean-value-estimate-for-real-character-sums), DOI `10.4064/aa-72-3-235-275`. The precise displayed version was verified in Theorem 2.4 of Soundararajan–Young's primary paper, [The second moment of quadratic twists of modular L-functions](https://ems.press/content/serial-article-files/31734?nt=1), JEMS 12 (2010), 1097–1116.

To see the scale problem without assuming a prime-counting asymptotic, take a_n=(log p)/p on primes N < p ≤ 2N in the fixed congruence class, and zero otherwise. Then Σ|a_n|² ≤ (log(2N))²/N. Even for this simpler block sum, dividing (23) by the size r of a fixed allowed prime family gives only

\[
\frac1r\sum_{d\in\mathcal D}
 \left|\sum_{\substack{N<p\le2N\\p\equiv1\ (M)}}
 \frac{\log p}{p}\chi_d(p)\right|^2
 \ll_\epsilon\frac{(DN)^\epsilon(D+N)}{rN}(\log(2N))^2.
\tag{24}
\]

When D and r are fixed and N tends to infinity, the N term removes the desired 1/N decay. The right side has scale N^ε times logarithms, whereas a square-root-scale tail would need a squared size of approximately N^{-1+2η}. Making the conductor family grow with N can improve that average, but then it does not select a fixed member without an additional persistence argument. Also, (24) does not by itself handle the common U or the exact centering in (20).

There is an elementary finite-dimensional reason not to expect unrestricted orthogonality from a fixed family. For N distinct integers coprime to all r chosen primes, form the r×N matrix with entries √w_j χ_{d_j}(n). Its Gram matrix has rank at most r, diagonal entries one, and trace N. Hence its largest eigenvalue is at least N/r. A uniform operator estimate with a constant independent of the growing number of columns is impossible. This is a statement about arbitrary test coefficients, not a disproof of a special estimate for the actual arithmetic coefficients; it identifies the extra arithmetic restriction such a proof would need.

## 9. A concrete attempted construction: exploit a real exceptional-zero surplus

A natural attempt is to choose d whose quadratic twist has a real zero near 1. The sign of that twist's contribution favors nonsplit primes, so it could help a one-sided upper for R_d. The following calculation evaluates this attempt on the actual residue class and explains its failure at the requested quantifiers.

Let q=Md, and let

\[
\mathcal C_d=\{a_0\in(\mathbb Z/q\mathbb Z)^\times:
 a_0\equiv1\pmod M,\ \chi_d(a_0)=-1\}.
\]

Then |C_d|=(d−1)/2 and P_d(x)=2∑_{a₀∈C_d}θ(x;q,a₀). By CRT, every character η modulo q has a unique factorization η=ξ·ψ, where ξ is modulo M and ψ is modulo d. Since ξ(a₀)=ξ(1)=1 on C_d, character orthogonality gives

\[
\alpha_d(\eta):=\frac1{|\mathcal C_d|}
 \sum_{a_0\in\mathcal C_d}\overline{\eta(a_0)}
 =\begin{cases}
 1,&\psi=1,\\
 -1,&\psi=\chi_d,\\
 0,&\psi\notin\{1,\chi_d\}.
 \end{cases}
\tag{25}
\]

The normalized coefficients in the full character expansion of P_d are therefore α_d(η)/3840. **The +1 case includes every character induced from any ξ modulo M, not only the principal character of q.** The −1 case includes every ξχ_d. This is the exact arithmetic reason the entire untwisted family remains common to the selected-prime problem.

Thorner–Zaman's Corollary 1.4 and Remark 1.5 give a prime-only progression formula for x≥q^{12}, with a possible real exceptional zero β₁ of one character η₁. Its secondary term in θ(x;q,a₀) is −η₁(a₀)x^{β₁}/(φ(q)β₁). Summing those terms over C_d with weight two yields

\[
P_d(x)=\frac{x}{3840}
 -\frac{\alpha_d(\eta_1)}{3840\beta_1}x^{\beta_1}
 +\mathcal E_d(x).
\tag{26}
\]

Here the possible-zero hypotheses and the published remainder are retained, and d,q are fixed. Since an exceptional character is real and d is prime, its d-component is either 1 or χ_d, so it has one of the two indicated signs. Source: [Thorner–Zaman, *Refinements to the prime number theorem for arithmetic progressions*, Corollary 1.4 and Remark 1.5](https://arxiv.org/pdf/2108.10878). The next deductions are applications of (25) and (26), not additional claims of that paper.

If η₁=ξχ_d, then α_d(η₁)=−1 and the secondary term is an **inert-prime surplus**. In the normalized error its isolated signed contribution is

\[
-\frac{x^{\beta_1-1}}{3840\beta_1(1-\beta_1)}.
\tag{27}
\]

The sign is helpful for positive-part energy. However, the same actual twist `entireL (quadTwist ξ d)` vanishes at the real point β₁. Because the required rectangle includes height zero, `TwistsAvoid d b T` with T≥0 **forbids β₁≥b, including equality**. A surviving helpful real twist zero would have to lie below b. As the request permits b arbitrarily close to 1/2, there is no construction here that finds such a zero in every shrinking interval (1/2,b), maintains the other avoidance conditions, and controls all remaining contributions. The cited theorems do not assert the existence of an exceptional zero to use.

If η₁ is instead induced from an untwisted ξ modulo M, then α_d(η₁)=+1. Its secondary contribution is a common prime deficit −x^{β₁}/(3840β₁), and its signed contribution to R_d is positive. More generally, an untwisted zero inside the avoided rectangle has the common residue (16), whether it is real or complex. The existing R2 theorem excludes Good κ whenever

\[
b<\Re\rho,\quad |\Im\rho|\le T,\quad
\kappa<3(\Re\rho-1/2).
\tag{28}
\]

These are the justified strict energy inequalities. No conclusion at equality in the last condition, or at Re ρ=b, is inferred here. A twist zero with real part below b does not cancel the retained untwisted residue at a different point. No sign-dominance claim is needed for this obstruction.

Finally, neither sign in (26) yields an eventual sign for the total discrepancy from the published remainder alone. For any fixed β<1 and c>0,

\[
\frac{x\exp\{-c(\log x)^{3/5}(\log\log x)^{-1/5}\}}{x^\beta}
 =\exp\{(1-\beta)\log x
 -c(\log x)^{3/5}(\log\log x)^{-1/5}\}\longrightarrow\infty.
\tag{29}
\]

Thus the available subpower error envelope eventually exceeds every such fixed secondary power. After integration, the corresponding normalized-error envelope still exceeds x^{β−1}. To turn a negative real residue into an eventual bound for the full R_d would require additional control of the remainder and of other poles; this has not been proved. A residue sign is exact information, but it does not by itself establish eventual asymptotic domination or produce cofinal good windows.

## 10. Actionable mathematical boundary

The useful reduction is now to one concrete nonsplit-prime count, with prime-power terms controlled by the special factor 1−χ_d. The next genuinely arithmetic advance would be a proof of (12), (15), or a comparably strong one-sided estimate for that count **for the same prime d chosen to avoid the requested rectangle**. The finite family method would instead require an actual complete positive second-moment estimate confronting (20)–(22). Neither an average of signed errors nor the existing finite-height theta mean supplies it. The exceptional-zero surplus attempt also supplies no such prime: a sufficiently rightward helpful twist zero is forbidden by the same avoidance requirement, while a lower one has neither a supplied existence theorem nor a proved dominance estimate.

No prime satisfying the full arbitrary-κ target has been constructed here. No claim has been made that all-height cancellation, a critical-line location bound, `SevenEighthsNonvanishing`, the hybrid fixed-prime upper, or an RH conclusion is available as an independent input. The open part is the new arithmetic inequality itself, not the quantifier manipulation after that inequality.

## 11. Source and web provenance

The companion `SELECTED_ARITHMETIC_SOURCES.json` records exact Git blobs and SHA-256 hashes for the local source files used in this note. Paths are relative to the source repository. Files absent from the sparse working tree were read from their explicitly recorded immutable object, not replaced by a synthetic definition.

Web retrieval references for the parent to open before citing in a user-facing answer:

- Initial background cross-check, superseded for the main centering citation by the primary paper below: Petrow notes, author-hosted PDF: `https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf`; tool refs `turn795656403view1`, `turn461366499view1` (Chapter 11, especially printed pp. 81–83). Used only for the classical fixed-conductor PNT input and its exceptional-zero qualification.
- Heath-Brown publisher record: `https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/72/3/108575/a-mean-value-estimate-for-real-character-sums`; refs `turn795656403view0`, `turn795656403search0`. The publisher download and the original PDF mirror were inaccessible on direct open; no unobserved PDF contents are claimed.
- Soundararajan–Young primary paper: `https://ems.press/content/serial-article-files/31734?nt=1`; ref `turn617140391view1`, Theorem 2.4 on printed p. 1101. Used for the precise quadratic large-sieve inequality with the squarefree support restrictions.

- Koukoulopoulos primary PNT paper: `https://dms.umontreal.ca/~koukoulo/documents/publications/pnt.pdf`; ref `turn821256043view0`, Theorem 1.1 on printed p. 2. Its fixed-modulus consequence is used only as the independent classical centering justification in §2.2.
- Thorner–Zaman primary paper: `https://arxiv.org/pdf/2108.10878`; ref `turn821256043view1`, Corollary 1.4 and Remark 1.5 on printed p. 3. Used to evaluate the actual exceptional-zero surplus attempt, with no inference of pointwise domination from its remainder.
