# R3-06 selected-prime follow-up — actual arithmetic estimate and remaining supplier

**10 December 2026 · HMarcusWH/zeta-23-lean · isolated research delivery**

## 1. Outcome and unchanged success criterion

**`I333.S1.SELECTED.TARGET` remains open.** This round does not construct an allowed prime satisfying the requested energy estimate for every positive tolerance. It does establish a new estimate for the actual arithmetic source: quadratic parity removes all unramified even prime powers, reducing the weighted higher-power count to cubic scale. The resulting correction has vanishing complete-window energy and a favorable sign. The remaining substantive input is a one-sided estimate for the weighted count of inert primes for the same prime that satisfies the requested twist avoidance.

No additional population predicate, CountRich equivalence, or conditional normalization wrapper was added. The new Lean source contains three elementary coefficient identities. The quantitative counting and analytic deductions below have complete paper proofs, but are not claimed as Lean-checked theorems. The three candidates have independent static review; their fresh elaboration is blocked before the actual import chain is available.

The original target is preserved literally in its governing source. For each κ>0, b>1/2 and T≥0 it asks for one prime d with

\[
d\equiv9239\pmod {18480},\qquad \operatorname{TwistsAvoid}(d,b,T),
\]

and one C>0 such that

\[
\forall B\in\mathbb R\ \exists Y\ge\max(B,2),\qquad E_d(Y)\le CY^\kappa.
\tag{1}
\]

Here `TwistsAvoid` includes every character modulo 18480 and the closed rectangle Re s≥b, |Im s|≤T. The order is κ,b,T → d,C → B → Y. The existing `exists_allowed_twistsAvoid` supplies the arithmetic congruence and finite-rectangle avoidance, but supplies no energy bound. This distinction is the exact starting point of the follow-up.

The fixed-cutoff null-sequence branch was examined only for usable arithmetic input. None of the authenticated inputs proves recurrence at fixed cutoffs for κᵢ=1/(i+1). Consequently this round does not extend the earlier recurrence equivalences or introduce a moving cutoff in their place.

## 2. The actual scalar error and prime count

Put M=18480 and μ=1/φ(M)=1/3840. For the actual quadratic character χ_d and actual von Mangoldt function, define

\[
\lambda_d(n)=\mathbf1_{n\equiv1\pmod M}\Lambda(n)(1-\chi_d(n)),\qquad
A_d(t)=\sum_{n\le t}\lambda_d(n).
\]

The retained definition of `primeError`, with its existing constant

\[
c_d=\Re\operatorname{logDerivMean}(d,M,1),
\]

gives the exact finite identity

\[
R_d(x)=\sum_{n\le x}\lambda_d(n)\left(\frac1n-\frac1x\right)
-\mu\log x-c_d
=\int_1^x\frac{A_d(t)-\mu t}{t^2}\,dt-c_d.
\tag{2}
\]

Because the actual `weightedRamp` is xR_d(x), cancellation of x² on a positive observation window gives

\[
E_d(Y)=\int_Y^{Y^{3/2}}(R_d(x)_+)^2\,dx \qquad(Y\ge2).
\tag{3}
\]

These are identities for the assigned source, including its centering, full window and positive part. They are not a model replacement or a signed-energy estimate.

Define the actual prime contribution

\[
\Theta_d(t)=2\sum_{\substack{p\le t\ \mathrm{prime}\\p\equiv1\pmod {18480}\\(p/d)=-1}}\log p,
\qquad H_d(t)=A_d(t)-\Theta_d(t).
\tag{4}
\]

The ramified prime p=d contributes nothing to Θ because d≡9239≠1 modulo M. At other primes the quadratic character is ±1, so precisely the inert primes in the required class contribute, with weight 2 log p.

## 3. New source-specific estimate: the higher powers are cubic

### 3.1 Exact arithmetic decomposition

For p≠d, multiplicativity gives χ_d(p^{2k})=1. Hence every unramified even power has zero actual source weight. For d itself the character is zero at all positive powers. Since 9239²≡1 modulo 18480 and 9239≠1, exactly its positive even powers survive the residue restriction. Thus

\[
H_d(t)=
2\sum_{\substack{p\ne d\ \mathrm{prime},\ k\ge3\ \mathrm{odd}\\
p^k\le t,\ p^k\equiv1\pmod M,\ (p/d)=-1}}\log p
+\left\lfloor\frac{\log t}{2\log d}\right\rfloor\log d.
\tag{5}
\]

There is no square-root contribution from unramified prime squares. An unramified prime appearing in (5) satisfies p≤t^{1/3}. For each such p, the number of admissible odd exponents is at most (log t)/(2 log p); its total weighted contribution is therefore at most log t. There are at most t^{1/3} possible primes. The ramified term is at most (log t)/2. This proves uniformly in every allowed d, without using a prime-counting theorem,

\[
\boxed{0\le H_d(t)\le t^{1/3}\log t+\tfrac12\log t\qquad(t\ge1).}
\tag{6}
\]

The coefficient one uses both quadratic parity and the restriction to odd exponents. Merely deleting squares while counting all remaining exponents would lose that factor. Odd powers cannot all be discarded: d=9239 and p=21121 give a surviving cube p³=9,422,007,154,561, with coefficient two before log p. This is a finite arithmetic check, not an energy or avoidance certificate.

### 3.2 Exact centering and sign of the correction

Set

\[
Q_d(x)=\int_x^\infty H_d(t)t^{-2}\,dt,\qquad
c_d^\theta=c_d-Q_d(1).
\]

The integral converges by (6). Direct integration gives

\[
0\le Q_d(x)\le
\frac32x^{-2/3}(\log x+\tfrac32)
+\frac12x^{-1}(\log x+1)
\le2x^{-2/3}(\log x+\tfrac32),\quad x\ge1.
\tag{7}
\]

In particular Q_d(1)≤11/4. The ramified portion is explicit. With m=⌊log x/(2 log d)⌋,

\[
Q_{d,\mathrm{ram}}(x)=\log d\left(\frac m x+\frac{d^{-2m}}{d^2-1}\right),
\qquad Q_{d,\mathrm{ram}}(1)=\frac{\log d}{d^2-1}.
\tag{8}
\]

Define the correctly centered prime-only error

\[
P_d(x)=2\sum_{\substack{p\le x\ \mathrm{prime}\\p\equiv1\pmod M,\ (p/d)=-1}}
\log p\left(\frac1p-\frac1x\right)-\mu\log x-c_d^\theta.
\tag{9}
\]

Subtracting the finite expressions in (2) and (9), and using Q_d(1)−Q_d(x)=∫₁ˣH_d(t)t⁻²dt, proves

\[
\boxed{R_d(x)=P_d(x)-Q_d(x)\le P_d(x).}
\tag{10}
\]

This identity is unconditional from the finite arithmetic source and summability of H. It does not need an assertion that the full error tends to zero, M51, APVK, or the missing small-tolerance estimate. The sign and fixed shift of c_d are essential. Removing higher powers while retaining the old centering would describe a different error.

### 3.3 Complete-window energy cost

Write L=log Y. Squaring the last bound in (7) and integrating over the larger interval [Y,∞) gives

\[
\int_Y^{Y^{3/2}}Q_d(x)^2\,dx
\le12Y^{-1/3}\left[(L+\tfrac32)^2+6(L+\tfrac32)+18\right]
\longrightarrow0.
\tag{11}
\]

The right side is a nonnegative tail integral, so its maximum for Y≥1 is its value at Y=1, namely 351. If J_d(Y)=∫ᵞʸ³ᐟ²(P_d(x)_+)²dx, then (10), (P_d)_+≤(R_d)_++Q_d, and (u+v)²≤2u²+2v² yield

\[
\boxed{E_d(Y)\le J_d(Y)\le2E_d(Y)+702.}
\tag{12}
\]

Thus a prime-only upper transfers to the original energy with no correction penalty. In the reverse direction, a fixed amplitude C at any positive κ transfers with amplitude 2C+702. Every statement uses the same fixed d and the entire original observation window. The higher powers are quantitatively harmless at all requested positive tolerances; the unresolved difficulty already occurs in Θ_d.

## 4. The narrow arithmetic estimate still missing

Fix κ,b,T in the original order, and choose 0<η<1/2 with 3η≤κ. For example η=min(κ/6,1/8) always works. On the specified null sequence one can take ηᵢ=1/[3(i+1)].

The most concrete weaker primitive estimate isolated by this investigation is the following **one-sided dyadic second moment of the unsmoothed inert-prime count**:

\[
\boxed{
\exists d\in\mathrm{Nat.Primes}\ \exists A>0\ \exists u_0\ge1:\quad
\operatorname{Allowed}(d),\quad\operatorname{TwistsAvoid}(d,b,T),\quad
\int_u^{2u}(\Theta_d(t)-t/3840)_-^2\,dt
\le A u^{2+2\eta}\quad(u\ge u_0).
}
\tag{13}
\]

Here A and u₀ are real constants. All choices, including d,A,u₀, precede the observation horizon. **Estimate (13) is not proved in this delivery.** It is a sufficient source-specific arithmetic assertion, not a necessary consequence or an equivalent restatement of Good. It controls the negative discrepancy of a concrete prime sum before the smoothing in the original error. No bound on its positive discrepancy is required.

### 4.1 The estimate supplies its own centering justification

It would be circular to assume a convenient infinite-tail expression without checking its constant. That assumption can be avoided here. Put Δ(t)=A_d(t)−μt. Since H≥0, Δ_-≤(Θ_d−μt)_-. Cauchy–Schwarz on [u,2u] gives from (13)

\[
\int_u^{2u}\Delta(t)_-t^{-2}\,dt
\le\sqrt{7A/24}\,u^{-1/2+\eta},
\tag{14}
\]

because ∫ᵤ²ᵘt⁻⁴dt=7/(24u³). Summing dyadically proves ∫₁∞Δ_-(t)t⁻²dt<∞; the finite initial interval causes no difficulty.

The exact retained Dirichlet-series normalization, for real s>1, is

\[
F_d(s):=\sum_{n\ge1}\lambda_d(n)n^{-s}
=\frac{\mu s}{s-1}+\operatorname{logDerivMean}(d,M,s).
\tag{15}
\]

The numerator s matters. It incorporates the regularized principal character and the −1 in the source definition. Since λ_d≥0, Tonelli and division by s give

\[
\frac{\Re\operatorname{logDerivMean}(d,M,s)}s
=\int_1^\infty\Delta(t)t^{-s-1}\,dt.
\tag{16}
\]

The actual nonvanishing at Re s=1 makes the left side continuous as s↓1, with limit c_d. For s_n=1+1/(n+1), the nonnegative kernels t^{-s_n-1} increase to t⁻² on t≥1. Monotone convergence and the finite negative-part integral give convergence of the negative-part transforms. Equation (16) then gives a finite limit for the increasing positive-part transforms. A second application of monotone convergence proves absolute integrability of Δ(t)t⁻² and

\[
c_d=\int_1^\infty\Delta(t)t^{-2}\,dt,
\qquad R_d(x)=-\int_x^\infty\Delta(t)t^{-2}\,dt.
\tag{17}
\]

This deduction uses the one-sided arithmetic input itself, the retained exact series identity, and nonvanishing at 1. It adds no AP-PNT, M51, all-height cancellation, or fixed-strip hypothesis. The proof is at paper level; no new formal export of it is asserted.

### 4.2 Explicit original energy amplitude

Summing (14) over [2ʲx,2ʲ⁺¹x] and using (17) gives

\[
(R_d(x))_+\le
\frac{\sqrt{7A/24}}{1-2^{\eta-1/2}}x^{-1/2+\eta}
\qquad(x\ge u_0).
\]

Therefore

\[
E_d(Y)\le
\frac{7A}{48\eta(1-2^{\eta-1/2})^2}
(Y^{3\eta}-Y^{2\eta})
\le C_{A,\eta}Y^\kappa,
\tag{18}
\]

where C_{A,η}=7A/[48η(1−2^{η−1/2})²]>0. For any requested B, choose Y≥max(B,2,u₀). This would give every sufficiently late window, which is stronger than cofinal Good, while respecting the original fixed-prime and fixed-amplitude order.

A simpler stronger input is the pointwise lower estimate Θ_d(t)≥t/3840−A t^{1/2+η}. It yields C=A²/[2η(1/2−η)²]. At η=0 its energy cost is 2A² log Y, which would supply every positive κ. Neither version is established for an avoiding prime here. The substantive missing work is the arithmetic estimate jointly with avoidance, not the integration or quantifier passage after it.

## 5. R3-05 grid transport: exact useful interface and unproved samples

The authenticated R3-05 source supplies a one-sided right-endpoint transport identity from the nonnegativity of the actual coefficients:

\[
R_d(x)\le R_d(z)+\frac{\log z-\log x}{3840}\quad(0<x\le z).
\tag{19}
\]

Only this direction is needed. No two-sided modulus of continuity, balanced equivalence or tail hypothesis is imported. The peer implementation remains a candidate; its authentication is not a transferred qualification receipt.

For a clipped right-endpoint partition Y=z₀<⋯<z_m=Y^{3/2}, with Δ_j=z_j−z_{j−1}≤h, combine (19), log(z_j/x)≤h/x and (10). Integration gives the paper deduction

\[
E_d(Y)\le
2\sum_{j=1}^m\Delta_j[P_d(z_j)]_+^2
+\frac{2h^2}{3840^2}(Y^{-1}-Y^{-3/2}).
\tag{20}
\]

Taking h=Y^{(1+κ)/2}, an actual cofinal sample estimate

\[
\sum_j\Delta_j[P_d(z_j)]_+^2\le C_dY^\kappa
\tag{21}
\]

for the same allowed avoiding d would supply the original bound with positive amplitude 2C_d+1/7,372,800. The constant c_d^θ in P_d is retained exactly. Equation (21) is a concrete finite-sample arithmetic gap, not an estimate supplied by the grid transport itself.

For κᵢ=1/(i+1), the equal-width clipped grid has exactly

\[
m_i(Y)=\left\lceil Y^{(2i+1)/(2i+2)}-Y^{i/(2i+2)}\right\rceil
<Y^{(2i+1)/(2i+2)}\quad(Y\ge2).
\tag{22}
\]

The horizon-dependent spatial grid is an explicitly controlled quadrature of one fixed source. It is not a substitute for the fixed prime cutoff required by the retained-mass recurrence route. Neither the sampled estimate (21) nor a fixed-cutoff recurrence estimate is established by R3-05.

## 6. Why the actual analytic routes do not supply small κ

### 6.1 Fixed-modulus progression bounds

For one fixed d, the relevant progression modulus for this error is q=18480d. Its reduced classes a≡1 modulo 18480 with χ_d(a)=−1 number (d−1)/2. The published Koukoulopoulos Theorem 1.1 applies eventually to each fixed q and gives a Vinogradov–Korobov error for the von Mangoldt progression count. Thorner–Zaman Corollary 1.4 gives a prime-only formula for x≥q¹², retaining any exceptional-character term. These are published analytic results; no proof of the project's `FixedModulusAPVK` predicate was supplied by this lane or the authenticated R3-08 artifacts.

Sources: [Koukoulopoulos, Theorem 1.1](https://dms.umontreal.ca/~koukoulo/documents/publications/pnt.pdf); [Thorner–Zaman, Corollary 1.4 and Remark 1.5](https://arxiv.org/pdf/2108.10878).

Granting the exact fixed-modulus input with constants C_q,c_q, summing the reduced classes with weight two gives a fixed-d error constant (d−1)C_q. The ramified correction is at most (log x)/2. If the prime-only route is used, (6) supplies the remaining higher powers. They can be absorbed into one VK copy once

\[
\log x\ge\max\{27,(3c_q)^{5/2}\}.
\]

No d or amplitude is varied with x in this conversion. The second modulus used elsewhere in the GWIN two-function construction is not an extra premise needed for this single scalar error.

With correct centering, the retained weakening of the VK bound gives, after a fixed-d threshold,

\[
|R_d(x)|\le F(x):=\frac{e^{-(\log x)^{11/20}}}{\log x}.
\tag{23}
\]

A published fixed-d PNT also independently justifies the centering and R_d→0, hence gives the broad paper-level range κ≥3/2 for any fixed allowed avoiding prime. It does not supply arbitrarily small κ. The centering argument for (13) in §4 is independent of this published PNT route.

### 6.2 Explicit quantitative failure of the available envelope

The issue is more precise than an inefficient estimate of the length of the window. Let I(Y)=∫ᵞʸ³ᐟ²F(x)²dx. F is positive and decreasing. For Y≥4, the upper half of the integration interval gives

\[
I(Y)\ge\frac29\,
\frac{Y^{3/2}\exp[-2(3\log Y/2)^{11/20}]}{(\log Y)^2}.
\tag{24}
\]

If L=logY≥1024, then 2(3L/2)^{11/20}≤L/8 and 2logL≤L/8. The first inequality at 1024 is equivalent to 3¹¹≤2²¹, and its ratio improves afterwards. Consequently

\[
\boxed{\frac{I(Y)}{Y^\kappa}\ge\frac29Y^{1/4}
\quad(0<\kappa\le1,\ \log Y\ge1024).}
\tag{25}
\]

Thus even exact integration of the available absolute envelope cannot certify a fixed-amplitude upper at cofinally many horizons for any κᵢ. For any proposed positive amplitude C, this envelope exceeds CY^κ once Y>(9C/2)⁴ and the stated thresholds hold. **This is a lower bound on the integrated majorant, not on actual E_d.** It establishes the failure of this certificate, not the failure of Good or of a new arithmetic cancellation method.

### 6.3 Conditional contour endpoints stay above the null sequence

The authenticated Family003 routes retain `SevenEighthsNonvanishing` and their other explicit contour/residue hypotheses. Their exact energy consequences are:

| Conditional actual bound | Original complete-window bound | κ certified |
|---|---|---|
| $\lvert R_d(x)\rvert\le K_d x^{-5/48}$ | $(24/19)K_d^2(Y^{19/16}-Y^{19/24})$ | κ≥19/16 |
| $\lvert R_d(x)\rvert\le K_d x^{-1/8}$ | $(4/3)K_d^2(Y^{9/8}-Y^{3/4})$ | κ≥9/8 |

The endpoint constants belong in the fixed amplitude; they cannot be silently replaced by one. Both thresholds exceed κ₀=1. Neither a published VK bound nor the conditional contour results bridge the gap to κᵢ↓0.

## 7. Attempts to choose a favorable fixed prime

### 7.1 Finite-family averages retain the common untwisted obstruction

For a fixed finite family of avoiding primes, a genuine cofinal upper on the positive average of their actual energies would allow one fixed member to recur. But a small signed average of errors does not imply this upper: convexity gives the opposite inequality,

\[
\left(\sum_jw_jR_{d_j}\right)_+^2\le\sum_jw_j(R_{d_j})_+^2.
\]

The source-specific problem is visible in the actual residue. At an untwisted zero ρ in the avoided rectangle, every avoiding prime has

\[
r_d(\rho)=\frac{N_U(\rho)}{3840\rho(1-\rho)},\qquad
|r_d(\rho)|\ge\frac1{3840(1+T^2)}
\quad(0<\Re\rho<1),
\tag{26}
\]

where N_U is the positive total untwisted multiplicity. Every family average whose weights sum to one retains this exact common residue. Weights summing to zero remove the common component but do not upper-bound an individual positive energy. Under the existing R2 obstruction, if κ<h<3(Reρ−1/2) and b<Reρ, every member's energy eventually exceeds Yʰ. Finiteness lets one take a common threshold. Hence averaging cannot cancel this obstruction on a fixed family. This is conditional on such a zero and does not assert that the zero exists.

The standard quadratic large sieve likewise does not supply the needed fixed-family scale. Its bound is of the form (DN)^ε(D+N)Σ|a_n|² over odd squarefree conductors and squarefree inputs; the exact version is recorded in Theorem 2.4 of [Soundararajan–Young](https://ems.press/content/serial-article-files/31734?nt=1), attributed there to Heath-Brown. With a_p=logp/p on N<p≤2N, elementary counting gives Σ|a_p|²≤(log(2N))²/N. Dividing by a fixed family size r leaves scale

\[
\frac{(DN)^\epsilon(D+N)}{rN}(\log(2N))^2.
\tag{27}
\]

For fixed D,r and N→∞ this has no N⁻¹ decay; the N term remains. A square-root-scale squared tail would instead be about N⁻¹⁺²η. Growing D with N changes the prime family and needs a new persistence argument. This bound also does not control the common untwisted component or exact centering constants. The failure is of the attempted application, not a theorem forbidding special estimates for these arithmetic coefficients.

### 7.2 A helpful exceptional zero conflicts with the required avoidance

A real zero of a quadratic twist can contribute an inert-prime surplus, so it is natural to ask whether it supplies the needed favorable sign. The CRT computation is exact. Write a character modulo q=Md as ξψ with ξ modulo M and ψ modulo d. Averaging over the classes a≡1(M), χ_d(a)=−1 gives coefficient +1 when ψ=1, −1 when ψ=χ_d and zero otherwise. The +1 case includes every untwisted ξ, not just the principal character.

If an exceptional real zero β belongs to a twisted ξχ_d, its isolated contribution to Θ_d is +x^β/(3840β), and to the centered error it is

\[
-\frac{x^{\beta-1}}{3840\beta(1-\beta)}.
\]

This sign helps. But `TwistsAvoid d b T` with T≥0 forbids that very zero whenever β≥b, including equality. A surviving helpful zero would have to be below b. The published theorems do not assert its existence there for each requested b, and no dominance over the other contributions has been established. An untwisted exceptional zero instead contributes a common deficit.

Moreover, for every fixed β<1, the VK error envelope divided by x^β tends to infinity:

\[
\exp\{(1-\beta)\log x-c(\log x)^{3/5}(\log\log x)^{-1/5}\}\to\infty.
\]

Thus the published error bound alone cannot turn the favorable secondary sign into an eventual sign of the full discrepancy. The construction attempt fails both at the selection requirement and at the quantitative remainder estimate.

## 8. Formal artifacts, finite controls, and independent qualification

The new candidate module is `Zeta23.Step4Compression.Weighted.S1.SelectedPrimePowerArithmetic`, importing only the actual `Zeta23Arithmetic.New.Endgame.PrimeError`. Its three public propositions are:

| Root | Literal content | Status |
|---|---|---|
| R3-06.SELECTED.01 | Every unramified even prime power has zero actual λ weight, including exponent zero | Candidate; static review only |
| R3-06.SELECTED.02 | At an allowed auxiliary prime, positive even ramified powers have weight log d and positive odd powers have weight zero | Candidate; static review only |
| R3-06.SELECTED.03 | The actual prime weight equals 2 log p precisely in class one with Legendre symbol −1 | Candidate; static review only |

The independent literal fixture was committed before candidate implementation. Its local freeze is `61f70a556ee3117abb901f43ffe89a22eb7d71a7`; the published tree-identical mirror is `34dcbe4c78f44c97eb3a7c867b7c2fc76094a761`. The local candidate commit is `494f0ff5f31d2a2fc7041dc9ce25a96e70c28b94`; the published tree-identical mirror is `f5f935b4bb8f775dab15148e1909fd39af22128d`. Candidate and fixture hashes are bound in the manifest and static review receipts.

The literal propositions were written during this follow-up and frozen before implementation. They are not represented as historical pre-investigation fixtures. The existing 186 original contracts, 15 owned units, 136 expected files, five registries and previous supplemental proposal remain unchanged. The new proposal is separate and does not bypass the central registration gate.

A fresh read-only prerequisite check found no `PrimeError.olean`, `PolarLandau.olean` or `QuadFieldSplitting.olean` in the workspace caches. The isolated compact verification profile uses Lean 4.35.0 and Mathlib `56a00585…`; that executable's version probe succeeded and compatible Mathlib metadata was present. The root project's Lean 4.33.0-rc2 and Mathlib `51e6992e…` pins remain unchanged. Neither runtime observation constitutes a theorem compile. Fixture elaboration, candidate elaboration, exact-type comparison, negative qualification channels, axiom/dependency closure, repeat and alternate checks are **NOT RUN**. The earlier 180-second generic fixture profile was not repeated, and no broad cache build was started.

The finite arithmetic controls ran under both ordinary Python and `python -O`. Each mode passed **408,229 explicit checks**. They use exact integer Legendre coefficients and rational coefficient vectors over formal log primes, and retain negative controls for wrong centering, omitted H/x, wrong kernel sign and wrongly retained split powers. Test primes include 9239, 46199, 64679; boundaries include d²±1 and the surviving cube of 21121. The largest sieve has 64,680 bytes. The large-cube audit enumerates the parity-reduced carrier, not every integer up to its square root.

These finite checks validate concrete identities and implementation seams. They are not a proof of infinite counting, `TwistsAvoid`, Good, recurrence, or Lean elaboration. The paper decomposition, cubic counting, tail estimates, centering implication, grid integration and envelope failure are separately labeled in the evidence.

## 9. Cross-worker provenance and delivery preservation

R3-05 was read at source `a000f1c1bb401191f9cbc6fa5ba663da17d321f8`, with the exact `ActualClippedGrid.lean` object authenticated. Only the stated one-sided transport premises were used.

The canonical proposed R3-08 source was independently authenticated at `95054745f3f510d528bde777fab0f15ddb7103bc`, module `ResidueClassPrimePower`. Its retained publication receipt reports an automatic-review rejection, so its exact local source authentication is not a publication claim. This lane did not retry that rejected action. The published alternative at `bd979d45d5fa19747ee43ecaf3194d845619a4f5`, module `PrimePowerProgressions`, is separately recorded. The library manifest obtained for R3-08 describes that alternative. No qualification receipt was transferred between the two implementations. Neither supplies a formal proof of `FixedModulusAPVK` in the authenticated artifacts.

This follow-up is based on the previous delivered S1–N2 source `5adaf8ab001e84cfbb58b57dc46fcbcdbf47bb04`, retaining the original assigned base `9f62bf89b4e86adcdfea155c2322859bed000bdd`. Compact foundation files are bound to their actual retained materialization `699ae49d3838f555eeb4f687d1e083fa3cd5208c` where applicable. These source origins are not conflated with a new compile.

The final isolated source is **`fb92174b858fa32216e0f3f15fe68a4f34a0066a`**, tree **`1d9e4d2ad04185f9674d5b6bd223c1b5d8f4f849`**, on `research/step4-r3-s1-n2-selected-20261210`. The full tree comparison preserves **8,417** pre-existing leaves and adds **6** files. No pre-existing path is modified or deleted. The patch is against the follow-up base 5adaf8ab and replays to the exact final tree in a clean index. `git write-tree --missing-ok` avoids fetching unrelated absent promisor blobs; every added file's bytes and Git blob are independently checked.

PR 333 remained open, draft and unmerged at final readback, head **`3dc7023b9ba36c191204914470ff7b6e2a8484ba`**. Main was **`f6471f0e2027e2aaaca1315e0768826ee01e5840`**. This lane did not change PR 333/main or dispatch workflows. Live workflow observations are included as observations, not proof receipts.

The packet contains the handback, source patch, manifest, and ZIP with source, frozen fixture, proposed roots, reproduction instructions, exact finite controls and raw logs, source-authentication records, all four analysis notes, imported original inventory and preservation records. The ZIP has a member SHA-256 index and a checked CRC; archive hashes and verified delivery metadata are in the separate receipt to avoid circular self-hashing.

## 10. Decision for central

Retain `I333.S1.SELECTED.TARGET`, the independent Step4 supplier, C1 and RH as **OPEN**. No original supplier is discharged and no proof admission is requested on the strength of static review or finite computation.

The new mathematical result is the actual cubic higher-power estimate and its exact, negligible energy correction. The useful next arithmetic obligation is (13), or a weaker source-specific inequality that still bounds the same fixed prime's positive energy. It must be proved jointly with the original finite-rectangle avoidance. The available grid transport, fixed-modulus VK results, conditional contour endpoints, standard family averages and exceptional-zero sign do not currently prove it. This delivery identifies that gap with explicit constants while preserving the original quantifier order.
