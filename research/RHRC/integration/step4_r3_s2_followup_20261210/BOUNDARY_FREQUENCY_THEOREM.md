# R3-07 follow-up: actual boundary-frequency theorem

Status: complete mathematical derivation below. The canonical `BoundaryCesaro.lean` module passed fresh Lean 4.35.0 elaboration. The canonical generic PSD module contains complete source, but its final two local repairs remain unconfirmed because the last run timed out under measured paging pressure. The actual normalized-prime-error and actual PSD roots have complete proposed source bodies and remain UNCOMPILED. Neither actual root is admitted or independently qualified. Literal coefficient limits have not been added as hypotheses to either actual expected theorem.

## Theorem A — actual signed Cesàro extraction

Fix an allowed prime d. Assume `SevenEighthsNonvanishing`, with exactly its existing all-moduli, strict-real-part definition. Put θ=7/8 and M=18480. For each actual occurrence j in `PrimeErrorZeroOccurrence d`, let

\[
\rho_j=\operatorname{primeErrorZero}(d,j),\qquad
a_j=\frac{\operatorname{primeErrorZeroWeight}(d,j)}{\rho_j(\rho_j-1)}.
\]

An untwisted occurrence has weight −1/3840 and a twisted occurrence has weight +1/3840. No absolute value is taken before grouping occurrences at the same complex point. Define

\[
F_d(t)=e^{t/8}\operatorname{primeError}(d,18480,e^t).
\]

Then, for every real τ,

\[
\lim_{L\to\infty}\frac1L\int_0^L F_d(t)e^{-i\tau t}\,dt
=r_d(\theta+i\tau),
\]

where the actual residue, including common zeros and multiplicity, is

\[
r_d(\rho)=\frac{U(\rho)-V_d(\rho)}{3840\rho(1-\rho)}.
\]

Here U and V are the total natural analytic orders of the untwisted and quadratically twisted entire L-functions respectively, summed over all 3840 characters. The subtraction is in the complex numbers after casting, not truncated natural subtraction. At ρ=θ+iτ neither ρ=0 nor ρ=1 occurs.

### Proof

The existing actual band-finiteness theorem gives a countable occurrence type: send j to `(floor |Im ρ_j|, j)` in the countable disjoint union of its finite bands. This avoids introducing a countability assumption on an arbitrary function on the real axis. The actual absolute-convergence theorem supplies

\[
\sum_j |a_j|<\infty.
\]

Let J₌ be the subtype of occurrences with Re ρ_j=θ and J₍ the subtype with Re ρ_j<θ. The retained nonvanishing premise excludes every actual occurrence with Re ρ_j>θ. Therefore the exact centered formula splits into those two subtypes and the original lower contour. For t≥0 it gives

\[
F_d(t)=\sum_{j\in J_=}a_j e^{i\operatorname{Im}(\rho_j)t}+E_d(t).
\]

The boundary equality follows by writing the positive-real-base complex power as

\[
e^{t/8}(e^t)^{\rho_j-1}=e^{(\rho_j-7/8)t}
=e^{i\operatorname{Im}(\rho_j)t}
\]

when Re ρ_j=7/8. The original contour estimate has exponent 1/16−1; its normalized exponent is 1/16−7/8=−13/16. The strict-left residue estimate gives E_d(t)→0 with no uniform gap between Re ρ_j and θ. This step uses the existing summable strict-location argument; it does not replace it by an eighth-power tail or assume a common exponent gap.

The boundary series is uniformly absolutely convergent on all real t because |e^{iωt}|=1 and the actual coefficients are ℓ¹. It is consequently continuous and bounded, and its interval integrals can be exchanged with the countable sum. Exact integration gives, for ω≠0 and L>0,

\[
\frac1L\int_0^Le^{i\omega t}\,dt
=\frac{e^{i\omega L}-1}{i\omega L},\qquad
\left|\frac1L\int_0^Le^{i\omega t}\,dt\right|
\le\frac{2}{|\omega|L}.
\]

For ω=0 the average equals one. Every such average also has norm at most one. Dominated convergence for the ℓ¹ family therefore yields the sum of exactly the coefficients whose imaginary coordinate equals τ. Because their real coordinate is already θ, this is precisely the complete same-site occurrence sum at θ+iτ. The source theorem `primeError_occurrences_at` identifies that finite character/multiplicity sum with `weightedResidue d (θ+iτ)`. No termwise matching of zeros between different characters is used.

The actual F_d is locally integrable on [0,∞): the source `weightedRamp_continuousOn` gives continuity on every compact positive x-interval, dividing by x recovers primeError there, and composition with exp and multiplication by exp(t/8) preserve compact continuity. Thus E_d is locally integrable too. A locally integrable error tending to zero has vanishing modulated Cesàro average: split [0,L] at one fixed A after which |E_d|≤ε, bound the compact initial integral divided by L, and let L→∞ followed by ε→0. This proves the claimed actual extraction.

## Theorem B — conjugate symmetry and the finite signed PSD restriction

Retain the hypotheses of Theorem A, and suppose that for this same d

\[
\operatorname{primeError}(d,18480,x)\le x^{-1/8}
\quad\text{for all sufficiently large }x.
\]

Then for every τ,

\[
r_d(\theta-i\tau)=\overline{r_d(\theta+i\tau)}.
\]

For any n≥0 and any distinct real frequencies λ₁,…,λₙ, the matrix

\[
H^d_{ij}=\delta_{ij}-r_d\bigl(\theta+i(\lambda_i-\lambda_j)\bigr)
\]

is Hermitian positive semidefinite.

### Proof

F_d is real-valued. Conjugating its literal Cesàro average at τ gives its average at −τ. Applying Theorem A and uniqueness of limits gives conjugate symmetry, including reality at τ=0. This proves the symmetry from the actual real source without inserting an independent character-conjugation or zero-pairing axiom.

For arbitrary complex z₁,…,zₙ set P(t)=Σⱼzⱼe^{iλⱼt}. The given one-sided upper gives F_d(t)≤1 eventually. The function

\[
(1-F_d(t))|P(t)|^2
\]

is locally integrable and eventually nonnegative. Its initial compact integral divided by L tends to zero, so any limit of its Cesàro averages is nonnegative. Finite expansion of P, Theorem A, and the zero-frequency case of the exponential average give that limit as

\[
\sum_{i,j}\overline{z_i}z_j\left[\delta_{ij}
-r_d\bigl(\theta+i(\lambda_i-\lambda_j)\bigr)\right].
\]

Distinctness is used exactly to turn the constant-function average at λ_i−λ_j into δ_ij. The sign of the difference follows from
\(\overline{e^{i\lambda_i t}}e^{i\lambda_jt}=e^{-i(\lambda_i-\lambda_j)t}\).
Hence z*Hᵈz≥0 for every z, with the already proved Hermitian symmetry.

This argument only uses an eventual **upper**. It does not silently replace it by an absolute estimate. No endpoint supplier, allowed-prime choice, or boundary cancellation is obtained from PSD.

## Theorem C — exact finite-height transport to the untwisted matrix

Suppose in addition that d satisfies `TwistsAvoid d (7/8) T`, where T≥maxᵢⱼ|λ_i−λ_j|. The definition of this original predicate has the non-strict real threshold 7/8≤Re s. Every twisted order at each matrix-entry point is therefore zero. Thus Theorem B becomes

\[
\left(\delta_{ij}-
\frac{U(\theta+i(\lambda_i-\lambda_j))}
{3840\,[\theta+i(\lambda_i-\lambda_j)]
[1-\theta-i(\lambda_i-\lambda_j)]}\right)_{ij}\succeq0.
\]

If the original selected endpoint exists separately for every finite T, fix the finite matrix first, then its maximum height, then select d. The same d governs the entire matrix. It disappears only after the actual avoidance identity is applied to every matrix entry. Different matrices may invoke different primes; this is not a fixed-prime all-height avoidance proof.

The principal character remains included in U. The actual primitive-character transfer applies in the open right half-plane away from 1, so deleting imprimitive Euler factors introduces no additional zero at these boundary points. No principal-character exception is removed from `SevenEighthsNonvanishing`.

## Exact formalization boundary

`BoundaryCesaro.lean` freshly compiles the elementary exponential mean, interval-integral/sum exchange, ℓ¹ coefficient extraction, and vanishing-error Cesàro limit (canonical source SHA-256 `5734102159db246cf0a858f06ace985e6e35f760898d19a1c1222430bd50bd55`). `BoundaryFrequencyPSD.lean` supplies the draft finite Gram positivity and conjugate symmetry **from literal extracted means**. These generic roots do not by themselves establish the actual expected declarations. `ActualBoundaryFrequency.lean` now contains the complete proposed bridge: actual occurrence countability, exact coefficient-fibre identity, normalized centered formula minus boundary series tending to zero, local integrability from `weightedRamp`, and the two literal actual roots. The actual roots add neither a mean nor a PSD hypothesis. The mathematical connection is proved explicitly above. `ExpectedBoundaryFrequency.lean` freezes those full actual targets. They remain unqualified until the proposed connection and complete dependency cone are elaborated; the existence of complete source bodies is not compiler evidence.

No assertion here closes S2.04. The parameter is θ=7/8 throughout; exponents approaching 1/2 require a separate arithmetic mechanism.

## Consequence of the new actual signed-mass estimate

Suppose the follow-up arithmetic argument supplies one fixed allowed d with

\[
A_d=\sum_{\tau\in\mathbb R}|r_d(\theta+i\tau)|<1/20.
\]

Retain `SevenEighthsNonvanishing` when obtaining conjugate symmetry from Theorem A. For any finite distinct frequencies, put R_ij=r_d(θ+i(λ_i−λ_j)). The map j↦λ_i−λ_j is injective for each fixed i, so every absolute row sum is at most A_d. Conjugate symmetry gives the same column bound. For every vector z,

\[
\begin{aligned}
z^*Rz
&\le\sum_{i,j}|R_{ij}|\,|z_i|\,|z_j|\\
&\le\frac12\sum_{i,j}|R_{ij}|(|z_i|^2+|z_j|^2)\\
&\le A_d\sum_i|z_i|^2.
\end{aligned}
\]

Consequently H=I−R≥(1−A_d)I≥(19/20)I in every finite dimension. This is a dimension-independent positive margin supplied by the actual mass estimate. It is stronger than merely extracting necessary PSD from an eventual upper, and uses the same fixed d. It is a mathematical consequence of that separately stated arithmetic estimate, not an additional checked Lean root in this delivery.
