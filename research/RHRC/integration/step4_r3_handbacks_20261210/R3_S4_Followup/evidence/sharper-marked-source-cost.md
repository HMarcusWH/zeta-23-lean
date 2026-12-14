# Sharper actual marked-source cost for the same S4 family

## Disposition

**DERIVED MATHEMATICS / UNCOMPILED PROPOSED STATEMENTS.** The argument below proves a smaller numerical cap for the actual product of marked operators at `jetCeil p`, using the individual retained B051/B052 type input and elementary scale bounds. It does not assume the desired index cap, use a selected-family affordability hypothesis, reselect the rows, rescale the common rational normalization, or invoke the old final `hasType_prod_markOperator_pow` / `exists_indexDvd_Bmu_divisible` results.

There is no compiler, exact-type, axiom, closure, fresh-repeat, independent-dependency, or alternate-checker result. The two literal proposition definitions supplied alongside this note are proposals for review, not frozen or admitted roots. The original source files and other workspaces were read only. All RH / C1 / Step 4 independent-supplier claims remain OPEN. The retained individual marked-operator theorem and the physical/level transfer still carry their own provenance and qualification obligations.

The main new cap is

\[
\boxed{\quad C_p=(128\ell+1)\frac{fA}{p}\,c,\qquad
\ell=D.\mathrm{logB},\quad A=D.a,\quad c=\dim_{\mathbb C}D.\mathrm{Column}.\quad}
\]

The cap is independent of the p-adic place, chosen marked set, multifold twist, translate set, and caller family. On a served prime, the old displayed cap is `3 loss(p) c = 3 f A ell^2 c / p`. Thus the new multiplier relative to that cap is

\[
\alpha_\ell=\frac{128}{3\ell}+\frac{1}{3\ell^2}<1.
\]

This is a numerical improvement of an actual source `IndexDvd` certificate, not an assertion about the optimum index of the physical quotient.

## 1. Immutable inputs and source interfaces

The reviewed S4 source is `/workspace/scratch/f681b5158220/repo` at `9f3451e5a729c85b3550183ef269ab6a4d1befab`. The source definitions used in the proof are retained from the assigned base. The exact identities used for this follow-up are recorded in `sharper-marked-source-identities.json`.

The R3-03 handback and its two actual candidate files were read at `fd74c56f6ba3dc0b8279d1cf2ad1465ebcf3015a` in the other lane's immutable history, with bytes checked against its delivery manifest. That lane already supplies the generic weighted selection argument and source-only tested-row interfaces. This note does not duplicate that selection. The R3-02 marked-intermediate and joint-quotient files were read at `44964256cab43caaa705f900a0ddccfbbb4cb162`, again checked against the manifest. Its actual intermediate determinant formula at the final cutoff is the starting source expression below.

Relevant retained interfaces are:

- `New/Columns/MarkedPrimeType.lean`: `Data.IsMarked.hasType_markOperator`, at every cutoff, with the explicit coefficient `128 A_l ell/(m p) + cutoff/x^14 + x^40`.
- `New/Core/ModuleIndex.lean`: `HasType.prod` adds those actual exponents under products; `IndexDvd.comap`, `.map`, and `.sup` transport the source certificate to a finite physical family.
- `New/Data/Magnitudes.lean`: the actual upper/lower exponential bounds on `m`, `f`, `a`, and the scale separation.
- `New/Exchange/CrudeModularData.lean`: `markExponent l = A * #{tau in tops : inducedPlace tau = l}`.
- `New/Columns/JetExponentBound.lean`: `IsMarked.card_le`, the marked-set predicates, and actual induced-place covariance.
- `Continuation/M48PhysicalIndexTransfer.lean`: the actual marked integral transfer with the same rational scale and all permitted twists.
- `New/Seesaw/IndexTypes.lean`: `log_N_mem_Icc`, including `log N <= 30 m ell`.
- `Continuation/M49FixedCompletionData.lean` and `S4/CompletionReceipt.lean`: the same family pays `2 delta`; the full-Gram price stays `K=b^3/4`, `J=0`.

## 2. Numerical tail estimate from the actual admissible scales

Use real-valued notation

\[
X=D.\mathrm{logX},\quad Y=D.\mathrm{logX}_1,\quad
\ell=D.\mathrm{logB},\quad \tau=\log\ell,\quad
x=e^X,\quad x_1=e^Y,\quad b=e^\ell,
\]

and write `M=(D.m:Real)`, `F=(D.f:Real)`, `A=(D.a:Real)`, and `c_P=P.c`.

The actual scale conditions and `c_ge` give

\[
c_P\ge64,\quad 10^{12}c_P\le\tau,\quad
100\tau\le X,\quad 10^6X\le Y,\quad 10^6Y\le\ell.
\]

In particular `tau >= 1`, `X >= 100`, `Y >= 10^8`, and all the scales used below are positive. Positivity of `ell` follows from this chain; no identity involving `log ell` is applied to an unproved positive argument.

The magnitude instances give the genuine numerical inequalities

\[
M\le e^{X/2+2},\qquad
F\le e^{11X+\tau/5+c_P},\qquad
A\ge e^{X+\ell}=xb.
\]

The original `m_mem` also gives the sharper `M <= 2 sqrt(x)`, used only for the level estimate later.

### 2.1. A useful small monomial

Since `c_P <= tau`, `tau >= 1`, and `X >= 100 tau`,

\[
4+\tau/5+c_P\le (26/5)\tau\le X.
\]

Consequently

\[
M^2F\le e^{12X+4+\tau/5+c_P}\le e^{13X}=x^{13}.
\]

Also `X/2+2 <= X`, so `M <= x`. Finally `x=e^X >= 1+X >= 101`, hence in particular `x >= 8` and

\[
\frac{2M^2F}{x^{14}}\le\frac2x\le\frac14.
\]

These are direct consequences of the recorded exponent bounds. No attempted Lean tactic invocation is being counted as verification.

### 2.2. The two rounding/error terms

For a marked prime, `p < x_1`. Using `M <= x` and `A >= xb`,

\[
\frac{Mp x^{40}}A\le\frac{x_1x^{40}}b
=e^{Y+40X-\ell}.
\]

The scale separation gives `40X <= Y`, `4 <= Y`, and `3Y <= ell`. Therefore `Y+40X+4 <= ell`, and

\[
\frac{Mp x^{40}}A\le e^{-4}\le\frac15\le\frac14.
\]

Here `e^4 >= 1+4 = 5` is enough; no floating-point comparison is used. Because `x >= 1`, the same bound applies to

\[
\frac{Mp}{A x^{14}}\le\frac{Mp x^{40}}A\le\frac14.
\]

### 2.3. Apply the actual `jetCeil`

By definition,

\[
j=D.\mathrm{jetCeil}(p)=\left\lceil\frac{2MFA}p\right\rceil_{\mathbb N}
\le\frac{2MFA}p+1.
\]

Its argument is nonnegative, so this is the usual natural ceiling bound, with no truncation issue. Expanding rather than suppressing the rounding term gives

\[
\begin{aligned}
MF\left(\frac{j}{x^{14}}+x^{40}\right)
&\le\frac{FA}p
\left(\frac{2M^2F}{x^{14}}+
      \frac{Mp}{Ax^{14}}+\frac{Mp x^{40}}A\right)\\
&\le\frac34\frac{FA}p
\le\frac{FA}p.
\end{aligned}
\]

**This is the tail estimate needed by the proposed cap.** It is uniform in the place and marked set. It uses no source/physical quotient rank assumption.

## 3. Raw marked product cost

Fix a prime `p`, a p-adic place, and `hLambda : D.IsMarked Lambda`. Let

\[
a_\lambda=D.\mathrm{markExponent}(\lambda)
=A\,\#\{\tau\in D.\mathrm{tops}:D.\mathrm{inducedPlace}(\tau)=\lambda\}.
\]

The fibers for distinct marked primes are disjoint. Thus

\[
\sum_{\lambda\in\Lambda}a_\lambda
=A\,\#\{\tau\in D.\mathrm{tops}:
D.\mathrm{inducedPlace}(\tau)\in\Lambda\}
\le AF.
\]

The existing marked-set cardinal bound also gives `#Lambda <= F`. Both are actual finite-place statements about the data, not assumed constraints on synthetic fibers.

Let `C_raw` be the literal sum in the R3-02 intermediate theorem at cutoff `j`. It is the sum over `m` copies of `Lambda.attach.toList` of

\[
\left(128a_\lambda\frac\ell{Mp}+\frac{j}{x^{14}}+x^{40}\right)c.
\]

Since `M>0`, finite-sum algebra gives

\[
\begin{aligned}
C_{\rm raw}
&=c\left(\frac{128\ell}{p}\sum_{\lambda\in\Lambda}a_\lambda
  +M\#\Lambda\left(\frac{j}{x^{14}}+x^{40}\right)\right)\\
&\le c\left(\frac{128\ell AF}{p}
  +MF\left(\frac{j}{x^{14}}+x^{40}\right)\right)\\
&\le(128\ell+1)\frac{FA}{p}\,c=C_p.
\end{aligned}
\]

The multiplicative column factor is nonnegative even if it is zero, so this proof adds no positive-dimension premise. The empty marked set is also covered. The larger literal replication count is not mistaken for a rank and is not discarded: its `m` is explicitly canceled only in the leading term and explicitly bounded in the tail.

## 4. Actual `HasType` consequence

Apply the retained per-operator theorem `hLambda.hasType_markOperator j` to every element of the replicated list. `HasType.prod` yields

\[
\mathrm{HasType}\bigl(p,A_\iota,j,
  (\prod_{\lambda\in\Lambda}T_\lambda)^m,C_{\rm raw}\bigr).
\]

The product identity is exactly the list identity already used in R3-02. Preserve its first component, namely that the product maps the integral source module to itself. For the second component, retain the same natural exponent `r` and the same `IndexDvd` proof, and compose `r <= C_raw` with Section 3. This gives

\[
\boxed{\mathrm{HasType}\bigl(p,A_\iota,j,
  (\prod_{\lambda\in\Lambda}T_\lambda)^m,C_p\bigr).}
\]

This is not obtained by strengthening an existing `HasType` estimate without proof. It starts with the literal smaller raw sum, proves its bound, and preserves the actual source certificate. No call to `Data.IsMarked.hasType_prod_markOperator_pow` or `Data.exists_indexDvd_Bmu_divisible` is needed.

The two proposed literal expectation definitions are in `proposed_marked_cost_statements.lean`. They quantify over `D`, prime `p`, the p-adic place instance, and the marked set/proof. The coefficient `C_p` contains no occurrence of that place or marked set. The natural exponent may depend on them; a global logarithmic upper bound need not.

## 5. All-place, same-family transport and a smaller global cap

For a fixed `D`, choose the same positive rational hybrid scale `q`, finite translate set `t`, and actual integral-column family `y` before any local place or twist. The proposed estimate does not change any of these choices or their ordinary norm.

At a hard served prime, the hybrid exponent is the retained exponent. For each place, choose a full marked set by the retained existence theorem. Section 4 supplies the source index into `Y^m A_iota + p^j A_iota`. The actual R2 marked physical transfer puts this source module, pulled back to ramified columns, inside the integral target for every permitted twist. `IndexDvd.comap` and `.sup` then give the actual square family matrix with

\[
\det U\mid p^{r|t|},\qquad r\le C_p.
\]

Taking valuation norms gives the price `|t| C_p log p`. The same real price is chosen before all places and twists. The matrix and integer `r` may be chosen locally, as permitted by the original `IndexLe` definition. No maximum over unbounded place-dependent integers is silently assumed. Intersecting the twist targets, as in R3-02, also keeps one matrix before all permitted twists at a fixed place if that stronger form is desired.

Retain the existing identity branch for unmarked and nonexceptional primes, and retain the actual Fourier-preimage level charge once. At a served prime,

\[
C_p=\alpha_\ell\,\mathrm{allowedLoss}(p)\,c,
\qquad \alpha_\ell=\frac{128}{3\ell}+\frac1{3\ell^2}.
\]

This equality uses that a served prime is not short. The weaker inequality using `Data.le_loss` also works where only the base loss lower bound is used.

There is an actual level estimate, not a rescaling argument. Since the level is not nonsplit,

\[
\mathrm{allowedLoss}(N)=4MFb,\quad
\log N\le30M\ell,\quad M^2\le4x,\quad A\ge xb.
\]

With `B=D.budget=FA ell^3`, it follows that

\[
\mathrm{allowedLoss}(N)\log N
\le120M^2Fb\ell\le480Fx b\ell
\le\frac{480}{\ell^2}B.
\]

Combining the unchanged allowed-loss sum with the improved served-prime coefficient gives the genuinely smaller universal source-derived family price

\[
\boxed{\quad\delta_{\rm new}
\le\rho_\ell\,|t|cB,\qquad
\rho_\ell=\frac{128}{3\ell}+\frac{1441}{3\ell^2}.\quad}
\]

The inequality deliberately overcounts by allowing the full budget for the served-prime sum and then separately adding the level. It is still strictly better than `|t| c B`: for `ell >= 64`,

\[
\rho_\ell\le\frac{3211}{4096}<1;
\]

for `ell >= 1000`, `rho_ell <= 1/20`. The actual scale assumptions imply the latter by a very large margin. No numerical experiment is used for these rational comparisons.

This transport is a paper composition of the actual retained type, gauge, Fourier, and valuation-ring index lemmas. It is not a new qualified Lean declaration and does not establish their complete transitive independence. It does identify a concrete smaller index certificate with the original family and all-place quantifiers.

## 6. Consequence for the fixed M49 completion budget

The M49 field `prefix_index` is an input certificate; it cannot be cited as an independent proof of a cheaper index. The existing `M49TaggedReceipt` also hard-codes `m49PrefixDelta = |used| c B`. Thus replacing that field's number without a new index proof would be invalid.

Section 5 provides the separate actual source proof needed for the same rows. The generic `M49FixedCompletion D n y V delta_new` can use it with the original `V`. One may retain the same complement, period, fit family and generator data and replace only the local index certificate and loss sequence; all unchanged completion fields still have the same types. The resulting S4 witness uses `delta_new` at the original `y`, with **`K=b^3/4`, `J=0`** and the original ordinary covolume cap. Merely applying the existing tagged theorem would continue to display its old `delta`; the cheaper witness must be constructed from the new certificate.

For the actual strong-prefix geometry let `d=rowDim`, `L=ell B`, `n+k=d`. Its retained bounds are

\[
|t|c\le(80/19)d\ell+2d,\quad
kb^4\le104d,\quad b\ge1000,\quad b\le L,\quad |H|\le b^3.
\]

They imply `n >= (999/1000)d` and `k(b^3/4-H) <= (1/1000)dL`, exactly as in the actual M49 budget proof. With `ell >= 1000` and `rho_ell <= 1/20`,

\[
2\delta_{\rm new}\le\tfrac1{10}|t|cB
\le\left(\frac8{19}+\frac1{5\ell}\right)dL
\le\tfrac12dL.
\]

Therefore, without changing `K`, `J`, the rows, or the norm,

\[
(2d+n)L+2\delta_{\rm new}+k(b^3/4-H)
\le\frac{3501}{1000}dL
\le4nL
\le n\ell L.
\]

This gives a concrete sufficient price for the exact S4.06 numerical receiver and preserves the S4.05 full-Gram witness. It is a consequence of the new source estimate, not an extra affordability assumption. Constructing and qualifying the complete same-family Lean witness remains separate work; no S4 unit is promoted by this note.

## 7. Additional actual full-mark factor-of-two improvement

The previous sections intentionally use the simple `sum markExponent <= AF` bound and already prove the requested improvement. There is also a source-specific sharpening for full marks.

Let `E` be the tops inducing a prime in `Lambda`, and `E'` the tops whose conjugate induced prime is in `Lambda`. Full coverage and `star_notMem` make these a disjoint partition of the tops. The set is nonempty because the identity is a top, so the full-mark conditions imply the prime is served. Put

`g = placeOfInt(-p)^(o_0(p))`.

The order `o_0(p)` is odd. Multiplication by `g` preserves the tops because its image under the defining `placeClass` homomorphism is the identity. The actual induced-place covariance for odd exponents sends each induced prime to its conjugate. Hence this permutation interchanges `E` and `E'`, proving `2 #E = #tops`. Consequently

\[
\sum_{\lambda\in\Lambda}a_\lambda
=\frac A2\#\mathrm{tops}\le\frac{AF}{2}.
\]

With the same rigorous tail bound, this changes `128 ell+1` to **`64 ell+1`** for full marks. It is again uniform over p-adic places and does not use a physical rank substitution. A separate exact Lean statement/proof for this counting step should be frozen before formalization if this stronger variant is selected. The two proposed definitions currently retain the simpler 128 coefficient and work for every marked set, not just full marks.

No additional assertion about orbit lengths or a factor of `m` in the marked-set cardinality is needed for either displayed cost improvement.

## 8. What the attempted alternatives did and did not establish

- Unused completion slack alone produces only a conditional index allowance. It is not a source-index estimate and was not used as the conclusion of this investigation.
- The already selected independent physical rows have no zero direction under the injective theta lift. Deleting a source kernel direction without an integral quotient calculation cannot automatically reduce the determinant cost.
- The R3-02 joint-quotient map retains cross-translate cancellation, but its kernel identity supplies no numerical generator-mass bound by itself. That route remains a distinct possible improvement.
- No generic matroid-selection theorem was reproved, and no new scale was chosen to pay a bad local determinant.
- The raw marked-product estimate above is the concrete successful calculation: its cap is derived from the actual source parameters and retained per-operator type, then transported without changing the family.

Arithmetic attribution remains Levent Alpöge / Claude / Anthropic, `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0. All qualification and source-dependency limitations remain explicit.
