# R3-05 follow-up: actual clipped-grid population frontier and obstruction

**Date:** 10 December 2026.  
**Status:** DERIVED ON PAPER from the identified actual-source declarations; no new Lean compilation, exact comparison, axiom audit or supplier admission.  
**Outcome:** the existing conditional power tail does not supply the required arbitrarily small tolerances. The actual signed-pole/energy source gives a quantitative obstruction on every sufficiently late full clipped grid, and a power-saving upper on its passing prime population under a surviving untwisted zero. No independent positive population estimate is supplied.

This investigation reuses the already delivered interpolation theorem and its complete clipped grid. It does not replace the grid, omit endpoints, select a prime after the horizon, promote one favorable window to a cofinal family, or treat a finite-height density estimate as an all-height result.

## 1. Exact objects and provenance

Set

\[
R_d(x)=\operatorname{primeError}(d,18480,x),\qquad
\phi=\varphi(18480)=3840,\qquad a=1/3840.
\]

The actual source is

\[
R_d(x)=\sum_{1\le n\le x}\lambda_d(n)(1/n-1/x)
 -\log x/3840-\Re\operatorname{logDerivMean}(d,18480,1),
\]

where \(\lambda_d(n)=\Lambda(n)\mathbf1_{n\equiv1\ (18480)}(1-\chi_d(n))\). The original logarithmic-derivative constant remains present. The allowed prime class is exactly \(d\equiv9239\pmod{18480}\). [S1, S2]

For \(Y\ge2\) and \(0<s\le1/2\), use the existing definitions

\[
T=Y^{3/2},\quad h=Y^{1/2+s},\quad
K=\left\lceil\frac{T-Y}{h}\right\rceil,\quad
z_j=\min(Y+jh,T)\quad(0\le j\le K).
\]

Both endpoints and every intermediate index are included. Define the finite predicate

\[
P_s(d,C,Y):\iff
\forall j\in\{0,\ldots,K\},\quad R_d(z_j)\le C z_j^{-1/2+s},
\]

and the fixed-prime, fixed-amplitude cofinal population

\[
\mathcal G_s=\left\{d:\operatorname{Allowed}(d),\quad
\exists C_d>0\ \forall B\in\mathbb R\ \exists Y\ge\max(B,2):
P_s(d,C_d,Y)\right\}.
\]

The amplitude is chosen before every horizon; it may depend on the prime and tolerance. The separate population requirement is the literal

\[
\operatorname{CountRich}(\mathcal G_s):\iff
\forall\varepsilon\in(0,1)\ \forall B\in\mathbb N\ \exists X\ge\max(B,2):
X^{1-\varepsilon}\le\#\{d\le X:d\in\mathcal G_s\}.
\]

This is not a statement about one large prime cutoff or a moving prime chosen for each window. [S3, S4]

The baseline sources were read at `9f62bf89b4e86adcdfea155c2322859bed000bdd`. The existing R3 mesh source was read from the immutable local commit `a000f1c1bb401191f9cbc6fa5ba663da17d321f8`, even though the working branch has since advanced. R3-06 was read at `5adaf8ab001e84cfbb58b57dc46fcbcdbf47bb04`. R3-07 source was read at its manifest-listed local historical commit `8c1feda21c91d5d16cb69a89224db659be16edc9`; its bytes and Git blob match the manifest for published `b62a4dc4164e508ea5f2869f2beaeea3b3bc2d23`. The latter published commit was not available as a local tree, and no new hosted readback is claimed.

`PRIMARY_SOURCE_IDENTITIES.json` records SHA256, Git blob, exact read revision, and snapshot paths for 24 source/handback records. The arithmetic source retains the Alpöge / Claude / Anthropic attribution and `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0. Source inspection is not transitive proof qualification.

## 2. What the existing 5/48 tail actually supplies

The existing declaration is

\[
\operatorname{SevenEighthsNonvanishing}\Longrightarrow
\operatorname{FixedPowerTail}(5/48,R_d)
\]

for the stated prime/modulus conditions. `FixedPowerTail α R` is precisely

\[
\exists C_d>0\quad\forall^\infty x,\quad |R_d(x)|\le C_dx^{-\alpha}.
\]

`SevenEighthsNonvanishing` quantifies over **all moduli**, with its principal-character exception. It is an explicit analytic premise, not a result established in this investigation. [S5, S6]

For a fixed prime with this tail, retain its fixed \(C_d\) and eventual cutoff \(X_d\). If

\[
s\ge\tfrac12-\alpha,
\]

then every \(x\ge\max(X_d,1)\) satisfies

\[
R_d(x)\le C_dx^{-\alpha}\le C_dx^{-1/2+s}.
\]

For each horizon choose \(Y=\max(B,2,X_d)\). Every one of the original samples lies in \([Y,Y^{3/2}]\), so all samples satisfy the same bound, with the same prime and coefficient. No diagonal or finite-window inference is used. At equality the prime-dependent coefficient is retained; no coefficient-one conclusion is asserted.

Consequently, a tail family for every allowed prime gives CountRich of the grid-good set by inclusion of the entire allowed class, using the existing `m26_allowed_countRich`. For \(\alpha=5/48\), the exact first-scale frontier is

\[
\boxed{s\ge19/48\approx0.3958333333.}
\]

It supplies **none** of the reduced target interval \(0<s<3/8\). The fixed-power selected-prime interface with coefficient one has the corresponding strict range \(\beta>43/48\); the grid's free fixed amplitude permits equality at \(s=19/48\). [S7]

The baseline also contains a stronger closed-endpoint source result under the same explicit nonvanishing premise, giving an eighth-power bound and hence the frontier \(s\ge3/8\). That is still outside the required strict small-tolerance interval, and its existence in source is not fresh formal acceptance. [S8]

### Sharpness of the inference from a power tail alone

This is a logical diagnostic, not an actual L-function counterexample. Fix \(\alpha>0\), and on \(x\ge1\) take \(R(x)=c x^{-\alpha}\) with \(0<c\le1/(3840\alpha)\). It has the stated power tail. It even satisfies the same one-sided transport law for \(1\le x\le z\): writing \(v=\log(z/x)\ge0\),

\[
R(x)-R(z)=cx^{-\alpha}(1-e^{-\alpha v})
\le c\alpha v\le v/3840.
\]

If \(s<1/2-\alpha\), the original grid's right endpoint alone gives

\[
R(T)T^{1/2-s}=cY^{\frac32(1/2-s-\alpha)}\longrightarrow\infty.
\]

Thus no fixed coefficient can work on cofinally many full grids. A power tail plus the delivered transport law cannot logically improve the frontier. Additional source-specific arithmetic information is necessary. This diagnostic neither assigns such a field to `primeError` nor asserts an off-critical zero exists.

## 3. A quantitative positive maximum of the actual full grid

For the actual error define the finite maximum

\[
Q_s(d,Y)=\max\left(0,\max_{0\le j\le K}
 R_d(z_j)z_j^{1/2-s}\right).
\]

This quantity depends on the observation horizon. It is a one-sided positive maximum, **not** a norm or a proposed horizon-independent supplier coefficient. Every sample satisfies the bound with coefficient \(Q_s(d,Y)\ge0\).

Reuse the already delivered finite-grid interpolation conclusion: all these sample inequalities imply

\[
R_d(x)\le(Q_s(d,Y)+a)x^{-1/2+s}
\qquad(Y\le x\le Y^{3/2}).
\]

No interpolation or grid reconstruction is being added here. The physical complete-window energy is the original

\[
E_d(Y)=\operatorname{weightedEnergy}(d,Y)
=\int_Y^{Y^{3/2}}[R_d(x)]_+^2\,dx.
\]

Its existing exact integral receiver now yields

\[
\boxed{
E_d(Y)\le
\frac{(Q_s(d,Y)+a)^2}{2s}(Y^{3s}-Y^{2s})
\le\frac{(Q_s(d,Y)+a)^2}{2s}Y^{3s}.}
\tag{1}
\]

The normalizations agree because `weightedRamp d x = x * primeError d 18480 x` and the positive-energy density divides its square by \(x^2\). The original interval, source and lower endpoint subtraction are retained. The energy receiver requires \(s>0\), exactly as assumed. [S2, S4, S9]

In particular,

\[
\boxed{\mathcal G_s\subseteq\{d:\mathrm{Good}_{3s}(d)\}.}
\tag{2}
\]

For a fixed grid-good prime with coefficient \(C_d\), use the fixed positive energy coefficient \((C_d+a)^2/(2s)\) on precisely the same cofinal windows. This direction does not require the eighth-power tail or any second-scale assumption. No reverse inference from small energy to every grid sample is made.

## 4. A surviving untwisted zero forces divergence on every late grid

Assume, for purposes of an obstruction, that an actual character \(\chi\) modulo 18480 has

\[
\operatorname{entireL}(\chi,\rho)=0,\qquad
\delta=\Re\rho-1/2>0.
\]

The existing nonvanishing on \(\Re\rho\ge1\) gives \(\delta<1/2\). Fix \(b\) with \(1/2<b<\Re\rho\), and fix one allowed prime \(d\) satisfying

\[
\mathrm{TwistsAvoid}(d,b,|\Im\rho|).
\]

This retains the actual closed finite-height avoidance predicate for every character modulo 18480. The baseline `eventual_weighted_energy_growth_of_untwisted_zero` then gives, for every \(0<h<3\delta\),

\[
\forall^\infty Y,\qquad Y^h\le E_d(Y).
\tag{3}
\]

This is a bound on **every sufficiently late complete window**, not merely infinitely many isolated points. The fixed-prime threshold is allowed to depend on the prime, zero and exponent. The source derives it from the actual signed residue and the polar/Landau complete-window localization. There is no `SevenEighthsNonvanishing` premise in this obstruction. [S10]

Combining (1) and (3), with positive \(s\), gives

\[
Q_s(d,Y)+a\ge\sqrt{2s}\,Y^{(h-3s)/2}
\]

eventually. In particular, if \(0<s<\delta\), choose any

\[
0<e<\tfrac32(\delta-s),\qquad h=3\delta-2e.
\]

Then \(3s<h<3\delta\), so

\[
\boxed{
Q_s(d,Y)+\frac1{3840}\ge
\sqrt{2s}\,Y^{\frac32(\delta-s)-e}
\quad\text{on every sufficiently late full grid}.}
\tag{4}
\]

The exponent is strictly positive. After increasing the threshold once more, the right side exceeds \(a\); the finite maximum is then attained at an actual grid index and not by the artificial zero in its definition. To refute a particular fixed amplitude \(C>0\), increase the threshold until the right side exceeds \(C+a\). Then \(Q_s(d,Y)>C\), and some original sample violates that fixed amplitude on every later grid. The violating index can depend on \(Y\), which is entirely sufficient to refute a requirement covering **all** indices. No prime is changed with \(Y\).

This is a source-specific quantitative obstruction added by the present composition. It does not assert that a surviving zero exists, provide a new lower bound on its displacement, or settle a boundary case \(s=\delta\). The strict exponent gap is essential.

## 5. Power-saving population restriction

For the same actual zero and \(0<s<\delta\), (2) and the existing R2 `good_subset_bad_of_untwisted_zero`, at energy exponent \(\kappa=3s\), give

\[
\boxed{\mathcal G_s\subseteq\mathrm{Bad}(b,|\Im\rho|).}
\tag{5}
\]

Equivalently, a grid-good prime cannot be an avoided prime of §4. Its grid amplitude is fixed first; its cofinal horizon is then chosen beyond the eventual failure threshold. No intersection of unrelated cofinal events occurs.

The actual `bad_count_power_saving` theorem bounds the latter set. Therefore there are \(\eta\in(0,1)\), \(C_0>0\), and \(X_0\) with

\[
\#\{d\le X:d\in\mathcal G_s\}
\le C_0X^{1-\eta}\quad(X\ge X_0).
\tag{6}
\]

The source's quantitative choice is

\[
\eta=\tfrac14\min\left(1,\frac{b-1/2}{9}\right).
\]

Taking \(b=1/2+\delta/2\), and using \(0<\delta<1/2\), gives the explicit admissible saving

\[
\boxed{\eta=\delta/72.}
\tag{7}
\]

The coefficient and cutoff still depend on the fixed zero/height. This is not a uniform-in-height estimate. `CountRich` is incompatible with (6): use its exponent \(\varepsilon=\eta/2\) and a cutoff large enough that \(X^{\eta/2}>C_0\). [S10, S11]

### Restriction on finite grid snapshots after fixing a prime cutoff

Fix a positive amplitude function \(A_d\) on allowed primes, before either cutoff or window. Define

\[
\mathcal P_s^A(X,Y)=\{d\le X:\operatorname{Allowed}(d),\ P_s(d,A_d,Y)\}.
\]

For every finite \(X\), synchronize the finitely many avoided-prime failure thresholds from §4, or apply R3-06 finite-cutoff saturation with energy amplitude

\[
B_d=(A_d+a)^2/(2s)>0,\qquad\kappa=3s.
\]

This supplies \(H(X)\ge\max(X,2)\) such that, for \(Y\ge H(X)\), every prime passing the full grid belongs to the same actual twist-exception set. Consequently,

\[
\boxed{\forall X\ge X_0\ \forall Y\ge H(X),\quad
\#\mathcal P_s^A(X,Y)\le C_0X^{1-\delta/72}.}
\tag{8}
\]

The constants \(C_0,X_0,\delta/72\) come from the fixed-height density theorem and are independent of \(Y\). **No growth rate for \(H(X)\) is asserted.** In particular (8) gives no conclusion along arbitrary independently cofinal pairs \((X_n,Y_n)\). [S12]

For a useful normalized diagnostic, allowed CountRich permits cofinal cutoffs with
\(N_{\mathrm{allowed}}(X_n)\ge X_n^{1-\delta/144}\). Along any windows chosen **afterwards** with \(Y_n\ge H(X_n)\), (8) gives

\[
\frac{\#\mathcal P_s^A(X_n,Y_n)}{N_{\mathrm{allowed}}(X_n)}
\le C_0X_n^{-\delta/144}\longrightarrow0.
\]

This does not reverse MassInf-to-CountRich, use a prime number theorem, or discard the horizon synchronization condition.

## 6. Strength of the requested small-tolerance population

Suppose CountRich of \(\mathcal G_{s_i}\) were supplied for a sequence \(s_i>0\) tending to zero. If any untwisted character modulo 18480 had a zero with positive displacement \(\delta\), choose \(i\) with \(s_i<\delta\). Equations (5)–(7) contradict richness. Thus the requested population would force

\[
\boxed{\forall\chi\bmod18480\ \forall\rho,\quad
\Re\rho>1/2\Longrightarrow\operatorname{entireL}(\chi,\rho)\ne0.}
\tag{9}
\]

This conclusion follows without the seven-eighths analytic premise in the obstruction chain. It is a fixed-modulus, all-height nonvanishing consequence, not merely a density statement at a fixed height.

For the S1 energy transfer, first restrict and reindex to a cofinal tail \(t_j=s_{i_0+j}\) with \(0<t_j\le1/2\) for every \(j\); this exists because \(s_i\to0\). Equation (2) then transfers that rich null sequence to the literal S1 energy supplier at exponents \(3t_j\to0\). Its existing conditional confinement receiver reaches the existing stock-RH gate. One can also obtain every positive energy exponent by selecting \(t_j<\kappa/3\), retaining the same cofinal windows and increasing the exponent on \(Y\ge2\). [S13]

**No equivalence with RH has been proved here.** Neither RH alone nor untwisted nonvanishing only at modulus 18480 has been shown to produce the required actual quadratic-twist grid populations. The one-way implication (9), and the S1 conditional receiving path, already establish that the remaining population task contains the original hard arithmetic content. Renaming it as a rank condition, normalized mass estimate or sample population does not supply that content.

## 7. What the recent peer results do and do not provide

**R3-06 / S1–N2.** Its finite-cutoff recurrent-count and recurrent-weight criteria preserve a positive amplitude function and a prime cutoff before arbitrarily late observation indices. They give a valid route from an actual energy snapshot lower count to cofinal energy-good populations. They do not prove that lower count, and energy-good does not automatically imply a bound at every grid sample. We use its actual finite-cutoff obstruction only in the safe direction from grid passing to energy passing. [S12, S14]

**R3-07 / S2.** The new full-family equivalence chooses a prime before every finite height only after assuming the original full S2 supplier. Its forward proof explicitly uses that full supplier to exclude untwisted zeros and a selected eventual upper at a smaller exponent to force all-height residue cancellation. It is not a compactness argument turning existing finite-height density into an all-height prime, and it supplies neither a CountRich set nor the present grid population. Its signed boundary budget is confined to the \(7/8\) endpoint and retains an unproved actual budget; that corresponds to \(s=3/8\), not to \(s\downarrow0\). [S15]

**Fixed-height density.** In `ZeroFreeTwist.lean`, the height is fixed before the big-O witness. The proof uses a positive minimum of the Gaussian Mellin norm on a height-dependent compact rectangle, and the large-prime threshold depends on that minimum. No uniform or summable all-height exceptional-set estimate is exposed by the declaration. Finite-height power saving cannot justify fixing a prime through unbounded heights. [S16]

**Matching-order receiver.** The baseline `CountRichMatchingOrders` interface, on a positive null sequence and under its explicit seven-eighths premise, is sufficient to produce actual small-error populations by canceling grouped signed residues. It contains an all-height, rich-population arithmetic premise that has not been supplied. Its own untwisted-zero obstruction confirms its strength. It is a valid receiving interface, not an independent estimate available for this follow-up. [S17]

## 8. Exact remaining positive estimate

The original target is still to prove CountRich of \(\mathcal G_s\) at arbitrarily small positive \(s\). A sufficient finite-cutoff arithmetic estimate, in the spirit of R3-06, would be: choose one positive function \(A_d\) first, and prove

\[
\forall\varepsilon\in(0,1)\ \forall B\in\mathbb N\ \exists X\ge\max(B,2)
\ \forall H\in\mathbb R\ \exists Y\ge\max(H,2):
\#\mathcal P_s^A(X,Y)\ge X^{1-\varepsilon}.
\tag{10}
\]

The cutoff is fixed before arbitrarily late observation windows. For a finite cutoff, every nongood prime eventually fails the full grid at its fixed amplitude. Synchronizing those eventual exclusions transfers a late passing count to the static grid-good population. This is a sufficient criterion only: individually cofinal good-prime windows need not synchronize to prove (10). No actual arithmetic proof of (10) is available in the inspected sources, and this note does not package it as a new solved theorem or supplier.

The actual contribution here is the quantitative restriction (4), with its population and snapshot consequences (5)–(8). These identify how any successful positive estimate must defeat the surviving-zero obstruction without changing primes, amplitudes, samples or endpoints. No new interpolation proof, finite numerical success, synthetic positive construction, or broad build is used.

## 9. Evidence and limits

All writes for this subtask are confined to `followup/population`. Source repositories, caches, compiler pins, registries and commits were not modified. No Lean process or test suite was run. No new Lean body or independent expected fixture is claimed. The mathematical compositions remain paper derivations subject to independent review and complete eventual formal qualification. The existing mesh and peer R3 candidates retain their previously reported uncompiled status.

The retained snapshots and hash inventory make the primary inputs reviewable even if other working directories change. The local peer handbacks were available and read directly; their Drive IDs are recorded as parent-provided metadata, not as fresh Drive authentication.

**RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN.**

## Source map

All paths below are under `source_snapshots/`; exact identities are in `PRIMARY_SOURCE_IDENTITIES.json`.

| Label | Primary source and relevant declarations |
|---|---|
| S1 | `base/Zeta23Arithmetic/New/Endgame/PrimeError.lean`: `lambdaClass`, `primeError`, `primeError_eq_sum`, `isPolar_primeError` |
| S2 | `base/Zeta23/OPICATerminal/Analytic/Weighted/PrimeErrorSource.lean`: `AllowedPrime`, `weightedRamp`, `weightedEnergy`, `weightedResidue` |
| S3 | `base/Zeta23/Step4Compression/Common/Definitions.lean`: `CountRich`, `PowerSavingCount` |
| S4 | `r3_mesh/Zeta23Arithmetic/Research/Step4Compression/S34Slack/ActualClippedGrid.lean`: `primeError_power_mesh_bound`, `pointwise_window_good_iff_clipped_grid`; existing proof's complete finite grid |
| S5 | `base/Zeta23/Step4Compression/Analytic/GWIN/FixedPrimePowerMargin.lean`: `FixedPowerTail` |
| S6 | `base/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorContourShift.lean`: `primeError_power_tail_of_seven_eighths`; `PrimitiveCharacterOrders.lean`: `SevenEighthsNonvanishing` |
| S7 | `base/Zeta23Arithmetic/Research/Step4Compression/Continuation/M26Population.lean`: `m26_allowed_countRich`; `PrimeErrorContourShift.lean`: `populations_of_seven_eighths` |
| S8 | `base/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorClosedEndpoint.lean`: `populations_at_closed_eighth`; `FixedPrimeBalancedSelector.lean`: `countRich_balanced_windows_of_eighth_power` |
| S9 | `base/Zeta23/Step4Compression/Weighted/CompleteWindow.lean`: `energy_upper_of_pointwise_premise_complete_window` |
| S10 | `base/Zeta23/Step4Compression/Weighted/S1/R2CharacterEnergyObstruction.lean`: `eventual_weighted_energy_growth_of_untwisted_zero`, `not_good_of_untwisted_zero`, `good_subset_bad_of_untwisted_zero`, `powerSaving_good_of_untwisted_zero` |
| S11 | `base/Zeta23/Step4Compression/Weighted/S1/BadDensity.lean`: `bad_count_power_saving`; `PopulationCounting.lean`: `countRich_not_subset_power_saving` |
| S12 | `r3_06/Zeta23/Step4Compression/Weighted/S1/R3SnapshotSaturation.lean`: `finite_cutoff_saturation_of_untwisted_zero`, `snapshot_good_power_saving_of_untwisted_zero` |
| S13 | `base/Zeta23/Step4Compression/Weighted/S1/Targets.lean`; `SelectedPrimeConfinement.lean`: `rh_of_countRich_cofinal_exponents` and conditional all-exponent receiver |
| S14 | `r3_06/Zeta23/Step4Compression/Weighted/S1/R3NormalizedPopulation.lean`; `r3_06_handback/R3_S1-N2_handback_2026-12-10.md` |
| S15 | `r3_07_local/Zeta23/Step4Compression/Weighted/S2/SelectedPrimeAllHeights.lean`; `r3_07_handback/R3_S2_handback_2026-12-10.md` |
| S16 | `base/Zeta23Arithmetic/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean`: `zero_density_quadTwist`, `exists_entireL_quadTwist_ne_zero` |
| S17 | `base/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorResiduePopulation.lean`: `CountRichMatchingOrders`, `full_populations_of_countRich_matching_orders`, `untwisted_nonvanishing_of_countRich_matching_orders` |
