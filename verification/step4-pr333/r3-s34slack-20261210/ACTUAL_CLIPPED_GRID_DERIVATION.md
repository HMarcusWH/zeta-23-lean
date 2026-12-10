# R3 S34+.S — actual arithmetic finite-grid reduction

## Disposition

The mathematical derivation below is source-specific and uses the actual `primeError` finite-sum identity. The six supplied Lean roots are **CANDIDATE_UNCOMPILED** until fresh exact-source checks run. The initial independent fixture was frozen before the proof draft. Independent manual review then found that three fixture implications needed parentheses around their final equivalences. The corrected fixture is therefore a retrospective source-draft correction before any compilation; the initial bytes/hash are preserved in evidence. Neither the sampled arithmetic population nor the analytic tail is proved here. No supplier, terminal or original unit is promoted.

The existing `Continuation/FixedPrimeBalancedSelector.lean` already contains `balanced_of_pointwise_window_good` and `balanced_good_iff_pointwise_window_good`; repeating that reduction would not be a new result. The new ingredient is a quantitative one-sided transport law derived directly from arithmetic positivity, followed by an explicit finite grid that covers the complete original first-scale interval.

## 1. Unconditional arithmetic transport

Let d be any prime, M any nonzero natural modulus, and write

R(x) = primeError d M x, phi = Nat.totient M > 0.

For 0 < x <= z choose the same integer A = ceil(z) in both instances of `primeError_eq_sum`. The exact source identity is

R(v) = sum_{nu in [1,A]} lambdaClass(d,M,nu) (A/nu-A/v)_+ / A
       - log(v)/phi - Re(logDerivMean(d,M,1)), for v=x,z.

The actual source theorem `lambdaClass_nonneg_and_abs_le` supplies nonnegativity of every weight. Since x <= z, A/z <= A/x, so each positive-part summand at x is no larger than the corresponding summand at z. The centering constant cancels. Therefore

**R(x) <= R(z) + (log z-log x)/phi.**

This does not use a tail, a selector, a pointwise supplier, RH, GRH or any sample regularity hypothesis. The actual arithmetic provenance is `Zeta23Arithmetic/New/Endgame/PrimeError.lean`, retained from Alpoge / Claude / Anthropic, lsernau/grh-lean commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.

Using log(z/x) <= z/x-1 gives the explicit right-sample cost

R(x) <= R(z) + (z-x)/(phi*x).

Let s <= 1/2, C >= 0 and suppose

x <= z, z-x <= D*x^(1/2+s), R(z) <= C*z^(-1/2+s).

Because the last exponent is nonpositive, z^(-1/2+s) <= x^(-1/2+s). Hence

**R(x) <= (C + D/phi)*x^(-1/2+s).**

The single-point statement does not need a separate D>=0 premise: its displayed gap inequality already has the required meaning; no sign is hidden or used in the proof. In the complete-window application D=1.

## 2. An explicit finite grid inside the complete original window

Fix 0 < s <= 1/2, Y >= 2 and define

T = Y^(3/2), h = Y^(1/2+s),
K = ceil((T-Y)/h),
z_j = min(Y+j*h, T), for integers 0 <= j <= K.

Every sample lies in the original closed interval [Y,T]. Clipping the final sample to T is essential: it avoids requiring a bound at a point outside the window. At the endpoint x=T, the construction chooses j=K and z_j=T.

For every x in [Y,T], choose j=ceil((x-Y)/h). Then j<=K, x<=z_j and z_j-x<=h. Since s>0 and x>=Y, h<=x^(1/2+s). Consequently, the finite collection

R(z_j) <= C*z_j^(-1/2+s), for all 0<=j<=K,

implies the complete real-window estimate

**R(x) <= (C+1/phi)*x^(-1/2+s), for every x in [Y,Y^(3/2)].**

At the actual modulus M=18480, phi=3840. The cost is therefore the fixed increment 1/3840 in the amplitude, independently of Y and d. The same prime and the same complete window are retained.

Conversely, an upper bound on the complete interval bounds every clipped-grid sample with unchanged C. Thus cofinal complete one-sided windows with a fixed positive amplitude are equivalent to cofinal finite clipped-grid windows with a fixed positive amplitude. The forward direction retains C; the reverse direction uses C+1/3840. No window is shortened and no prime or amplitude is selected after a horizon.

## 3. Quantitative sample count

The number of sample indices is K+1; clipping duplicates, if any, only decrease the number of distinct sample points. For Y>=1,

K+1 < (T-Y)/h + 2
    = Y^(1-s)-Y^(1/2-s)+2
    <= Y^(1-s)+2.

The separately supplied Mathlib-only support root states the final strict bound. For the requested range 0<s<3/8 this reduces complete-window arithmetic checking to fewer than Y^(1-s)+2 explicit sample indices per chosen window. It does not show that any window, or a rich prime population of windows, satisfies those checks.

## 4. Exact relationship to S34S.08

Write G_s for the set of allowed primes d for which there is a fixed C_d>0 such that, beyond every requested B, some Y>=max(B,2) has all of the above finite sample inequalities.

The new arithmetic proof gives, without a tail premise,

G_s = {d | PointwiseWindowGood s d}, for 0<s<=1/2.

The existing receiver `balanced_good_iff_pointwise_window_good` additionally requires

EighthPowerTail(primeError d 18480),

an eventual absolute bound |R_d(x)|<=D_d*x^(-1/8) with fixed D_d>0. This premise is retained literally in the new balanced-grid equivalence. Its zero-coefficient direction chooses A_x=0 and obtains a uniform residual for the entire second-scale interval; its reverse direction retains the original M51 signed selector. The new source does **not** prove this tail. The existing actual contour route under `SevenEighthsNonvanishing` returns a `FixedPowerTail(5/48)` statement, which must not be silently relabelled as this stronger eighth-power tail.

Under the explicitly quantified tail family for allowed primes, the exact S34S.08 balanced supplier is equivalent to

for every 0<s<3/8, CountRich(G_s).

This composes the new grid arithmetic with the already integrated `balanced_supplier_iff_small_tolerance`; that old monotonicity result is reused, not counted as new. The CountRich condition is still the frozen one with its full epsilon/B/X quantifiers. Neither a cofinal isolated sample nor finite experimental success supplies it.

## 5. Receiving interfaces and remaining task

- **R3-06/07:** supply a rich set of fixed allowed primes and cofinal finite-grid bounds with one positive amplitude per prime. All j<=K must be controlled, not one favorable j. The explicit right-grid error is only 1/3840.
- **R3-08:** qualify the uniform second-scale input needed by the balanced receiver; the current delivered equivalence retains `EighthPowerTail` and the retained M51 dependency. A weaker adequate tail could be connected only by a separately proved adapter, not by changing this fixture.
- **Central:** qualify the independent literal fixtures, candidate, rigid exact-type checks, axioms, four-channel closure, fresh repeat, dependency reconstruction and alternate checker. The Gamma and retained-window original selector groups and all four terminals remain unchanged.

The smallest new arithmetic obligation is the finite clipped-grid population G_s at 0<s<3/8. This is a more concrete complete-window task, not a population proof or a hidden assumption of the desired conclusion.

## 6. Diagnostic controls

`check_clipped_grid_controls.py` uses exact rational arithmetic at s=1/4 with Y=a^4, h=a^3 and T=a^6. Rational nonintegral a makes the final index genuinely overshoot before clipping. It checks endpoint membership, right-sample coverage, exact index/count identities, and rejects dropping the final endpoint or keeping an out-of-window last sample. The checks remain active under Python -O. These finite geometry controls do not certify a Lean proof or establish any actual primeError sample bound.
