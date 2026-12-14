# From the two geometric heights to the four prime profiles

**Scope.** This is a deduction on the attributed lower theorems of [Zeta23Arithmetic at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic), originally Alpöge / Claude / Anthropic, [lsernau/grh-lean at 72fead102](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207). The deduction bypasses the old star inequality, eventual prime bound, principal wrapper and RH or GRH endpoints. It retains the attributed filling, comparison, periods, fitted twists and analytic inputs named below. It provides no independent certification of these results.

## 1. Keep the denominator equal to the selected rank

Fix $18480\mid Q$, $Q>0$, and prime $p\equiv Q/2-1\bmod Q$. This is precisely [Parameters, lines 29–45](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/Different.lean#L29-L45). For an admissible datum put $D=\mathrm{rowDim}$, $\ell=\log b$, $B=fa\ell^3$ (the budget), $L=\ell B$, $H=\mathrm{mainHeight}$, and $R=m\,\mathrm{remainder}$. These symbols are local to this argument. In particular $R$ is a scalar price, distinct from the prime errors.

[ShortAndEnough, lines 138–149 and 181–186](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean#L138-L186) gives $D>0$ in Data.enough_forms. The same source defines IndexLe with all required places and prime-to-level twists. [Data.exists_family_covolumeSq_le, lines 86–100](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/LongForms.lean#L86-L100) gives one independent family of $n$ rows with
$$
 (1-4/b^2)D\le n\le D,\qquad
 \delta\le 5D\log(1+b^2)B,\qquad
 V=n(H-R+L).
$$
Here $\delta$ bounds the index and $e^V$ bounds the squared covolume of the untwisted lifts at every embedding. The upper bound $n\le D$ is linear independence.

Use [exists_isFitFamily, line 32](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Selmer/FitTwistsExist.lean#L28-L32) **once**. For this same fit at every embedding the [two height theorems, lines 27–63](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/LongForms.lean#L27-L63) give
$$
 \begin{aligned}
 \mathrm{height}((\mathfrak z_\theta/\mathfrak z_1))&\le V+2\delta+Db,\\
 \mathrm{height}((\mathfrak z_1/\mathfrak z_\theta)^2)&\le 2D(2L-H).
 \end{aligned}
$$
This is shorthand for the source HeightLe predicates on families. Volumes are nonzero by [Data.volume_iota_eq_prod_liftVolume, lines 45–46](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Rows/RowVolume.lean#L40-L46). Square the forward bound and multiply by the reciprocal one. By [HeightLe.nonneg, line 73](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Heights/Heights.lean#L73) the sum of those allowances is nonnegative. Substituting $V$ immediately gives
$$
 nR\le(n+2D)L+2\delta+Db-(D-n)H. \tag{1}
$$
Thus the missing fraction multiplies only $H$. Use just $|H|\le b^2x^{99}$ from [Data.abs_mainHeight_add_remainder_le, lines 82–83](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean#L80-L83). For large scales $n>0$ and
$$
 \frac{R}{L}\le
 1+\frac{2+10\log(1+b^2)/\ell+(b+4x^{99})/L}{1-4/b^2}
 =23+o(1).
$$
Indeed $a\ge xb$, $f\ge1$ and $b$ dominates every fixed power of $x$ on the scales below. In particular $R\le24fa\ell^4$ eventually. If one uses only the packaged Data.integral_forms_long at [lines 71–79](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/LongForms.lean#L71-L79), replace $2$ by $3$ in the numerator and omit $b/L$. This gives $24+o(1)$ and the safe constant 25.

For a numerical guard assume $x\ge1$, $b\ge x^{99}$, $b,\ell\ge20$. Then $(b+4x^{99})/L\le5/\ell^4$ and $\log(1+b^2)\le2\ell+b^{-2}$. The resulting rational bound on $R/L$ is $735721/31680<24$. The analogous bound for the packaged long theorem is $87241/3600<25$. The script check_price.py checks the scalar identities and these two inequalities.

### A termwise sign removes the crude bound

There is a shorter mathematical substitute for Data.abs_mainHeight_add_remainder_le in (1). In fact $H\ge0$ eventually. At any infinite place write $y$ for its nominal weight and $w$ for its actual zeroth integral weight. The [roundings and cost definitions](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/AdmissibleData.lean#L95-L159) give $0<y\le w$. Since $0\le1-\eta_p(n)\le2$, dropping the nonnegative weight subtracted in each positive part yields
$$
 \mathrm{primeSum}(y,\sigma)\le 2y\sum_{n\le a}\Lambda(n)/n\le4y\log a.
$$
Indeed $\log(a!)=\sum_{n\le a}\Lambda(n)\lfloor a/n\rfloor$ by interchanging divisors, and $\lfloor a/n\rfloor\ge a/(2n)$ there. On the scales of §2 the conductor $N_1=Q\cdot3^{\lfloor\log_3 s\rfloor+5}2^s$ is polynomial in $x$ since $s\le32\log x$. Thus $a\le xb+N_1$ and $\log a\le2\ell$ eventually. The [constant $\Omega$](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/Different.lean#L93-L95) is at most $2\pi\exp(\mathrm{chowlaSelbergConst}(p))$ since the absolute discriminant is a nonzero integer. The two auxiliary primes give $g\ge b^{20}$. Therefore
$$
 \mathrm{jetSize}(w)=\log(w!)+w\log(g/\Omega)\ge19\ell w,
 \qquad \mathrm{primeSum}(y,\sigma)\le8\ell y
$$
for all sufficiently large $x$ at fixed $p$. Each summand in dirCost is nonnegative. It follows that $-(D-n)H\le0$ and the $4x^{99}$ allowance in the bound following (1) can be deleted. This still requires the stated rank hypothesis in Data.heightLe_volume_rows.

## 2. A fixed-prime upper using only the source selector

Write $E_q(x)=\mathrm{primeError}(p,q,x)$ for $q=Q,1$. Take $0<\epsilon<1/100$ fixed. For every sufficiently large real $x$, [exists_data, lines 57–59](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/DataExist.lean#L55-L59) gives $\ell=x^\epsilon$, initial $\log x_1=x^{\epsilon/6}$ and $A=\#\mathrm{tops}/\#\mathrm{thick}\le\ell$. Here $f=\varphi(Q)\#\mathrm{tops}$ by [Different, lines 176–184](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/Different.lean#L174-L184).

Set $T=x^{\epsilon/12}$ so $T^2$ is the initial $\log x_1$. Both $E_q(e^v)$ are polar by [isPolar_primeError, lines 74–79](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/PrimeError.lean#L74-L79). With $A$ already fixed and $0\le A\le e^T$, use [IsPolar.exists_window_sub_mul_le, lines 77–83](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/OneSidedCriterion.lean#L77-L83) to choose one $u\in[T,T^2]$ with $E_Q(e^u)-A E_1(e^u)\le e^{-T}$. Replacing $\log x_1$ by $u$ preserves the [data structure, lines 30–52](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/AdmissibleData.lean#L30-L52). The lower constraint $10^6\log x\le u$ holds eventually and the two upper constraints on $u$ improve. Apply §1 **after** this change, including the choice of family and fit.

By [Data.remainder_eq, lines 94–95](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean#L92-L95) and $m\ge\sqrt x$,
$$
 \begin{aligned}
 E_Q(x)&=\frac{R}{ma\,\#\mathrm{thick}}+E_Q(e^u)-A E_1(e^u)\\
 &\le24\varphi(Q)\,x^{-1/2+5\epsilon}+e^{-x^{\epsilon/12}}. \tag{2}
 \end{aligned}
$$
Thus any prescribed $\beta>1/2$ admits $E_Q(x)\le x^{\beta-1}$ eventually, by taking $5\epsilon<\beta-1/2$. All thresholds may depend on $p,Q,\epsilon$.

One can instead keep the initial datum if a quantitative prime number theorem in **fixed** progressions is admitted. For both $q=Q,1$ that theorem gives $\sum_{n\le y}\lambda_{p,q}(n)=y/\varphi(q)+O_{p,q,K}(y/\log^K y)$ for any fixed $K$. Indeed apply it on reduced classes modulo $qp$ and add $O_p(\log y)$ for powers of $p$. Integrate the derivative of the centered ramp, $(\sum_{n\le y}\lambda_{p,q}(n)-y/\varphi(q))/y^2$. The limiting center equals the prescribed Laurent finite part by the Mellin identity at one. Thus $E_q(y)=O_{p,q,K}((\log y)^{1-K})$. Taking $K>7+6/\epsilon$ makes the combined error $O(x^{-1})$. This option bypasses the window and the change to the datum. The selector proof of (2) requires no such extra theorem.

## 3. The correct all-height inference

At $Q=18480$ equation (2) holds for every allowed prime individually. In particular the positive energy in the S1 window is at most $Y^{3s}/(2s)$ eventually for any $s>0$ by integrating $x^{-1+2s}$. For a requested $\kappa>0$ take $0<3s<\kappa$. This implies the population version by the prime number theorem for the fixed unit class. For S2 and selected S1, choose a prime satisfying the requested rectangle by [exists_entireL_quadTwist_ne_zero, lines 197–204](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L197-L204) and then keep it fixed.

A negative real twisted residue would make direct all-height inference at one given $p$ unsafe. For any multiple $Q$ of 18480, the class $Q/2-1$ is a unit and is 7 modulo 8. Given a proposed untwisted zero $\rho$ to the right of $1/2$, choose $1/2<\beta<\Re\rho$ and a fresh prime $p$ by the same rectangle theorem at height $|\Im\rho|$. Use (2) for that prime. The polar residue at every real site above $\beta$ is nonnegative since no twist intervenes there and the untwisted orders are nonnegative in the strip. Outside the strip the regularized functions have no such poles. [IsPolar.landau, lines 92–97](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Lib/Analytic/Landau/PolarLandau.lean#L92-L97) forces the residue at $\rho$ to vanish, contradicting the strictly positive untwisted total order and the absence of the twists at $\rho$.

Apply this argument at $Q=18480d$ for each original allowed $d$. It covers the twists of characters modulo 18480 by $(\cdot/d)$ and the induced untwisted characters. Omitted Euler factors have no zero in $\Re s>0$. Hence every original $d$ has zero-free twists to the right of $1/2$ under these same geometric premises. For the unweighted, inert, split and residual profiles, the absolutely convergent ramp formulas then give $O_d(x^{-1/2})$ after centering. The critical first-moment and energy bounds follow by integration. This is a consequence of the attributed inputs and the arbitrary-modulus argument, with no external terminal theorem used as a premise.
