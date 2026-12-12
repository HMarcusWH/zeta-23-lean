# From fewer translates and one local test to the prime bound

This is the main arithmetic argument. It uses lower results of the [Alpöge, Claude and Anthropic construction](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) at the [attributed Zeta-23 source](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic). It combines the selected comparison of [OnePrime](OnePrime.md) with a shorter choice of rows. The leading coefficient of the **upper bound on the number of tags times column dimension, divided by row dimension**, drops from $2\log b$ in the [preceding paper](../../research/README.md) to $(1+o(1))\log b$. This is a sufficient budget. It is not a claim about a minimum, proof length in Lean or runtime.

## 1. Statement and retained inputs

Fix a positive multiple $Q$ of 18480 and a prime $d\equiv Q/2-1\bmod Q$. Put $A_Q=1/\varphi(Q)$, $\eta=(\cdot/d)$. Use the actual centered error
$$
 E_Q(x)=\sum_{n\le x,\ n\equiv1\bmod Q}\Lambda(n)(1-\eta(n))(1/n-1/x)
       -A_Q\log x-C_Q,
$$
where $C_Q$ is the real part of [logDerivMean at 1](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/PrimeError.lean#L36-L48). For $0<\epsilon<1/100$ and fixed $Q,d$, the result on the inputs below is
$$
 \boxed{E_Q(x)\le(7+o(1))\varphi(Q)x^{-1/2+4\epsilon}.} \tag{1}
$$
This suffices at every strict exponent. The proof does not use a previous final prime bound, star inequality, long theorem, principal wrapper, RH or GRH as a hypothesis.

Here are the retained results needed at the level where the comparison starts. The first is a statement of the source. The next two are the precise results of the earlier derivations, which themselves use lower arithmetic results. The last is proved in this volume on the named lower inputs.

1. [exists_data](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/DataExist.lean#L54-L60), the count of tops and the exact remainder identity. Write $\ell=\log b=x^\epsilon$, $u=\log x_1=\ell^{1/6}$, $A=\#\mathrm{tops}/\#\mathrm{thick}\le\ell$, $f=\varphi(Q)\#\mathrm{tops}$, $B=fa\ell^3$ and $\mathcal R=m\cdot\mathrm{remainder}$. Here $m\ge\sqrt x$, $a\ge xb$.
2. Sections 2–6 of *Coverage* through (10), and *Rows* of the [earlier proof collection](../../research/README.md). For the actual projected maps on $D>0$ dimensional rows with column dimension $C>0$, denote their range projections by $P_s$. There are positive contractions $H_s\le P_s$ with
$$
  \|\overline H-\xi I\|_{\mathrm{HS}}^2\le17b^{-4}\xi^2 D,\qquad
  \xi=C/D,\qquad \xi\le(1-4b^{-4})^{-1}.
$$
The bar averages over the whole finite tag group. This retains the orbital complement and restricted second moment, the row comparison and the literal projected maps.
3. *Transfer* (1)–(2) from the same collection, for **every** finite list on tags $S$ at its one rational scale. The integral images span the required ranges, with a choice of spanning generators costing at most $H-\mathcal R+100B/\ell^{2/3}$ per log squared norm at every ordinary conjugate, $H=\mathrm{mainHeight}$. The simultaneous index bound is $|S|Cfa\,e^{-2\ell/5}$. Dropping a negative contribution $-2\log d$ is safe. This retains the physical column, local divisibility and seesaw inputs.
4. [OnePrime (6)](OnePrime.md) for the selected independent prefix and its completion. This uses the comparison with supplied row positivity, the period identities and a local test on the prime and embedding selected after the untwisted scalar is fixed. Section 5 there identifies the Galois, Selmer and denominator results furnishing it. The [Ribet chapter](Ribet.md) gives a smaller sufficient input for a part of that selection. No independent proof of those arithmetic foundations is presumed.

## 2. Stop the greedy construction earlier

There is no need to drive the missing fraction down to order $b^{-2}$ to prove (1). Set
$$
 \lambda=\frac{1}{b x_1^2},\qquad \omega=\sqrt{17 b^{-4}/\lambda}.
$$
Thus $\omega=\sqrt{17}\,e^{-3\ell/2+u}$ and $\ell\omega=o(1)$. Suppose the orthogonal complement of the ranges chosen so far has projection $Z$ of rank $q>\lambda D$. Then
$$
 \frac1{|G|}\sum_s\operatorname{tr}(ZP_s)
 \ge \operatorname{tr}(Z\overline H)
 \ge \xi q-\sqrt{17b^{-4}Dq}\,\xi
 \ge(1-\omega)\xi q .
$$
Choose a maximizing tag. Its contribution is strictly positive, so it was unused. The dimension increase is $\operatorname{rank}(ZP_s)$, at least $\operatorname{tr}(ZP_sZ)$ since $ZP_sZ$ is a positive contraction of that rank. Consequently the remaining dimension decreases by a factor at most $1-(1-\omega)\xi$ at each step before stopping. The argument also covers exhaustion of the group, since an unused tag must exist until the goal is met. After at most $\lceil(\ell+2u)/((1-\omega)\xi)\rceil$ steps one has
$$
 \frac{q}{D}\le\lambda,\qquad
 \frac{|S|C}{D}\le\frac{\ell+2u}{1-\omega}+\xi\le\ell+2u+2. \tag{2}
$$
No spectral decomposition of the average or probabilistic list bound is needed. The same proof works with any mean-square error $v\xi^2D$ satisfying $v=o(\lambda)$ for the leading $(1+o(1))\ell$ price, provided $\xi=O(1)$. For the additive margin it suffices to have $v=o(\lambda/\ell^2)$ and $\xi\le1+o(1)$.

Take a basis among the indicated generators on this one list. Its rank $n=D-q$ is positive. Keep the tags, preimages, rational scale, and ordinary and local structure on those very vectors. By the index estimate and Hadamard,
$$
 \delta\le D(\ell+2u+2)fa e^{-2\ell/5},\qquad
 V=n(H-\mathcal R+100 B/\ell^{2/3})
$$
are valid for the simultaneous index and log squared covolume respectively. The old near-spanning condition need not hold for this prefix. In particular one cannot invoke the old long theorem for this argument.

## 3. Complete once and cancel the main height

Complete the chosen prefix by the period generators as in [OnePrime](OnePrime.md), using their common scalar. With $k=r+1-m$, $t=5r$, $X=x^{999}$, $\beta=x^{99}+b^2x_1^2$, formula (6) of that chapter gives
$$
 n\mathcal R \le \frac{100 nB}{\ell^{2/3}}+
 D\{(4+3r/k)B +m(2k+10m+mt)X\}
 +2\delta + q(\beta+4m^2tX-H). \tag{3}
$$
The order of choices matters. The completed basis and all untwisted witnesses are fixed at infinity. The local charges are determined independently of a successful twist. For a nonintegral norm one selects its worst denominator prime by the excess over those charges and one embedding with at least the mean log norm. Only then select the shared twist and use its two integral evaluations.

By the termwise argument of [Lower §1](Lower.md), $H\ge0$ eventually. The source has $m\le2\sqrt{x}$ and $x^5\le r\le3x^5$. Thus $r/k=1+O(x^{-9/2})$, and all the displayed powers of $x$ outside of $\beta$ are negligible compared to $b=\exp(x^\epsilon)$. In particular
$$
 q(\beta+4m^2tX-H)\le(1+o(1))Db,\quad
 D/n=1+o(1),\quad \delta=o(DB).
$$
Since $B\ge xb\ell^3$, division of (3) by $n$ gives $\mathcal R\le(7+o(1))B$. This is a bound for the actual price, for every sufficiently large $x$ on the selected data. The factor $7$ belongs to the geometric estimate before converting to the requested power, and is not an optimized constant.

## 4. Leave the second scale in place

At the fixed moduli $Qd,d$ the classical prime number theorem in progressions with any fixed log power gives $E_Q(e^u),E_1(e^u)=O_{Q,d,K}(u^{1-K})$ for each fixed $K>1$. The last paragraph of [Lower §2](Lower.md) verifies the centering and the exceptional prime. For example the much stronger fixed-modulus input in [GWIN §1](../../advances/study/continuation/GWIN.md) suffices. Choose $K>7+6/\epsilon$. This makes $(1+A)u^{1-K}=o(x^{-1})$. Substitution in the exact identity gives
$$
 E_Q(x)=\frac{\mathcal R}{ma\,\#\mathrm{thick}}+E_Q(x_1)-A E_1(x_1)
 \le(7+o(1))\varphi(Q)A\ell^3/\sqrt x+o(x^{-1}).
$$
This is (1). No uniform progression theorem with growing modulus is being used in this last step. All construction of auxiliary primes before it is accounted for in the retained datum.

For a separate fallback requiring fewer new comparisons, one can retain the original short-family theorem [Data.short_forms](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean#L141-L149) in place of input 3. It gives $\delta\le |S|CB$ and prefix allowance $V=n(H-\mathcal R+\ell B)$. Equations (2)–(3) then give $\mathcal R\le(3+o(1))\ell B$, or $E_Q(x)\le(3+o(1))\varphi(Q)x^{-1/2+5\epsilon}$. This particular fallback borrows the old short proof and must be kept separate from a replacement for it.

## 5. From the upper to critical estimates

Fix $1/2<\beta_0<1$. Choose $4\epsilon<\beta_0-1/2$. For any fixed such $d$, (1) gives eventually $E_Q(x)\le x^{\beta_0-1}$. The finite-height twist selector in [Lower §3](Lower.md) chooses a prime in the specified class before taking any lateness threshold. For the energy conclusion alone all fixed primes qualify. Indeed $\int_Y^{Y^{3/2}} [E_Q(x)]_+^2dx=O_s(Y^{3s})$ for every $s>0$ by taking the upper at $1/2+s$. For a prescribed $\kappa>0$ take $0<s<\min(1/2,\kappa/3)$, keeping $d$ fixed. The fixed-class prime number theorem gives the population statement. This supplies S1 and S2 on the indicated arithmetic inputs.

Here is an explicit analytic conclusion which does not import a terminal theorem. Suppose an untwisted member has a zero $\rho$ to the right of $1/2$. Take $1/2<\beta_0<\Re\rho$ and select $d$ avoiding twisted zeros on $\Re s\ge\beta_0$, $|\Im s|\le|\Im\rho|$. For $\Re s>1$ let
$$
 F(s)=\frac{1}{\varphi(Q)}\sum_{\chi\bmod Q}
       \left(\frac{L'}L(s,\chi\eta)-\frac{L'}L(s,\chi)\right).
$$
It is the Dirichlet series of the weights in §1. The Mellin transform $\int_1^\infty E_Q(x)x^{-s}dx$ equals
$$
 \frac{F(s)}{s(s-1)}-\frac{A_Q}{(s-1)^2}-\frac{C_Q}{s-1}.
$$
At 1 this is regular by the centering, since $F(s)=A_Q/(s-1)+C_Q+A_Q+O(s-1)$. Its residue at a strip site $z$ is the difference of the untwisted and twisted total orders divided by $\varphi(Q)z(1-z)$. At every real site above $\beta_0$ it is therefore positive if a pole occurs. At $\rho$ the residue is nonzero.

On a late half-line the function $x^{\beta_0-1}-E_Q(x)$ is nonnegative. Its Mellin transform there has an abscissa of convergence bounded above (possibly minus infinity), by the elementary growth of the prime sum. If that abscissa exceeded $\beta_0$, the transform would have a real singularity at the abscissa. Indeed, Taylor expansion from a real point immediately to its right has nonnegative coefficients in the leftward direction, and monotone convergence across a regular point would extend the integral past the abscissa. But the only possible singularity there is a simple pole of **negative** residue, impossible for a nonnegative integral approached from the right. Thus the transform is analytic in $\Re s>\beta_0$, contradicting the pole at $\rho$. The finite initial interval changes the transform by an entire function.

Apply this argument first to $Q=18480$ and then, for any original allowed $d$, to $Q=18480d$ with a fresh auxiliary prime. It covers the twists too, since passage to an imprimitive character changes only Euler factors nonvanishing in the open strip. Reflection now puts all contributing sites on the line. In particular the unweighted ramp and both weighted profiles have square-root bounds by their absolutely convergent formulas. The argument establishes the following consequences **with the same arithmetic ancestry**.

* On the original power windows $J_1\le 2C_0 2^{-j}$ and $J_2\le C_0^2 j\log 2$ if $|G(x)|\le C_0\sqrt{x}$ there. One may take $C_0=0.12$ eventually by the mass bound of [Sphere §2](Sphere.md) and the elementary correction to $U$.
* The full central entry $B(L)$ is nonnegative at every aperture by its zero formula, and every canonical Gram matrix is positive semidefinite. In particular all the [shrinking interval tests](Shell.md) hold. They are consequences here, so they cannot be cited as independent sources for the same argument.
* The [discrete bridge and its converse](../../linkup/Deficit.md) give the cofinal deficit estimate. The smooth twisted, inert and split bounds yield the balanced small-power test even with second coefficient zero, by the square-root error at $x_1\ge x^{10^6}$.

None of this produces the separate literal local certificates of every alternative receiver. The unweighted consequences are analytic deductions from the shorter arithmetic route and do not close a path whose defining requirement is absence of that construction.
