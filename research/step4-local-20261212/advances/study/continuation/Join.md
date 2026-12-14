# Putting the eleven paths together

**An arithmetic proof conditional on the specified source estimates, and a sparser sufficient condition**

This chapter gives the implications across the notes. All references to the arithmetic source mean [PR #333 at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101). The [12 December intake](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/verification/step4-pr333/r3-research-intake-20261212) distinguishes prior accepted declarations, candidate modules and outstanding independent checks. The retained geometric input descends from the Alpöge / Claude / Anthropic development via lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207. The deductions below do not assume any RH endpoint.

## 1. Three places where independence matters

Use S34's notation within one fixed admissible rebased datum. Write $D$ for row dimension, $c$ for column dimension, $T$ for the number of translates, $n$ for the rank of the prefix and $k=D-n$. Write $\ell=\log b$ for the scale, $B=fa\ell^3$, $L=\ell B$, and $\mathcal R=m\cdot\mathrm{remainder}$. Here $b$ denotes a geometric scale, distinct from the real part of a zero in S12. The following three groups of estimates are **inputs**.

* On the actual integer datum take $c>0$ and use the Gram deficit, complementary trace, orbital energy, ramifier loss and row mass comparison of I19 §5, in the Petersson metric with the given image identities. One may instead use the actual M42 trace bound of S34 §2. The independent proof would have to establish one of these sets of estimates on the actual source. The compact datum requires its own tests.
* Use the rational scale, ordinary short integral spanning columns, seesaw, good projection and level and unmarked estimates, plus the primitive local arithmetic in M48 §§1–5. In particular these include the root and counting bounds, the integral averaging and weighted transpose, and the lift, chain, jet and restriction estimates. The proof of the product estimate avoids the old packaged marked-type conclusion. It retains these lower-level facts.
* Use trace period generation, fitted twists, the one-determinant inequality, the volume product and the single-lift reciprocal estimate as in S34 §§1–3. The local period calculation in I19 does not give the requisite global crystalline attachment, the norm-controlled global rows, or the common fitted comparison on its own.

The crude $|H|\le b^2x^{99}$ estimate in S34 §6, admissible scale construction, remainder identity, exceptional-set estimate and the analytic facts named in S12, GWIN and S5 are also used explicitly below. This grouping describes a sufficient set of inputs. Their presence as earlier source lemmas does not constitute a fresh audit.

## 2. A single family yields the budget

Here and below the choices and cost bounds are on the same datum at a given rebase.

1. With $v\le19.002/b^4$ in I19 §5, choose threshold $.99 c/D$. The lost dimension is at most $190020D/b^4<10^6D/b^4$. Positive rank follows before division by $D$. This is precisely the spectral inequality used by S34 §2. At tolerance $e=b^{-2}$ it gives $Tc\le2.03D\ell$ and $k\le2D/b^2$. At $e=(b x_1^2)^{-1}$ it gives $Tc\le1.02D\ell$ and $k\le2D/(b x_1^2)$. The first choice suffices for both endpoints and will be used throughout. Fix a positive rational scale and a full basis of the indicated span from the actual columns.
2. On these rows M48 gives a common local clearing matrix at each nonlevel exceptional place and the level charge once. Its total satisfies
$$
 \delta\le TcB\left(\frac{480}{\ell^2}+\frac{2.78}{\ell^3}\right).
$$
Here the tops-to-degree ratio is at most one. Since $\ell\ge4096$, this gives $\delta<0.000059DL$. The clearing argument works for arbitrary lists as well. A positive-rank basis is needed only for the subsequent quotient. In particular the universal assertion has no rank hypothesis on the caller.
3. Extend the fixed basis as in S34 §3, using both embeddings in the determinant product and the same fit. Write $K,H,g$ as there. The stronger reciprocal comparison and the literal aggregate comparison give, respectively,
$$
 n\mathcal R\le (D+n)L+Dg/4+2\delta+k(K-H),\qquad
 J_*=(2D+n)L+2\delta+k(K-H).
$$
By S34 §6, $g/4\le241b$, $k(K-H)\le2.04Db$ and $L\ge b\ell^4$. Since $n\ge(1-2/b^2)D$, division gives
$$
 \boxed{\mathcal R\le2.00012L,\qquad J_*\le3.00012nL.} \tag{1}
$$
Indeed $243.04/4096^4<10^{-9}$ and $2/b^2<10^{-9}$ by $b=\exp\ell$. The less sharp constants in S34 follow with greater slack. The latter price meets the stated scalar budget $n\ell L$. The defect and quotient estimates hold with their separate definitions as in S34. One cannot charge the same two local determinants again in the aggregate.

## 3. From that family to the weighted prime and native conclusions

Return to an allowed prime $d$. For any fixed $\epsilon\in(0,1/100)$ first choose the admissible base scale at $x$ with $\ell=x^\epsilon$ by [M26](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/M26UniformRebase.lean). Put $t=10^6\log x$. The coefficient $A_x=\#\mathrm{tops}/\#\mathrm{thick}\le\ell$ is fixed before $u$ varies. For each rebase $u\in[t,t^2]$, the [exact remainder identity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean) gives, with $F=\varphi(18480)$,
$$
 R_d(x)-R_d(e^u)+A_x R_{d,1}(e^u)
 =\frac{\mathcal R}{ma\,\#\mathrm{thick}}
 \le 2.00012F x^{-1/2+5\epsilon}. \tag{2}
$$
Indeed $L/(ma\,\#\mathrm{thick})= A_x F\ell^4/m$ and $m\ge\sqrt x$. For the relaxed power target choose $\epsilon=\min(\eta/12,1/200)$ and $\sigma=0$. For balanced windows at $s>0$ take $\epsilon=\min(s/12,1/200)$. The full rebase input thus gives the balanced predicate for every sufficiently late window, even with amplitude fixed to $2.00012F$.

For the principal upper alone only the single rebase $u=t^2$ in (2) is needed. By GWIN §4 the second-scale absolute error is at most $e^{-t}$ there. For each $\beta>1/2$, choose $5\epsilon<\beta-1/2$. Absorb $2.00012F$ and $e^{-t}$ using that strict margin. This gives
$$
 R_d(x)\le x^{\beta-1}\quad\text{for all sufficiently large }x.
$$
The threshold depends on the prime and exponent. For $1/2<\beta<1$, integration gives $E_d(Y)\le Y^{3(\beta-1/2)}/(2\beta-1)$ eventually. The allowed-prime count and the fixed-height exceptional-set result give S2 with the required avoidance and S1 in both population and selected forms. This argument uses the classical quadratic selector and bypasses the polar-moment supplier. It does not settle the independent Family 003 proof.

For absolute clarity on the logical consequence, suppose $\rho$ is an untwisted zero with real part $\sigma>1/2$. Fix $b'\in(1/2,\sigma)$ and a height containing $\rho$. Choose an allowed prime avoiding that closed rectangle, including its real axis. The preceding upper gives the energy bound of S12 Theorem 2 at $b'$. This forces $U(\rho)=V_d(\rho)$, contrary to $U(\rho)>0=V_d(\rho)$. In particular the principal character excludes an off-line zeta zero on the right, and reflection excludes one on the left. Thus **on the above inputs** the displacement $a$ is zero. In the zero formula the Weil form becomes a sum of nonnegative squares for every native vector by Schur §1, which yields C1 on its actual quartic slices. In the [native slice proof](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICANativeTerminal/Terminal.lean#L47-L64), apply the two zero-floor lemmas to the critical-line statement just obtained. For each integer $N\ge1$ choose aperture $N+2$ at the original quartic cutoff. Either complete parity satisfies the relaxed $1/N$ bound. In S5 the signed-band and long-field upper bounds at $a=0$, with constants absorbed by first halving the requested tolerance, yield $\mathrm{S5Abs}(1)$ and $\mathrm{S5Contract}(1,0)$. Both maximum-prefix versions work with the same $\theta=0$ for every fixed order. The quadratic version fails even then.

These last implications identify precisely what that retained arithmetic would buy. Using them as evidence for an independent S5, C1, Schur or parity upper would be circular.

## 4. A sparse alternative that does not require the entire family at every rebase

The next deduction is independent of the three geometric inputs in §1. It reduces how often a first-scale estimate is needed if the aim is the weighted contradiction. It does not change the universal statements of S4 or the all-rebase statements of S34.

Fix $s\in(0,1/2)$ and an allowed prime with the real-axis sign condition of S12 at $b'=1/2+s$. Choose **any** integer $p\ge1$ and **any** real $\lambda>1$. For a real $Y$ partition $[Y,Y^\lambda]$ at the powers $j^p$. Include partial first and last cells. Call a nonempty interval of positive length $I_j=[j^p,(j+1)^p]\cap[Y,Y^\lambda]$ and let $w_j$ be its length. Endpoints of measure zero may be assigned either way. Pick any one $x_j$ in each cell. The choices can vary with $Y$.

**Theorem.** The condition $Z_d(b')$ is equivalent to existence of one constant $C$ and arbitrarily large $Y$ admitting such choices with
$$
 \sum_j w_j\, R_d(x_j)_+^2\le C Y^{2\lambda s}. \tag{3}
$$
One may use the left integer power $j^p$ even in the initial partial cell. In particular an arbitrarily high fixed power works. There are $O(Y^{\lambda/p})$ tests. No sampled test requires the unknown centering constant if it is certified by an arithmetic remainder and GWIN as below.

*Proof.* The easy direction follows from (3) of S12 and integration since the ratio of any two positive arguments in a large cell tends uniformly to 1. In the other direction write $\Theta=\Theta_d$ from S12. For $x,y$ in one large cell, $h=|\log(y/x)|\ll_p x^{-1/p}$. The signed expansion (3) in that note, summed with the unit-band bound, gives
$$
 |R_d(y)-R_d(x)|
 \ll_d x^{\Theta-1}\,h(1+\log^2(2/h)) .
$$
For $h=0$ take zero on the right. Indeed each term gains $\ll\min(1,(1+|\gamma|)h)$, so up to $1/h$ one sums $O_d(h\log(n+2)/n)$ and above it $O_d(\log(n+2)/n^2)$. The elementary logarithmic term satisfies the same estimate. This uses the actual supremum of surviving real parts only as a **proof parameter**.

If $\Theta>b'$, choose $b''$ strictly between $\max(b',\Theta-1/p)$ and $\Theta$. Squaring and integrating over the cells gives
$$
 \int_Y^{Y^\lambda}R_d(x)_+^2 dx
 \ll C Y^{2\lambda s}
 +\int_Y^{Y^\lambda}x^{2(\Theta-1-1/p)}(1+\log x)^4\,dx
 \ll Y^{2\lambda(b''-1/2)} .
$$
Theorem 2 of S12 holds for $3/2$ replaced throughout by $\lambda$ and the exponent $3s$ replaced by $2\lambda s$. Its proof only needs $1<c<\lambda$ and $cs'>\lambda s$, obtainable for every $s'>s$. Apply that proof at $b''$ using the sign inherited from $b'$. It contradicts $\Theta>b''$. This argument works even if no rightmost site exists and even when $1/p$ is much less than $\Theta-b'$.

**What an aggregate proof now needs.** At each sample choose any one allowed second time $u_j\in[U(t_j),t_j^2]$ of GWIN, where $t_j=10^6\log x_j$. Suppose a same-family estimate supplies $\mathcal R_j\le J_j/n_j$ with $n_j>0$, $0\le A_{x_j}\le e^{t_j}$ and the exact remainder normalization. It suffices to show
$$
 \sum_j w_j
 \left(\frac{(J_j)_+}{n_j m_j a_j\,\#\mathrm{thick}_j}\right)^2
 \ll Y^{2\lambda s}. \tag{4}
$$
The only other cost is bounded by a constant times $\int_Y^\infty x^{-2\cdot10^6}dx$. Hence (4) gives (3) by the square-of-sum inequality. This permits off-budget cells paid for in the sum and different successful second times. The chosen prime, power, exponent and bound precede every lateness request. Proving (4) on a sufficiently rich prime set, or for the selected primes with the prescribed avoidance at every tolerance, remains an independent task.
