# A direct local comparison for every fixed Green order

This chapter links the unweighted Encabulator observations to the [actual S5 field](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Native/S5/Targets.lean). It gives local inequalities without first passing through a zero-free conclusion. It bypasses a frequency cutoff, a uniform twisted Möbius prefix estimate and the discarded-band argument for this target. It also gives an independent proof of the growth rate with the original background infimum. The quadratic prefix target is different.

## 1. Quantitative statement

Fix $j\ge1$. Write $T=\log X$, $A=X/T^2$, $I=[T-2\log T,T]$, $R=\tfrac12\log T$, $I^+=[\inf I-R,\sup I+R]$. The order $j$ is fixed before $X$ grows. Denote the actual longStandard by $D_j(X)$, the unweighted signed ramp by $G$, and the pole-inclusive constant mode by $B$. Then
$$
 \boxed{D_j(X)\ll_j T+\min\left\{
 \int_{I^+}[e^{-v/2}G(e^v)]_+\,dv,\
 \int_{I^+}[-B(v)]_+\,dv
 \right\}.} \tag{1}
$$
In the second integral the negative part is essential. The local interval on the original scale is $[X/T^{5/2}, X\sqrt T]$. No separate observations before or after this interval enter the upper. In addition
$$
 \boxed{\lim_{X\to\infty}\frac{\log(1+D_j(X))}{\log X}=\Delta.} \tag{2}
$$
In particular the criteria in (1) apply even to a sparse sequence of horizons.

## 2. Remove the short divisors without a cancellation estimate

Set $\mathcal L=\partial_t^2-1/4$, $g_1(v)=\mathbf1_{v\ge0}(e^{v/2}-e^{-v/2})$, $g_j=g_1^{*j}$. Its positive branch is a sum of $e^{\pm v/2}$ times polynomials of degree at most $j-1$. Write
$$
 F_j(t)=\sum_{n\le e^t}\frac{\Lambda(n)}{\sqrt n} g_j(t-\log n),\qquad
 S_j(v)=\sum_{k\le e^v}\frac{\log k}{\sqrt k}g_j(v-\log k).
$$
Use $d_j(f)$ for the $L^1(I)$ distance to $\mathcal B_j$, the space of $e^{t/2}P(t)+e^{-t/2}Q(t)$ with both degrees at most $j+1$. This is precisely the real background of the source. It contains every translated positive branch and is translation invariant.

The cutoff is $M=\lfloor A^{1-1/(4j)}\rfloor$. The convolution $\mu*\log=\Lambda$ gives on $I$, **modulo** $\mathcal B_j$,
$$
 \mathrm{longMobius}(j,1/(4j),X,t)
 =F_j(t)-\sum_{m\le M}\frac{\mu(m)}{\sqrt m}S_j(t-\log m).
$$
Indeed, the remaining omitted history $mk\le A$ stays on the positive branch throughout $I$, including equality. There are finitely many terms and the zero at the knot agrees with the branch. This verifies the actual floor and strict lower cutoff.

The sampling bound of [GreenSamplingEM](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Native/S5/GreenSamplingEM.lean) is used as proved on paper for each fixed order in [S5 field §1](../../advances/study/continuation/S5_field.md). Namely $S_j(v)=B_j(v)+O_j((1+v)e^{-p_j v})$ for $v\ge0$, $p_j=2j-1/2$, $B_j\in\mathcal B_j$. One obtains this by applying Euler–Maclaurin through order $2j$ to $(\log y)y^{-1/2}g_j^+(\log(e^v/y))$ on $[1,e^v]$ with the analytic positive branch. Its derivatives at the top through order $2j-2$ vanish because $g_j^+$ has a zero of order $2j-1$. The last boundary term costs $O_j((1+v)e^{-p_j v})$. The integral and lower boundary terms lie in the stated background. Extending the periodic remainder integral to infinity gives another background, with tail bounded by the same error after substituting $y=e^v u$. Indeed its differentiated integrand is bounded by
$$
 C_j(e^{v/2}y^{-2j-1}+e^{-v/2}y^{-2j})(1+\log y)(1+|v-\log y|)^{j-1}.
$$
For each $m\le M$ integrate the sampling error from $v=\log(A/m)$ upwards. The sum of the errors is at most
$$
 C_j T A^{-p_j}\sum_{m\le M}m^{p_j-1/2}
 \ll_j T A^{-p_j}M^{2j}\le C'_j T.
$$
This exact balance explains the otherwise restrictive cutoff $1/(4j)$. The distance to a subspace is 1-Lipschitz. Thus
$$
 |D_j(X)-d_j(F_j)|\ll_j T. \tag{3}
$$

## 3. Two ways to bound the complete field on the same interval

For $t\ge0$,
$$
 F_1(t)=e^{-t/2}G(e^t)+e^{t/2}(t-1-\gamma_E)
       =U(t)+\mathcal B_1+O(e^{-t/2}).
$$
In the last expression membership is modulo a fixed background. The explicit correction is
$$
 U(t)-e^{-t/2}G(e^t)
 =-e^{-t/2}\left(\log(2\pi)-\sum_{l\ge1}
 \frac{e^{-2lt}}{2l(2l+1)}\right)
$$
by the [signed explicit formula](../../linkup/Matrix.md). Here $G(x)=\sum_{n\le x}\Lambda(n)(x/n-1)-x\log x+(1+\gamma_E)x$. For $j>1$, $\mathcal L F_j=F_{j-1}$ since $\mathcal L g_1=\delta_0$. An inverse on $I$ modulo the homogeneous solutions is
$$
 \mathcal K f(t)=-\int_I e^{-|t-v|/2} f(v)\,dv .
$$
It has $L^1$ norm at most 4 as an operator. Solutions of $\mathcal L y\in\mathcal B_{j-1}$ belong to $\mathcal B_j$, by integrating each branch once at resonance. Hence $d_j(F_j)\le4^{j-1}d_1(F_1)$.

For the other comparison the series give $\mathcal L(U+B)=-B/4$ in distributions. Thus $U=-B-\mathcal K B/4$ modulo a homogeneous solution on $I$. It follows that
$$
 d_1(F_1)\le\min\{\|U\|_{L^1(I)},\,2\|B\|_{L^1(I)}\}+O(1).
$$
The sign of the kernel of $\mathcal K$ is negative. The identity follows as well by multiplying the coefficient $1/(1/4-w^2)$ by $w^2-1/4$.

Apply [Theta (1)](Theta.md) at every center $s\in I$. Cut the convolution at the common radius $R$, with error $O(e^{-2T})$ by the same estimate, since $s\le T$. For $U$ its clipped absolute integral is twice the integral of the positive part up to that error. For $B$ it is twice the integral of the negative part plus $C+O(e^{-2T})$. Integrate in $s$. For every $v\in I$ the retained kernel weight is at least $\int_0^1p(u)du>0$ for large $T$, including at either endpoint, because at least one adjacent unit interval is available. The upper weights on $I^+$ are at most one. These two inequalities, the correction formula and (3) prove (1).

## 4. A compact lower test for the actual infimum

Define the absolutely convergent signal
$$
 V_j(t)=-\sum_w\frac{m_w e^{wt}}{(w^2-1/4)^j}.
$$
Then $V_1=U$ and $\mathcal L V_j=V_{j-1}$ for $j>1$. The inverse comparison above, applied to the difference, gives $d_j(F_j-V_j)=O_j(1)$. In particular $|D_j-d_j(V_j)|\ll_j T$, and the direct envelope of $V_j$ proves the upper limit in (2).

Fix a site $w=\delta+i\gamma$ with $\delta>0$, $\gamma>0$. Use the real quotient density $q$ of [Theta §3](Theta.md), whose transform $Q_*$ kills all other sites besides the target and its conjugate. For every fixed derivative order the derivatives of $q$ are bounded by $O(\exp(C|u|-\pi e^{2|u|}))$ with a derivative-dependent $C$. This follows by termwise differentiation of the theta series at positive $u$, evenness, and the first-order equation $-f_1'-wf_1=f$ for each division step. Choose a smooth cutoff $\chi_R$ equal to one on $[-R,R]$, zero outside $[-R-1,R+1]$ with uniformly bounded derivatives of each fixed order. Use the real compact test
$$
 \psi_T=\mathcal L^{j+2}(\chi_R q).
$$
Its sup norm is bounded independently of $T$, and every translate integrated on its support kills the **full** background by integration by parts. Without the cutoff its integral against $V_j(s+u)$ is exactly
$$
 -2\Re\{m_w(w^2-1/4)^2 Q_*(w)e^{ws}\}.
$$
The coefficient is nonzero. The cutoff costs $O_{j,w}(e^{-2T})$ for $s\le T$ by the derivative bounds. There is room for a full period of centers in $I$ after paying $R+1$ at each end, since $2\log T-2(R+1)\to\infty$. Choose $s$ at a cosine extremum there. Testing against any admissible background proves $d_j(V_j)\gg_{j,w} e^{\delta (T-2\log T)}$. The $O_j(T)$ loss in (3) is negligible. Take a lower limit then the supremum over fixed targets. If none exists the numerator is already nonnegative. This proves (2) without a maximum displacement or simplicity hypothesis.

## 5. What follows for the proposed bounds

* On the [arithmetic inputs](Comparison.md), $G(x)=O(\sqrt x)$, hence $D_j(X)=O_j(\log X)$ for **every** fixed $j$, throughout all late horizons. This gives both S5Abs and S5Contract with $\theta=0$ at the level of the paper definitions. That use retains the arithmetic ancestry. Similarly the original physical C-Schur loss is zero there. A positive shift of a positive semidefinite form has a nonnegative Schur complement, so the positive part of its negation vanishes. The depth selector is empty as well.
* If only the proposed Encabulator bound $J_2=O(k)$ is available on $[2^{2k},2^{3k}]$, take $T=(5k/2)\log2$. Cauchy–Schwarz bounds the first integral of (1) by $O(\sqrt{k\log k})$. If only $J_1=O(2^{-k})$ is available there, use $T=2k\log 2+3\log(2k\log 2)$. The entire enlarged interval fits, and $\int_{I^+}[e^{-v/2}G(e^v)]_+\,dv\le e^{(T+R)/2} J_1=O(k^{7/4})$. Either estimate even on a subsequence supplies the actual S5Abs at all fixed orders.
* For the previous fourth-power criterion set $Y=4\log N$, $T=Y+(5/2)\log Y+2$. Then $I^+\subset[Y,Y+3\log Y+\log16]$ eventually. It suffices to check $P_*(4\log l)\le4l^2$ for every integer $N\le l\le\lceil2N Y^{3/4}\rceil$ at arbitrarily late $N$. The chord estimate of [Theta §2](Theta.md) gives $[-B(v)]_+\le12+kv$ on $I^+$, with $k$ the gamma constant in that chapter. Therefore (1) gives $D_j=O_j(T\log T)$ and (2) forces $\Delta=0$. Conversely $\Delta=0$ gives every such sample by the positive series for $B$. Theta §6 shortens the block further when the goal is zero exclusion alone. The local field comparison here already uses a shorter block than $[N,N^{3/2}]$.
* For the ordinary maximum prefix, the rate in [S5 §1](../../advances/study/continuation/S5.md) gives the same subpower conclusion on the arithmetic route. The fixed quadratic sum still has rate $\alpha/2$ even at displacement zero. The current result preserves that obstruction.

Section 2 of the theta chapter guarantees an individual sample inside the last short block. The independent all-sample upper, or either of the independent positive-part estimates in (1), remains unsupplied.
