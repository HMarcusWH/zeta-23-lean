# The cost of the causal dual on the sine probes

The exact dual and the primal have the same exponential growth rate on **each** early derivative. For a dual constrained to the original Fourier space, even with arbitrary coefficients, the first uncancelled trivial zero determines the best residual. Adding finitely many exponentials moves the obstruction to the nearest omitted pole. With a fixed exponential norm budget and unrestricted trial functions, the obstruction moves to the nearest zero whose displacement exceeds the budget.

These are paper estimates. They concern the use of absolute norms in a certificate. No bound on the signed residual pairing at unbounded lengths is assumed or proved.

## 1. Normalization and conclusions

Let $L\to\infty$ be real, $K=\lfloor L/\log L\rfloor$, $\Omega=2\pi K/L$ and $0\le j<\lceil\sqrt L\rceil$. Use unnormalized $L^2(0,L)$ throughout. Functions on this interval are extended by zero. Put
$$
 f=f_j=D^j(D^2-1/4)\sin^{2K}(\pi t/L),\qquad
 F(w)=\frac{w-1/2}{w+1/2}\zeta(1/2+w),\qquad C(w)=-F'(w)/F(w).
$$
Here $D=d/dt$, the Laplace transform uses $e^{-wt}$, $U$ is causal convolution with multiplier $F$, and $B=[X,U]$ with $X$ multiplication by $t$. Thus $B$ has multiplier $-F'$. On the interval write
$$
 Uh=f,\qquad UY=Bf,\qquad r(V)=Bf-UV.
$$
With $Jv(t)=v(L-t)$ the original adjoint trial is $y=(-1)^j JV$. Indeed the causal kernels are real, $JUJ=U^*$, $JBJ=B^*$ and $Jf=(-1)^j f$. Consequently $\|B^*f-U^*y\|=\|r(V)\|$ and $\langle y,f\rangle=\langle V,f\rangle$. No derivative sign is introduced into the adjoint cost.

Use the transform identity of [Orders §2](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/jet/Orders.md),
$$
 \Psi(w)=\widehat f(w)=(1-e^{-wL})a_j(w),\qquad
 a_j(w)=\frac{M w^j(w^2-1/4)}
 {w\prod_{k=1}^K(w^2+(2\pi k/L)^2)},\qquad M=(2K)!(\pi/L)^{2K}.
 \tag{1}
$$
Write $p=\rho-1/2$ for a centered nontrivial zero, $m_p$ for its multiplicity and $\Delta=\sup_p\Re p$. Define
$$
 E_j=\max_{\Re p>0} e^{L\Re p}|a_j(p)|
$$
with empty maximum zero. All asymptotics below are uniform in the indicated $j$.

* **Exact solutions.** Each of $\|h\|,\|Y\|$ is between $e^{-O(\log^2 L)}(\|f\|+E_j)$ and $e^{O(\log^2 L)}(\|f\|+E_j)$. Both logarithms divided by $L$ tend to $\Delta$. Under RH, $h=F(0)^{-1}f+O_{L^2}(\Omega\|f\|)$ and $Y=C(0)f+O_{L^2}(\Omega\|f\|)$. Even a subexponential upper for one of the two norms at one such index per unbounded sequence of lengths would imply RH.
* **Fourier trials.** Let $\mathcal T_K$ be the full complex span of $e^{2\pi i k t/L}$, $|k|\le K$, on $[0,L]$. Write $e_\lambda(t)=e^{\lambda t}$ for $t\ge0$, zero otherwise, and use the half-line operator for the constant in
$$
 \inf_{V\in\mathcal T_K}\|r(V)\|
 =(1+o(1))\|Ue_{-5/2}\|_{L^2(0,\infty)}\,|a_j(-5/2)|.
 \tag{2}
$$
  In particular the infimum is $\exp(-2K\log\log L+O(K))$. Charging an a priori $e^{cL}$ inverse loss for any fixed $c>0$ against this residual cannot give a subexponential error. The asymptotic is unchanged if one jointly allows a larger Fourier cutoff $o(L)$ and arbitrary piecewise polynomials of fixed degree on any partition whose shortest cell tends to infinity. This includes $o(L)$ equal cells.
* **Unrestricted trials.** For fixed $\alpha\ge0$ put
$$
 d_\alpha(L,j)=\inf_{\|V\|\le L e^{\alpha L}\|f\|}\|r(V)\|,\qquad
 R_\alpha=\min_{\Re p>\alpha}|p|.
$$
  With no such zero, $d_\alpha=0$ eventually. Otherwise
$$
 \begin{split}
 d_\alpha(L,j)&\asymp_\alpha
    \max_{\Re p>\alpha,\ |p|=R_\alpha}|a_j(p)|,\\
 \log d_\alpha(L,j)&=-2K\log\log L+
       2K\log\!\left(\frac{2\pi}{e R_\alpha}\right)+o(K).
 \end{split}                                                     \tag{3}
$$
  This is a fixed-spectrum asymptotic. The constants may depend on the indicated finite set of zeros. The lower bound persists for any budget $\exp(\alpha L+o(L))$.

## 2. Causal kernels and a short differential trial

Use $Q(t)=\mathbf1_{t\ge0}e^{-t/2}\{e^t\}$. By the floor integral for zeta, as in [Prediction §2](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/local/proofs/Prediction.md),
$$
 F(w)=1+(1/2-w)\widehat Q(w),\quad
 U=I+(1/2-D)Q*,\qquad B=(1/2-D)(tQ)*+Q*.
 \tag{4}
$$
The integral continues to $\Re w>-1/2$. The kernels are locally finite signed measures. The identity atom makes $U$ invertible on every bounded interval. For instance, on $\Re w=1$ the multiplier and inverse are absolutely convergent causal convolutions after weighting by $e^{-t}$. This follows from the Dirichlet series and reciprocal series at $\Re(1/2+w)=3/2$, and the rational prefactor and its inverse. Restriction gives both inverse identities by causality.

The weight $\Omega$ controls derivatives in $L^2$ on the interval by orthogonality of modes. The order of vanishing of $f$ at both ends is $q=2K-j-2$. Thus the weak derivatives of its **zero extension** through order $q$ have the same bounds,
$$
 \|D^k f\|\le \Omega^k\|f\|\quad(0\le k\le q),\qquad
 e^{-O(K)}\le \|f\|\le 5\sqrt L .
 \tag{5}
$$
For the lower bound the coefficient at frequency $2\pi/L$ has magnitude at least $2^{-2K}(2\pi/L)^j/4$, by the binomial theorem. Here $j\log L=o(K)$. For the upper use the absolute coefficient sum one of the sine power and $\Omega<1$ eventually.

A trial requiring no list of zeros is $V_N=P_N(D)f$ with $0\le N<q$, where $P_N$ is the degree-$N$ Taylor polynomial of $C$ at zero. $C$ is regular on $|w|\le1/4$ since the nontrivial ordinates exceed four in absolute value. Its Taylor coefficients are $O(4^k)$. For every real $t$,
$$
 |-F'(it)-F(it)P_N(it)|\ll (8|t|)^{N+1}.
$$
For $|t|\le1/8$ use the Taylor remainder. Otherwise use $|F(it)|+|F'(it)|\ll 1+|t|$ from (4). In the polynomial bound factor out $(8|t|)^N$ and sum $2^{-k}$ for $k\le N$. Plancherel on the line, followed by restriction, gives
$$
 \|V_N\|\ll\|f\|,\qquad \|r(V_N)\|\ll (8\Omega)^{N+1}\|f\|.
 \tag{6}
$$
Taking $N=q-1$ reaches the leading logarithmic order of (2). The whole-line multiplier argument here uses no inverse on the imaginary axis.

We record two more elementary bounds. For every $H\ge 1$, eventually
$$
 |a_j(w)|\le 2M |w|^{j+1-2K}(1-\Omega^2/H^2)^{-K}\qquad(|w|\ge H).
 \tag{7}
$$
At any fixed $w$ with $|w|\ge2$,
$$
 \log|a_j(w)|=-2K\log\log L+2K\log(2\pi/(e|w|))+o(K).
 \tag{8}
$$
These follow directly from the product, $\log M=2K\log(2\pi K/(eL))+O(\log K)$ and $K\Omega^2=o(K)$. In particular $E_j$ is a maximum if there are right zeros. For $\Delta>0$, (7) and a fixed right zero arbitrarily close in displacement to the supremum give $L^{-1}\log E_j\to\Delta$.

## 3. Periodic response and the missing exponentials

Here we use the zeta functional equation and the order-one Hadamard product. In addition to the nontrivial sites include the trivial zeros $\lambda=-2n-1/2$, $n\ge1$, of multiplicity one. Denote the union by $\mathcal S$ and use $m_\lambda$ for multiplicities. We have
$$
 C(w)=C(0)+\left(\frac1{w+1/2}-2\right)
       -\sum_{\lambda\in\mathcal S} m_\lambda
            \left(\frac1{w-\lambda}+\frac1\lambda\right).
 \tag{9}
$$
Indeed $F$ has a simple pole at $-1/2$, the pole of zeta at $1/2$ in the $w$ coordinate is cancelled, and $(w+1/2)F(w)$ is entire of order one with exactly the listed zeros. Use the genus-one product and subtract the value at zero. The sum converges locally normally off the poles by $\sum m_\lambda/|\lambda|^2<\infty$, from the usual zero count and the trivial sequence.

Write $f(t)=\sum_{|k|\le K}b_k e^{i\omega_k t}$ on $[0,L]$, $\omega_k=2\pi k/L$. Put
$$
 V_{\rm per}(t)=\sum b_k C(i\omega_k)e^{i\omega_k t},\qquad
 \phi_\lambda=U e_\lambda.
$$
We have $\|V_{\rm per}\|\ll\|f\|$ since $C$ is analytic near zero. We claim the exact causal solution satisfies, on $[0,L]$,
$$
 Y=V_{\rm per}-\sum_{\lambda\in\mathcal S}m_\lambda a_j(\lambda)e_\lambda .
 \tag{10}
$$
To verify this, a factor $1/(w-\lambda)$ in (9) gives the causal response
$$
 \int_0^t e^{\lambda(t-s)}f(s)\,ds=T_\lambda(t)-e^{\lambda t}T_\lambda(0),
 \qquad T_\lambda(t)=\sum_k\frac{b_k e^{i\omega_k t}}{i\omega_k-\lambda}.
$$
Direct integration gives $\Psi(w)=(1-e^{-wL})\sum b_k/(w-i\omega_k)$, so $T_\lambda(0)=-a_j(\lambda)$ by a rational identity, including resonances where $e^{\lambda L}=1$. The pole at $-1/2$ gives no exponential because $a_j(-1/2)=0$. This cancellation is the reason for the index $-5/2$ in (2). For termwise inversion on $\Re w=1$, the summands in parentheses in (9) are bounded by $2|w|/|\lambda|$. For $|\lambda|>2|w|$ use $2|w|/|\lambda|^2$ instead. The zero count gives a polynomial majorant for the absolute sum. Multiplication by $\Psi(w)$ gives integrable decay for the orders in question. Inverting and restricting therefore proves (10).

For $t\ge0$ almost everywhere, (4) gives
$$
 \phi_\lambda(t)=-Q(t)+e^{\lambda t}
      \left(1+(1/2-\lambda)\int_0^t e^{-\lambda v}Q(v)\,dv\right).
 \tag{11}
$$
For a nontrivial site $p$ use $F(p)=0$ to replace the second term by
$(p-1/2)\int_0^\infty e^{-p v}Q(t+v)\,dv$.
Thus every fixed such $\phi_p$ is $O_p(e^{-t/2})$. This decay holds for each trivial site too, directly by (11) and $\lambda\le-5/2$. The uniform bound
$$
 \|\phi_\lambda\|_{L^2(0,L)}\ll\sqrt L(1+|\lambda|)
 \tag{12}
$$
uses the tail expression for $\Re p\ge0$ and the original expression for $\Re\lambda<0$. There is no uniform separation assumption from either edge of the critical strip.

For any finite set $\mathcal A\subset\mathcal S$ take
$$
 V_{\mathcal A}=V_{\rm per}-\sum_{\lambda\in\mathcal A}m_\lambda a_j(\lambda)e_\lambda,\qquad
 r(V_{\mathcal A})=-\sum_{\lambda\notin\mathcal A}m_\lambda a_j(\lambda)\phi_\lambda .
 \tag{13}
$$
The sums over omitted sites use only $\mathcal S$. If they all have $|\lambda|\ge H\ge2$, then (7), (12) and the inverse-square sum give
$$
 \|r(V_{\mathcal A})\|\ll
 \sqrt L\,M H^{j+4-2K}(1-\Omega^2/H^2)^{-K}.
 \tag{14}
$$
The correction requires the selected locations and multiplicities. A verification of reality up to a height alone does not supply their numerical values.

## 4. Best approximation in a fixed enrichment of the Fourier space

Fix $\mathcal A$ independently of $L$, let $R$ be the least modulus of any omitted site and let $\mathcal P$ consist of all omitted sites of that modulus. Put $\mathcal E_{\mathcal A}=\operatorname{span}\{e_\lambda:\lambda\in\mathcal A\}$ restricted to $[0,L]$. On the half-line define $\mathcal H_{\mathcal A}=\operatorname{span}\{\phi_\lambda:\lambda\in\mathcal A\}$. Then
$$
 \inf_{V\in\mathcal T_K+\mathcal E_{\mathcal A}}\|r(V)\|=
 (1+o(1))\operatorname{dist}_{L^2(0,\infty)}
 \left(\sum_{\lambda\in\mathcal P}m_\lambda a_j(\lambda)\phi_\lambda,
                        \mathcal H_{\mathcal A}\right).
 \tag{15}
$$
This infimum is comparable, with fixed-set constants, to $b=\max_{\mathcal P}|a_j(\lambda)|$. In particular the empty enrichment proves (2).

First the distance in question is comparable to $b$. The finite family of $\phi$ on $\mathcal A\cup\mathcal P$ is independent even after restriction to a fixed nonempty interval $[0,l]$. Apply the inverse of $U$ there and use independence of distinct exponentials. Its Gram matrices on $[0,L]$ tend to the positive definite half-line matrix by (11). The corresponding finite-interval distances differ from the displayed distance by $o(b)$, by the finite Gram formula. Terms beyond the first omitted modulus in (13) cost $o(b)$ by (14) with any fixed $H$ strictly between $R$ and the next larger modulus, using (8).

It remains to show that optimizing over all remaining Fourier coefficients saves only $o(b)$. For $v=\sum c_k e^{i\omega_k t}$ in $\mathcal T_K$ we have
$$
 \sum_k|c_k|\le\sqrt{(2K+1)/L}\,\|v\|,\qquad
 Uv(t)=\sum_k c_k F(i\omega_k)e^{i\omega_k t}
            +O(e^{-t/2}\sqrt\Omega\,\|v\|).
$$
For the second formula use (11) at $\lambda=i\omega_k$, completing the integral to infinity. Since $F(0)\ne0$, orthogonality and the small error give
$$
 \|Uv\|\gg\|v\|,\qquad \|Uv\|_\infty\ll\sqrt\Omega\,\|v\|.
$$
Every member of the fixed span of the $\phi$ above has $L^1(0,L)$ norm bounded by a constant times its $L^2(0,L)$ norm, by (11) and the uniform lower Gram bound. Its inner product with $Uv$ is therefore at most $O_{\mathcal A}(\sqrt\Omega)$ times the product of their norms. For any vector $z$ of the fixed span, completing the square gives $\|z-Uv\|^2\ge(1-O_{\mathcal A}(\Omega))\|z\|^2$. Minimize also over the coefficients in $\mathcal H_{\mathcal A}$ and absorb the $o(b)$ tail. This proves (15).

The argument explains why exact calibration of more coefficients in a fixed trial family cannot change the leading residual rate. A fixed enrichment can improve the factor raised to power $2K$, which is a substantial change on finite instances.

### Adding piecewise polynomials and more modes

The right side of (15) is unchanged to relative $o(1)$ if $\mathcal T_K$ on the left is replaced by the sum of $\mathcal T_{m_0}$, $K\le m_0=o(L)$, and **all** piecewise polynomials of any fixed degree at most $d$ on a partition of $[0,L]$ with minimum cell width $h_{\min}\to\infty$. Jumps are allowed. The partition may be chosen separately for each trial, with the minimum width imposed after taking the union of all its knots. All estimates are uniform given the indicated widths. The exponential enrichment $\mathcal A$ is still fixed.

To prove this, enlarge the Fourier cutoff again to $m=\max(m_0,\lceil L/h_{\min}\rceil)$, so $m=o(L)$. It suffices to prove the lower bound on this larger space since the trial $V_{\mathcal A}$ and the fixed exponential adjustments were already available. Write the knots as $L\theta_a$ on the periodic interval, including zero and omitting the duplicate right endpoint. Their circular distances are at least $1/m$. For $v$ in the sum of the Fourier and piecewise polynomial spaces alone let $v'_{\rm int}$ denote the ordinary derivative on the open cells. We claim
$$
 \|v'_{\rm int}\|\ll_d (m/L)\|v\|,\qquad
 \sum_a |[v]_a|^2\ll_d(m/L)\|v\|^2,\qquad
 \|v\|_\infty\ll_d\sqrt{m/L}\,\|v\|,                                \tag{15a}
$$
where jumps use right minus left limits and the jump at zero compares the two endpoints.

Here are the details to control cancellations between polynomial and Fourier coefficients. With Fourier coefficients normalized by $1/L$, integration by parts on each cell gives for $|k|>m$
$$
 v_k=\sum_a e^{-2\pi i k\theta_a}\sum_{s=1}^{d+1}b_{as}(m/k)^s,\qquad
 b_{as}=\frac{L^{s-1}[v^{(s-1)}]_a}{(2\pi i m)^s}.
$$
The Fourier part has no jumps and no high coefficients. For any integer $n\ge m$ and any coefficients $z_a$ one has
$$
 \sum_{|k|\le 2n}\Big|\sum_a e^{-2\pi i k\theta_a}z_a\Big|^2
       \ll n\sum_a |z_a|^2.
 \tag{15b}
$$
Indeed insert a nonnegative smooth compactly supported weight $W(k/n)$ at least one on that range. The kernel $\sum_k W(k/n)e^{2\pi i kx}$ is bounded by $C_W n(1+n\,{\rm dist}(x,\mathbb Z))^{-2}$ by the trivial estimate and two finite differences. Spacing bounds its absolute row sums by $O(n)$.

In the reverse direction
$$
 \sum_{|k|>m}|v_k|^2\gg_d m\sum_{a,s}|b_{as}|^2 .
 \tag{15c}
$$
Take $n=A m$ for a sufficiently large fixed integer $A$ depending only on $d$ and a fixed nonnegative smooth weight $W\le1$ supported in $(1,2)$, positive on a subinterval. Expand $\sum W(k/n)|v_k|^2$ in $c_{as}=A^{-s} b_{as}$. Divided by $n$, each diagonal block in the knot index tends to the strictly positive definite Gram matrix $(\int W(x)x^{-s-t}\,dx)_{s,t=1}^{d+1}$ by Riemann sums and linear independence. Each off-diagonal block has norm at most
$C_d(1+n\,{\rm dist}(\theta_a-\theta_b,\mathbb Z))^{-2}$
by the same finite differences for $W(x)x^{-s-t}$. The sum of those norms in a row is $O_d(A^{-2})$ by spacing. Choose $A$ so this costs less than half the limiting diagonal floor, and take sufficiently large $L$. This proves (15c) since $A$ is fixed.

Parseval now gives the jump estimate in (15a) using $s=1$. The Fourier coefficients of $v'_{\rm int}$ equal
$$
 (2\pi i k/L)v_k-(2\pi i m/L)\sum_a e^{-2\pi i k\theta_a}b_{a1}.
$$
For $|k|\le m$ use (15b) and (15c). For $|k|>m$ the term with $s=1$ cancels. On $n<|k|\le2n$, $n=2^l m$, the squared coefficient sum of the remaining terms is bounded by
$$
 C_d(m/L)^2\, n(m/n)^2\sum_{a,s}|b_{as}|^2
$$
by (15b), using the remaining powers $(m/k)^{s-1}$ with $s\ge2$. Summing over $l\ge0$ and using (15c) proves the derivative estimate. Finally on every cell use an interior subinterval of length $L/m$ containing the desired point in its closure. Averaging the fundamental theorem of calculus there bounds its value by $\sqrt{m/L}\|v\|+\sqrt{L/m}\|v'_{\rm int}\|$. This proves (15a).

It follows that
$$
 \|Uv-F(0)v\|+\|Uv\|_\infty\ll_d\sqrt{m/L}\,\|v\|.                    \tag{15d}
$$
For detail, the derivative of the zero extension consists of $v'_{\rm int}$ and jump masses, using the separate boundary values at the two ends. Their squared coefficients sum to $O_d((m/L)\|v\|^2)$ by (15a). Convolving these masses with $Q$ costs at most a constant times their coefficient two-norm in both $L^2$ and $L^\infty$. Indeed the translates of the envelope $\mathbf1_{t\ge0}e^{-t/2}$ have a Gram matrix with bounded row sums and their pointwise squared sum is bounded by spacing. For $Q*v'_{\rm int}$ use $Q\in L^1\cap L^2$. The remaining term $Q*v-(\int Q)v$ in $L^2$ equals the convolution of the distributional derivative of $v$ against $-\mathbf1_{t\ge0}\int_t^\infty Q(u)du$, with the same bounds since this kernel has the same exponential majorant up to a constant. For $\|Q*v\|_\infty$ use (15a). Substitution into (4) proves (15d).

Thus $\|Uv\|\gg\|v\|$ and the inner products with the fixed span in the proof of (15) are bounded by $O_{\mathcal A,d}(\sqrt{m/L})$ times the product of norms. The same completion of squares finishes the extension. This result imposes no obstruction on narrow cells near the endpoints or on a degree increasing without bound.

## 5. A test at one zero and the exact budget law

We need an estimate for truncating a transformed equation. Write $\widehat V$ for the transform of $V$ extended by zero from $[0,L]$. For $\Re w\ge0$ put
$$
 T_V(w)=-F'(w)\Psi(w)-F(w)\widehat V(w)-\widehat {r(V)}(w).
$$
Then
$$
 |T_V(w)|\ll (1+|w|) e^{-L\Re w}(\|f\|+\|V\|).
 \tag{16}
$$
The analogous estimate holds for $\Psi-F\widehat h$, with $\|h\|$ in place of $\|V\|$. Indeed only the output beyond $L$ enters. For $s\ge0$, the convolutions of $Q,tQ$ against an input $v$ supported on $[0,L]$, evaluated at $L+s$, are bounded by $C(1+s)e^{-s/2}\|v\|$ by Cauchy–Schwarz. These convolutions are continuous and locally absolutely continuous since the kernels have locally bounded variation. Integrate their distributional derivatives by parts on the tail, including the boundary value at $L$. This proves (16) and continues the tail integrals after integration by parts to $\Re w>-1/2$. For any fixed $\Re p>0$ the $k$th derivative of the tail at $p$ has the same bound times $O_{p,k}((1+L)^k)$, by differentiating there.

Suppose $\Re p>\alpha$ and $p$ has multiplicity $m$. Differentiate the definition of $T_V$ exactly $m-1$ times at $p$. The $\widehat V$ term vanishes, and the term from $-F'\Psi$ is $-F^{(m)}(p)\Psi(p)$. The transform of the residual is bounded after differentiation there by $\|t^{m-1}e^{-t\Re p}\|_{L^2(0,\infty)}\|r(V)\|$. Hence
$$
 |F^{(m)}(p)\Psi(p)|\ll_p
 \|r(V)\|+(1+L)^{m-1}e^{-L\Re p}(\|f\|+\|V\|).
 \tag{17}
$$
For any budget $\|V\|\le e^{\alpha L+o(L)}$, the second term is exponentially smaller than $|\Psi(p)|\sim|a_j(p)|$ by (8). This proves the lower half of (3) by taking the finite first obstructing set.

For the upper half, take $\mathcal A$ to contain all sites of modulus at most $R_\alpha$ with $\Re\lambda\le\alpha$. The largest omitted coefficient at the first radius is exactly the one in (3). Equations (13)–(14), keeping the first omitted radius separately, give the desired upper bound. The cost of this trial is at most $O(\|f\|)+e^{\alpha L}\sqrt L\,\exp(-2K\log\log L+O_\alpha(K))$ by (8). This fits the budget by (5). If there is no obstructing site, use (10) itself. By (7) with $H=2$, the whole correction then has norm at most $\sqrt L\,e^{\alpha L}\exp(-2K\log\log L+O(K))$. This completes the proof of (3). Conjugation-invariant choices give real trials.

## 6. The exact norms without a spacing hypothesis

Here we prove the first conclusion of §1, including the comparison to within a factor $\exp(O(\log^2 L))$. The argument uses small contours around clusters. It avoids any bound for the reciprocal derivative at a zero.

### Local reciprocal estimate

Uniformly for $0\le\Re w\le1$, $|\Im w|\le L+1$, at distance at least $L^{-8}$ from the zeros of $F$,
$$
 |1/F(w)|+|C(w)|\le \exp(O(\log^2 L)).
 \tag{18}
$$
To see this use a disk centered at $1+i\Im w$ of radius $7/5$. Equation (4) gives an $O(2+L)$ bound for $F$ there, and its modulus at the center is bounded below by the absolutely convergent reciprocal series and the rational prefactor. Jensen's inequality gives $O(\log L)$ zeros within radius $13/10$. Factor out all zeros within a radius in $[6/5,13/10]$ avoiding boundary zeros, using disk Blaschke factors. The remaining zero-free factor is bounded by the same upper bound by the maximum principle, with modulus bounded below at the center. Harnack's inequality applied to its logarithmic deficit from that upper bound gives a log modulus lower bound $-O(\log L)$ within radius one. Each removed factor is bounded below at $w$ by a constant times $L^{-8}$ from the disk formula. This proves the reciprocal bound. The derivative $F'$ is $O(2+L)$ in the strip by (4), proving (18).

### Upper bound by deformation

For $D_*(w)=1/F(w)$ or $C(w)$, denote by $v$ the corresponding $h$ or $Y$. Invert $D_*(w)\Psi(w)$ on $\Re w=1$ and restrict the result to $[0,L]$. We show
$$
 \|v-D_*(0)f\|\le O(\Omega\|f\|)+\exp(O(\log^2 L))E_j .
 \tag{19}
$$
Choose $\sigma\in[L^{-2},2L^{-2}]$ and $T\in[L,L+1]$ so the left and horizontal edges of the rectangle $[\sigma,1]+i[-T,T]$ are at least $L^{-5}$ from all zeros. The $O(L\log L)$ count through $L+2$ suffices by excluding intervals about the real and imaginary coordinates. Move the integral of $(D_*-D_*(0))\Psi$ over the truncated right edge to the other three edges and the crossed poles.

On the new vertical edge for $|\Im w|\le1$ the multiplier difference is $O(|w|)$ by analyticity. Plancherel for $e^{-\sigma t}Df$ bounds the restricted inverse integral on this piece by $O(e^{\sigma L}\|Df\|)$, using $\widehat{Df}(w)=w\Psi(w)$. For $1\le|\Im w|\le T$, use (7) with $H=1$. Then (18) and $|1-e^{-wL}|\le2$ give at most
$$
 \exp(-2K\log\log L+O(K)+O(\log^2 L))
$$
in restricted norm, even bounding the integration length by $2T$ and including the $\sqrt L$ factor. This is $o(\Omega\|f\|)$ by (5). On the horizontal edges and the original vertical tails, the extra factor $|\Im w|^{j+1-2K}$ at height at least $L$ saves $\exp(-(2+o(1))L)$, which absorbs the inversion cost $e^L$. On the original vertical tails the multipliers are bounded by absolute convergence, and the power integrates with just one additional factor $O(L)$. These pieces too cost $o(\Omega\|f\|)$.

Surround the finitely many enclosed distinct zeros by the union of disks of a common radius between $L^{-7}$ and $2L^{-7}$, chosen to avoid tangencies. All disks lie inside the rectangle. On their oriented boundary (18) holds, including near clusters, and the sum of all boundary lengths is polynomially bounded. Every boundary point is within $2L^{-7}$ of an enclosed $p$. On that small disk $|a'_j/a_j|\ll K+j+1$ by (1) and $|\Im p|>4$, so $|a_j(w)|\le2|a_j(p)|$. For $0\le t\le L$ we therefore have $|e^{wt}\Psi(w)|\ll e^{L\Re p}|a_j(p)|\le E_j$ up to an absolute constant. The residue theorem, integrating on these boundaries with no separation within a cluster, proves (19).

### Lower bound by the same contours

First $\|h\|,\|Y\|\gg\|f\|$. Formula (4) gives
$$
 \|U^*f\|\ll\|f\|,\qquad
 \|Bf-B(0)_{\rm mult} f\|\ll\|Df\|,\qquad B(0)_{\rm mult}=-F'(0)>0.
$$
For the second estimate, convolution by an integrable kernel with finite first absolute moment differs on $f$ from multiplication by its integral by at most that first moment times $\|Df\|$, by the translation estimate on the line. In (4) the differentiated term can act on $f$. Also $-F'(0)=\int_0^\infty(1+t/2)Q(t)\,dt>0$. Pair the two exact equations against $f$ and use (5).

It remains to consider $E_j\ge\|f\|$. For a maximizing $p_*$, estimates (5) and (7) imply $L\Re p_*\to\infty$ with $L\Re p_*\ge 2K\log\log L-O(K)$, and $|p_*|<L/2$ eventually. Indeed for $|p|\ge L/2$ the power in (7) alone saves $e^{-(2+o(1))L}$ against $e^{L/2}$. Hence $p_*$ lies inside the rectangle and $|\Psi(p_*)|\sim|a_j(p_*)|$. Evaluate the primal version of (16) there. Since $F(p_*)=0$, this gives $\|h\|\gg E_j/(1+|p_*|)$.

For the dual, take the component of the disk union containing $p_*$. Its diameter is $O(L^{-6}\log L)$ by the count and the radii. Throughout the component,
$$
 \Psi(w)/\Psi(p_*)=1+o(1).
$$
Indeed use the same logarithmic derivative bound for $a_j$ and the small diameter times $L$ for the exponential factor. Integrate $T_Y/F$ on the oriented boundary of this component. Since $r(Y)=0$, the integrand is $C\Psi-\widehat Y$. Dividing the integral by $2\pi i$ gives $-\sum m_p\Psi(p)$ over that component. Its modulus is at least $|\Psi(p_*)|/2$ by alignment and positivity of the multiplicities. Equations (16) and (18) bound the same modulus above by
$$
 \exp(O(\log^2 L))e^{-L\Re p_*}(\|f\|+\|Y\|).
$$
Since $\|Y\|\gg\|f\|$, this proves the required lower bound. If $E_j<\|f\|$ the initial lower estimates suffice. Equation (19), the rate of $E_j$ from §2 and (5) complete the exact norm proof.

## 7. Consequence for a residual penalty

Consider an upper certificate
$$
 2\Re\langle V,f\rangle+2\|r(V)\|\,H_j,\qquad H_j\ge\|h\|.
$$
If $\Delta>0$ and $\|V\|\le e^{o(L)}$, (17) at any one fixed right zero forces $\|r(V)\|\ge e^{-o(L)}$. Section 6 gives $H_j\ge e^{(\Delta-o(1))L}$. The first term cannot offset this cost. The same conclusion holds for any fixed coefficient growth exponent $\alpha<\Delta$, with an obstructing site of displacement $>\alpha$. Under RH the exact dual gives zero residual with norm $O(\|f\|)$ and polynomial measured cost. Thus a subexponential upper for this displayed certificate with a subexponential-norm trial at even one early index per length along an unbounded sequence would settle RH.

There is also an unconditional statement about the **optimized objective**, allowing arbitrarily large coefficients. Let $\mathcal V$ be any of the trial spaces in §4 and $d_{\mathcal V}=\inf_{V\in\mathcal V}\|r(V)\|$. Put $\beta=\max(\{0\}\cup\{\Re\lambda:\lambda\in\mathcal A\})<1/2$. For any $H_j\ge e^{cL}$ with fixed $c>\beta$,
$$
 \inf_{V\in\mathcal V}
       \big(2\Re\langle V,f\rangle+2H_j\|r(V)\|\big)
       =(2+o(1))H_j d_{\mathcal V}.                                \tag{20}
$$
Indeed, the angle bound of §4 and the fixed lower Gram bound for the $\phi_\lambda$ give, writing $V=v+\sum_{\lambda\in\mathcal A}c_\lambda e_\lambda$,
$$
 \|v\|+\sum |c_\lambda|\ll_{\mathcal A,d} \|UV\|.
$$
Thus $\|V\|\ll_{\mathcal A,d}\sqrt L e^{\beta L}(\|f\|+\|r(V)\|)$ by (4) and (5). By (8) and (15), $d_{\mathcal V}=e^{-o(L)}$. The absolute pairing divided by $H_j\|r(V)\|$ tends uniformly to zero. This proves (20) even if some individual trial pairings are large and negative.

For example consider a direct upper bound without cancellation in the inverse. The inverse transfer factors into the causal shifts with coefficients $\mu(n)/\sqrt n$ at $\log n$ and the kernel $\delta_0+e^{t/2}\mathbf1_{t\ge0}$. The restricted product has variation at most
$$
 \sum_{n\le e^L}\frac{2 e^{(L-\log n)/2}-1}{\sqrt n}
 \le 2(1+L)e^{L/2}.
$$
The weight bound $|\mu(n)|\le1$ alone proves this last display, so $H_j=2(1+L)e^{L/2}\|f\|$ suffices. For every fixed enrichment its exponential rate is strictly greater than $\beta$. The same obstruction applies to the larger baseline $8e^{3L/2}\|f\|$.

These results isolate a choice for the unbounded search. One can permit large coefficients and control the measured pairing, or exploit the sign and direction of the residual itself. The norm estimates do not rule out either possibility. They show exactly what a bounded-coefficient search with an absolute residual charge would have to prove.
