# How far finite-height data can propagate in the local Weil problem

The finite-height result in [Filter §§8–9](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/encabulator/filter/Filter.md) gives positivity through lengths $2\log\log T-\epsilon$ if all zeta sites through height $T$ are real. Here is a sharp limitation on this kind of propagation. It keeps the **actual compact explicit formula** on the shorter interval. Beyond that interval the examples are comparison spectra. Their real atoms have positive weights, which need not be integers. Global agreement with the zeta Euler product is an additional condition.

## 1. Statement

Use $F(z)=\int f(x)e^{izx}dx$, $F^\#(z)=\overline{F(\bar z)}$, $z_\rho=(\rho-1/2)/i$. A spectrum acts by summing $F(z)F^\#(z)$ over its sites with the stated weights. A site has height $|\Re z|$. Write $W$ for the original Weil form, counting multiplicities.

Fix $0<\epsilon<1$ and put $S=2\log\log T$. For each sufficiently large $T$, if the zeta sites through that height are real, then there exists a locally finite discrete spectrum with the following properties.

* It is invariant under negation and conjugation, has positive weights, and lies in $|\Im z|<1/2$. Every site through $T$ is real. It agrees with the **entire actual list, including multiplicities**, up to height $c_\epsilon T/\log\log T$ for some $c_\epsilon>0$.
* It satisfies the Riemann–von Mangoldt count with error $O(\log(2+Y))$ through positive height $Y$, counting weights. The constant is independent of $T$.
* Its distribution agrees with the original explicit formula on $(-S+\epsilon,S-\epsilon)$. This includes all the original prime-power jumps there. The form on smooth tests of length at most $S-\epsilon$ agrees with $W$ and is positive definite.
* It has only $O(S^8)$ nonreal sites, each of weight one and height $2T+O(S^7)$. A smooth unit vector of support length at most $S+\epsilon$ has form value $-(1+o(1))S\log T$.
* For every positive integer $m$ with $L=mS\ge(4+\epsilon)\log T$ the comparison form is negative on the constant Fourier mode of the interval of length $L$. This applies to every cutoff containing that mode.

For example, to preserve the complete actual divisor through a prescribed large height $Y$, it suffices to have verification through $T=Y(\log\log Y)^2$. This changes $2\log\log Y$ by $o(1)$. The premise of the theorem concerns only the one finite height $T$.

## 2. A packet invisible to the shorter tests at leading order

Take $N=\lceil S^8\rceil$, $U=(2\pi/S)\lceil TS/\pi\rceil=2T+O(1/S)$ and $d=1/2-1/\sqrt{\log T}$. Fix a smooth function $0\le\eta\le1/8$ on $[-1,1]$, zero for $|u|\le1/2$ and $1/8$ for $|u|\ge3/4$. For each integer $-N\le j\le N$ put
$$
 t_j=U+2\pi j/S,\qquad d_j=d-\eta(j/N).
$$
Use all four sites $\pm t_j\pm i d_j$, with independent signs, each of weight one. Denote the packet form by $P$.

On physical differences $x$ its smooth kernel is
$$
 K(x)=4\sum_{j=-N}^N \cos(t_jx)\cosh(d_jx).
$$
We claim
$$
 \int_{|x|\le S-\epsilon/2}|K(x)|dx=o(\log T).                 \tag{1}
$$
For $|x|\le S/2$ use $O(NS e^{S/4})=o(\log T)$ after integration. For $S/2\le x\le S-\epsilon/2$ put $q=e^{2\pi i x/S}$. Then $|1-q|\gg_\epsilon S^{-1}$. In the sum with the growing exponential, factor out $e^{dx}$ and write
$$
 e^{-x\eta(u)}=e^{-x/8}+a_x(u).
$$
The second term extends smoothly by zero and has second derivative $O((1+x)^2)$. The constant part of the geometric sum costs $O_\epsilon(S e^{-x/8})$. Twice differencing the compactly supported sequence gives
$$
 \left|\sum_{j\in\mathbb Z} q^j a_x(j/N)\right|
 \le |1-q|^{-2}\sum_j |\Delta^2 a_x(j/N)|
 \ll_\epsilon S^4/N ,
$$
where $\Delta$ is the forward difference in $j$. The decaying exponential costs at most $O(N)$ without cancellation. Hence the integral in this range is $O_\epsilon(S N+ S e^{S/2}(S e^{-S/16}+S^4/N))=o(\log T)$. Evenness proves (1). In particular $|P(g,g)|=o(\log T)\|g\|_2^2$ on every interval of length at most $S-\epsilon/2$, by the autocorrelation bound.

## 3. Subtract the packet and the known low atoms

Put $r=S-\epsilon$ and $I=(-r/2,r/2)$. Use the multiplier of Filter §8.1 with
$$
 \delta=1.6/T,\qquad p=\lfloor\epsilon T/32\rfloor,
 \qquad n=p-\lceil(\log T)^2\rceil,\qquad M=2n+2 .
$$
Thus $s(w)=\sin(w)/w$, $s(w)^{-2p}=\sum_{j\ge0}c_j w^{2j}$ at zero, and
$$
 \Phi(z)=1-s(\delta z)^{2p}\sum_{j=0}^n c_j(\delta z)^{2j}.
$$
For smooth $f$ supported in $I$, write $G=\Phi F$ and let $g$ be its inverse transform. Its support length is at most $b=r+4p\delta\le S-\epsilon/2$. We use the following consequences, giving the dependence on the changed $p$ explicitly.

**1.** For real $t$, $0\le\Phi(t)\le1$, with $\Phi(t)>0$ for $t\ne0$. At $|\Re z|\ge T$, $|\Im z|\le1/2$,
$$
 |1-\Phi(z)|\ll e^{-c(\log T)^2}(T/|\Re z|)^2.
$$
Indeed $\cosh(\delta/2)^{2p}=1+o(1)$ and the exponent of $\pi/3.2$ in Filter (12) is $2(p-n)$.

**2.** With $B=M/b$, $|G(z)|\ll\sqrt b\,e^{-cM}\|g\|_2$ for real $|z|\le B$ and $z=\pm i/2$. This is the Laurent polynomial estimate of Filter §8.3, since $bB/2=M/2$ and all moments of $g$ below $M$ vanish. The same holds for $g_1=i\partial_xg$ and its transform $zG$, with its own norm. In particular
$$
 \|g_1\|_2^2\ge(1-o(1)) B^2\|g\|_2^2.
$$

**3.** The prime operator on the enlarged support has norm at most $(e^{-\epsilon/4}+o(1))\log T$ by the Schur estimate of Filter §9. The gamma multiplier $\mathcal D(t)$ is bounded below globally and is at least $(1-o(1))\log T$ for $|t|\ge B$.

Choose $0<\alpha<1/2$ so that
$$
 (1-\alpha^2)-e^{-\epsilon/4}(1+\alpha^2)>0,
$$
and put $H=\alpha B$. In particular $H\asymp_\epsilon T/\log\log T$. Subtract the verified atoms and the packet to define
$$
 D(f,f)=W(f,f)-\sum_{|\Re z_\rho|\le H}|F(z_\rho)|^2-P(f,f).
$$
The same notation for the sesquilinear form is obtained by polarization. We claim, for some $c_\epsilon>0$ and $f_1=i\partial_x f$,
$$
 \begin{split}
 D(f,f)&\ge c_\epsilon\log T\,\|g\|_2^2,\\
 D(f_1,f_1)-H^2D(f,f)&\ge c_\epsilon\log T\,\|g_1\|_2^2 .
 \end{split}                                                     \tag{2}
$$

For the first inequality compare $D(f,f)$ to $D(g,g)$. On $H<|\Re z_\rho|\le T$ each term only decreases on filtering. At larger heights the difference is $o(1)\|g\|_2^2$, by the reciprocal estimate from item 1, the strip bound $|G(z)|\le\sqrt b\,e^{b/4}\|g\|_2$ and $\sum_{|\Re z_\rho|>T}|\Re z_\rho|^{-2}\ll1$. The packet comparison has the same error, since all its $O(N)$ sites lie beyond $T$. The subtracted low sum for $g$ is $o(1)\|g\|_2^2$ by item 2 and the zero count. The packet cost for $g$ is $o(\log T)\|g\|_2^2$ by (1). The gamma, pole and prime terms therefore give the first estimate.

For the second inequality make the comparison for the difference of the two forms at once. The verified summands left after subtraction acquire the nonnegative weight $z_\rho^2-H^2$. The high-site errors for $f_1$ and $f$ separately are $o(1)(\|g_1\|_2^2+H^2\|g\|_2^2)$ including the packet. For the filtered difference, the gamma integral has weight $(t^2-H^2)\mathcal D(t)$. On $|t|\le B$ its absolute contribution is negligible by item 2 and $|\mathcal D(t)|\ll\log(2+B)$. On $|t|>B$ it gives at least
$$
 (1-o(1))\log T\,(1-\alpha^2)\|g_1\|_2^2 .
$$
The poles and removed atoms are negligible by item 2. The prime and packet costs are at most
$$
 (e^{-\epsilon/4}+o(1))\log T\,(\|g_1\|_2^2+H^2\|g\|_2^2)
 \le(e^{-\epsilon/4}+o(1))(1+\alpha^2)\log T\,\|g_1\|_2^2 .
$$
This proves (2). In these comparisons $D(g,g)$ denotes the same explicit expression on the enlarged support. No positivity outside $I$ has been assumed.

## 4. A discrete real extension retaining a frequency gap

Complete the smooth tests on $I$ in the inner product $D$. For fixed $T$, this norm controls the physical $L^2$ norm. Indeed the mass of $|F|^2/(2\pi)$ on $|t|<1/r$ is at most $\|f\|_2^2/\pi$, and $\Phi$ has a positive minimum away from that interval since it tends to one at real infinity. Use (2). The explicit formula then gives equivalence to the Fourier norm with weight $\log(2+|t|)$, since the non-gamma terms are bounded in physical $L^2$ for fixed $T$, and the gamma multiplier differs from this weight by a bounded function. The inclusion of the completion into physical $L^2$ is compact. This follows by truncating the Fourier integral to a bounded frequency interval, where the restriction from the bounded $I$ is Hilbert–Schmidt. The logarithmic weight bounds the discarded tail.

Let $A$ be the closure of $i\partial_x$ on the smooth core in this Hilbert space. It is symmetric, by moving the multiplier $z$ in the paired formula. The second inequality of (2) gives $\|Af\|_D\ge H\|f\|_D$ and the range $\mathcal M$ of $A$ is closed. We give the extension step to keep the size of the gap explicit.

The contraction $H A^{-1}$ on $\mathcal M$ has block column $(B_0,C_0)^{\mathsf t}$ relative to $\mathcal M\oplus\mathcal M^\perp$. Here $B_0$ is self-adjoint by symmetry, and $C_0^* C_0\le1-B_0^2$. Put $D_0=(1-B_0^2)^{1/2}$. The rule $D_0v\mapsto C_0v$ extends to a contraction $U_0$ into $\mathcal M^\perp$ by continuity and zero on the orthogonal complement. Thus
$$
 Y=\begin{pmatrix}
 B_0&D_0 U_0^*\\ U_0 D_0&-U_0 B_0 U_0^*
 \end{pmatrix}
$$
is a self-adjoint contraction extending $H A^{-1}$. In fact it is the product of $\operatorname{diag}(1,U_0)$, the self-adjoint unitary with rows $(B_0,D_0),(D_0,-B_0)$, and the adjoint of the first factor. Its range contains the dense domain of $A$, so its kernel is zero. Consequently $A_*=H Y^{-1}$ is a self-adjoint extension of $A$ with spectrum outside $(-H,H)$.

It has compact resolvent. Fix a smooth $u$ inside $I$ with $\widehat u(i)=1$. On the core,
$$
 (A_*-i)^{-1} f=v_f+F(i)(A_*-i)^{-1}u,\qquad
 (i\partial_x-i)v_f=f-F(i)u .
$$
The solution with zero value at the left endpoint is compactly supported inside $I$ by the vanishing moment at $i$, and is bounded in $H^1$ by a constant times $\|f\|_2$ by the integral solution. Therefore the right side is compact by the inclusion just proved and the continuous inclusion of $H^1_0(I)$ into the completion.

At a real eigenvalue $t$, each smooth $f$ with $F(t)=0$ is of the form $(i\partial_x-t)v$ for a smooth compact test $v$, again by the moment condition. Hence its scalar product with any eigenvector there vanishes. The eigenvector functional must be a scalar multiple of $F(t)$, and each eigenspace is simple by density. The spectral theorem gives
$$
 D(f,f)=\int |F(t)|^2\,d\nu(t)
$$
with $\nu$ a positive discrete measure supported outside $(-H,H)$. Average it with its reflection to make it even, which preserves the identity since $D$ is reflection invariant. Add back the actual atoms through $H$ and call the resulting real measure $\mu$. Our full spectrum consists of $\mu$ and the packet. Its agreement with the actual divisor through $H/2$ follows from the gap. The compact quadratic identity on $I$ gives the asserted distributional identity on $(-r,r)$ by polarization and approximation of the second input by an interior point mass, as in [Endpoint §3](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/origin/endpoint.md). Indeed every point of $(-r,r)$ is a difference of two interior points. The mass bound below ensures that the real measure defines a distribution.

## 5. Counting weights

For a fixed even nonnegative unit-mass smooth bump $u$ supported in $(-1/100,1/100)$, let $U_1=\widehat u$. Its squared transform $J=U_1^2$ is positive and bounded below on $[-1,1]$ and decreases rapidly in the half-unit strip in absolute value. Test the compact identity with the modulation at any real $y$. Then
$$
 \int J(t-y)\,d\mu(t)
 =\sum_\rho J(z_\rho-y)-\sum_{z\ \mathrm{in\ packet}}J(z-y).
$$
The first sum is $O(\log(2+|y|))$ in absolute value by the Riemann–von Mangoldt unit count. The second is bounded by the same quantity uniformly in $T$. For $|y|\ge T$ use $N=O(\log T)$, and for $|y|<T$ use rapid decay. Thus $\mu([y-1,y+1])\ll\log(2+|y|)$.

Normalize $J$ to have real integral one and integrate this identity in $y$ over $[0,Y]$. Each site $z=t+iv$ with $|v|\le1/2$ contributes
$$
 \int_0^Y J(z-y)\,dy
 =\mathbf1_{0<t\le Y}
  +O\big((1+|t|)^{-3}+(1+|t-Y|)^{-3}\big).
$$
This follows by contour translation for the full-line integral and the uniform decay at the two ends. All three lists have unit counts $O(\log(2+|t|))$, including the packet by its spacing. Thus the weighted count on $(0,Y]$ for the constructed spectrum differs from the original by $O(\log(2+Y))$, as claimed.

The compact identity holds also for smooth inputs whose support reaches the endpoints of a closed interval of length $r$. Contract their supports slightly about the center and use the uniform rapid decay of the transforms on the half-unit strip and the unit counts above. The first estimate of (2) passes to this limit and gives strict positivity for each nonzero input.

## 6. A negative test just beyond the agreement interval

Choose a real even smooth $v$ supported inside $(-\epsilon/4,\epsilon/4)$ of $L^2$ norm one. Write $V=\widehat v$. Use the unit vector
$$
 f(x)=\frac{e^{-iUx}}{\sqrt2}\big(v(x+S/2)-v(x-S/2)\big).
$$
Its length is less than $S+\epsilon$ and
$$
 F(z)F^\#(z)=\big(1-\cos(S(z-U))\big)V(z-U)^2 .
$$
At the positive-height packet sites the first factor equals $1-\cosh(Sd_j)$. For $|j|\le N/2$ we have $d_j=d$. Uniform rapid decay and ordinary Riemann sums give, for either sign,
$$
 \sum_{|j|\le N/2} V(2\pi j/S\pm id)^2
 =\frac{S}{2\pi}\int_{\mathbb R}V(t\pm id)^2dt+o(S)=S+o(S).
$$
The last equality uses contour translation, evenness and Plancherel. The terms with $|j|>N/2$ give $o(S\log T)$ after weighting, by the same decay and $\cosh(Sd_j)\le e^{S/2}$. The negative-height packet is negligible since its distance to $U$ is $\gg T$. As $e^{Sd}\sim\log T$, this proves
$$
 P(f,f)=-(1+o(1))S\log T.
$$

Each individual packet of the physical test is a translate, up to phase, of $e^{-iUx}v(x)$. This shorter test has original Weil value $O_\epsilon(\log T)$ by the unit count and rapid decay. Its contribution from the added nonreal sites is $O_\epsilon(S)$ in absolute value by their spacing. Thus its squared norm on $\mu$ is $O_\epsilon(\log T)$ by the short-interval identity. Translation preserves this norm since $\mu$ is real-supported. By the triangle inequality the full real contribution is $O_\epsilon(\log T)$. This proves the claimed negative value.

## 7. A negative constant mode at unbounded lengths

This time use only the zero Fourier mode, of physical norm one, on the centered interval of length $L$. Its transform and paired product, with the removable values understood, are
$$
 F_L(z)=\frac{2\sin(Lz/2)}{\sqrt L\,z},\qquad
 F_L(z)F_L^\#(z)=\frac{2(1-\cos(Lz))}{L z^2}.
$$
Translation to $[0,L]$ cancels out of the paired product. These series converge absolutely by the weighted unit counts on the real axis and finiteness of the packet. Equivalently one can smooth the indicator, since the transforms of a compact approximate identity are uniformly bounded on the half-unit strip.

The real part of the spectrum has no sites in a fixed neighborhood of zero by the exact low agreement. The actual zeta function has no real zero in the open critical strip by the alternating series, and its zeros are discrete. Hence §5 gives
$$
 0\le \int |F_L(t)|^2\,d\mu(t)
 \le \frac4L\int t^{-2}d\mu(t)\ll L^{-1}
$$
uniformly in $T$. For $L=mS$ the phase $L t_j$ is in $2\pi\mathbb Z$ for every $j$ by the choice of $U$. At each of the four sites $z=\pm t_j\pm i d_j$ the cosine therefore equals $\cosh(Ld_j)$ and
$$
 \Re(z^{-2})=\frac{t_j^2-d_j^2}{(t_j^2+d_j^2)^2}\gg T^{-2}.
$$
Thus every packet summand has negative real part. Even the quartet at $j=0$ contributes at most $-c e^{Ld}/(LT^2)$ once $L\ge(4+\epsilon)\log T$. Indeed the imaginary parts cancel in pairs. Since
$$
 Ld-2\log T\ge (\epsilon/2)\log T-(4+\epsilon)\sqrt{\log T}\longrightarrow+\infty ,
$$
this dominates the whole real contribution. The resulting negative direction belongs in particular to the unrestricted matrix with $K=\lfloor L/4\rfloor$. This calculation concerns the full Fourier space, with no moment or pole constraints imposed on the constant vector. It gives failures at an unbounded arithmetic progression of lengths, without a claim about the intervening lengths.

## 8. A separate obstruction on the actual prime operator

The preceding construction changes the continuation beyond a short interval. There is also a limitation requiring **no** change to the original prime translations. Let $T_b$ be their symmetric sum on the centered interval of length $b$ as in Filter §8.4. For fixed $r<b$ let a bounded real-axis multiplier $\Phi$ tend to one at positive infinity and send tests of length $r$ to the centered interval of length $b$. This includes the filter used here. If $g$ runs over its outputs from arbitrary smooth inputs inside the shorter interval, then
$$
 \|T_r\|\le \sup_{g\ne0}\frac{\langle T_b g,g\rangle}{\|g\|_2^2}\le\|T_b\|.
$$
To prove the first inequality start with a smooth $v$ in the shorter interval. Take $y_j\to\infty$ with $e^{iy_j\log n}\to1$ simultaneously for the finitely many prime powers $n\le e^b$. Such returns follow by taking differences of a convergent subsequence of integer powers in a finite torus. Modulate $v$ by $e^{-iy_jx}$ and filter. After demodulation the outputs converge to $v$ in $L^2$ by dominated convergence on the Fourier side. Each shift gains a phase tending to one, so the quotients tend to the shorter-interval quotient of $v$. Smooth approximation suffices, and taking absolute values of physical inputs shows that the upper Rayleigh supremum of the prime operator is its norm because its shift weights are nonnegative.

For $b-r=o(1)$ and $r\to\infty$, as in Filter §9 with $p=\lfloor T/\log T\rfloor$, the two bounds are both asymptotic to $e^{b/2}$. Thus vanishing moments and the actual image of the high-pass multiplier alone cannot reduce the leading Schur cost. The returning modulations can have large gamma cost. This argument leaves open a joint estimate involving that cost and the signs of the prime translations.

## Scope

The comparison spectrum shows that one cannot continue positivity by combining only a finite verified band, the weighted zero count, symmetry and exact arithmetic data confined to the shorter interval. It does not impose unit weights at all real sites, a global Dirichlet series, or the actual explicit formula at larger supports. The negative witness just beyond the agreement interval uses high modulation. The constant-mode conclusion concerns the larger lengths in §7. Whether exact zeta arithmetic supplies the missing upper remains open.
