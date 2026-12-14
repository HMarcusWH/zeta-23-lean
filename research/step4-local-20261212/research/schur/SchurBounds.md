# Projected forcing and the cost of the inverse on the original detector

**Paper results on C-Schur.** This note gives a quantitative saving in the upper bound, exhibits its sharpness for a conditional zero configuration, and bounds the number of grid samples where the inverse can cost an extra exponential. The last two assertions have explicit hypotheses about hypothetical off-line zeros. The required independent subexponential upper is open.

## 1. Objects and inputs

Use the original C-Schur report (not included), pp. 2–5, and [Continuation, chapters Schur and Ties](../../advances/study/continuation/Schur.md). The exact pairing uses centered zeros $w=\rho-1/2$ with multiplicities $m_w$, $\Theta=\sup_w|\Re w|$, $S=\sum_w m_w/|w|^2<\infty$ and $d_0=\inf|w|>0$. Write $F_v(w)=\int_0^L v(t)e^{-wt}\,dt$. For real tests of the same parity $\sigma=\pm1$ the form is
$$
 W(v,h)=\sum_w m_w F_v(w)F_h(-w),\qquad F_v(-w)=\sigma e^{wL}F_v(w).
$$
Take $N=\lceil L^4\rceil$, original padded physical **unit** $p_\sigma$, unshifted compression $A$ and centered isometry $J$ from degree $K-1$. Put $P=J^*(A+\eta I)J$, $F=J^*(A+\eta I)p_\sigma$. The full signed loss and its positive part are
$$
 \mathcal L_\sigma=-Q_\sigma-\eta+F^*P^{-1}F,\qquad
 Q_\sigma=\langle p_\sigma,Ap_\sigma\rangle,\qquad Z_\sigma=[\mathcal L_\sigma]_+ . \tag{1}
$$
This is completion of the square with the physical adjoint and **full** forcing. Put $D=e^{\beta L}$ and $g=D/(12(N-1))$. An admissible shift has $D/3<\eta<D/2$, both predecessor forms bounded below by $g$ after shifting, and a depth of at least $\eta+g$ by degree $K$. At $K=3$ there is no predecessor term.

We use either fixed $0<\beta<\Theta$, or the exact cubic-root scan $L=n^{1/3}$, $D=12(N-1)$, $g=1$, first successful shift $4(N-1)+1+2i$ for $0\le i<\lceil cL/\log L\rceil$, $3\le K\le\lceil cL/\log L\rceil$ for fixed $c>0$. Set $Z_\sigma=0$ on an empty scan. We use the counting theorem of Continuation, Schur §§2–3. For $\Theta>0$ these selectors have $K=o(L/\log L)$, uniformly including the variable grid depth. If the supremum is attained, $K=O(1)$. The grid scan succeeds at every sufficiently large node under positive displacement and is empty under RH. Nothing here changes the selector or uses the old arithmetic upper.

## 2. A smaller source upper before estimating the inverse

Let $r_+=13$, $r_-=11$, $x=K/L$, and
$$
 M(L)=\min\left(e^{\Theta L},e^{L/2-L\nu(L^2)}\right),\qquad
 \nu(t)=\frac{1}{55.241(\log t)^{2/3}(\log\log t)^{1/3}} .
$$
For each of the selector regimes above and positive displacement, uniformly over the permitted shifts and cutoffs,
$$
 \boxed{Z_\sigma\ll M(L)+g^{-1}x^{r_\sigma}M(L)^2.} \tag{2}
$$
In particular the grid upper is $o(M(L)^2/(\log L)^{r_\sigma})$. With an attained edge one gets $O(M(L)^2/L^{r_\sigma})$ on the grid. At fixed $\beta$ the corresponding second terms acquire the factor $12(N-1)e^{-\beta L}$. One may use $M=e^{\Theta L}$ throughout to avoid the auxiliary zero-free-region estimate.

**Proof.** Write $d=0$ for even and $1$ for odd, and $s=6-d$. The physical predecessor modes have frequencies $2\pi j/L$ with $|j|\le K-1$. For a real unit $v$ and $h=2\pi(K-1)/L$ the small-band expansion in Ties §1 gives
$$
 F_v(w)=(1-e^{-wL})A_v(w),\qquad
 |A_v(w)|\ll x^{s+1/2}(1+|w|)^{1-s}. \tag{3}
$$
Indeed expand each resolvent in $h/w$, use the vanishings of the endpoint jets of orders 0, 1, 2 and the prescribed parity, then remove the moment of order $s-2$ with the transform condition at $1/2$. This gives the leading multiplier $(1-4w^2)/w^{s+1}$ times a bounded normalized moment. The remaining geometric tails have the same decay times $O(h^2)$, uniformly for $h<\min(d_0,1/2)/2$. The Fourier normalization contributes $\sqrt{(2K-1)/L}$.

Let $k_0=q''-q/4$ be the original kernel, $q$ its even sinc density, $s_0=1/4096$, $c_0=1+s_0$, and $m_0=\|k_0\|_2^2$. The smooth unit $f_\sigma$ has transform
$$
 F_{f_\sigma}(w)=b(w)+\sigma e^{-wL}b(-w),\qquad
 b(w)=\frac{e^{-c_0w}(w^2-1/4)}{\sqrt{2m_0}}
             \prod_{\ell\ge1}\frac{\sinh(a_\ell w)}{a_\ell w},\quad
 a_\ell=\frac{s_0}{\ell(\ell+1)}.
$$
Thus neither sign has an off-line blind spot. The kernel estimate of the original report gives $|b(\pm w)|\ll (1+|w|)^{-2} e^{-c_1\sqrt{|w|}}$. Pair with (3), grouping the two real-part signs before estimating. The cost is $e^{|\Re w|L}$, since the two opposing transform factors are used at $w,-w$. Summing gives
$$
 |W(f_\sigma,v)|\ll x^{s+1/2}M(L).
$$
Here the second choice of $M$ follows by splitting at height $L^2$, using the [zero-free region quoted in the report](https://arxiv.org/abs/2212.06867) below that height and the exponential kernel saving above it. Real and imaginary parts suffice for complex tests. The uniform mixed-source error on p. 3 of the report is $O_B(e^{-BL})$ for each fixed $B>0$. The entire shift term costs at most $\eta$ by isometry. Since $x\ge3/L$ and $\eta\ll e^{(\Theta-\epsilon)L}$ for some fixed $\epsilon>0$ in either regime, both errors are absorbed for all sufficiently large $L$. Hence $\|F\|\ll x^{s+1/2}M(L)$. The same source estimate gives $|Q_\sigma|\ll M(L)$. Apply $\|P^{-1}\|\le1/g$ in (1). The cutoff estimates now give the assertions. This saving has a polynomial or logarithmic scale. Its exponential rate still permits $2\Theta-\beta$.

## 3. Sharpness on real apertures with an attained single leading quartet

For §§3–4 assume $\Theta>0$ is attained by exactly one distinct quartet, with representative $p=\Theta+i\gamma$, $\gamma>0$, multiplicity $m$. No gap is needed in this section. We prove that **one fixed detector phase** has arbitrarily late real-aperture selectors with $K=4$ and
$$
 Z_\sigma\asymp g^{-1} L^{-r_\sigma}e^{2\Theta L} \qquad(0<\beta<\Theta\text{ fixed}). \tag{4}
$$
These are admissible selectors for the uniform test. We do not assert they are generated packets or cubic-root nodes.

Let $D_t=d/dt$, $s_k(t)=\sin^{2k}(\pi t/L)$, and
$$
 v_d=D_t^d(D_t^2-1/4)s_3,\qquad u_d=v_d/\|v_d\|_2,\qquad \sigma=(-1)^d.
$$
These span the degree-three spaces. They have the required boundary jets by order six vanishing, both poles by integration by parts and the required parity. Even cosines have four coefficients and three independent constraints (zeroth and second jets and one pole). Odd sines have three coefficients and two independent constraints (first jet and one pole). Independence follows from the values of $1,y,1/(1/4+y)$ on distinct squared frequencies $y$ in the even case, and of $1,1/(1/4+y)$ after removal of nonzero frequencies in the odd case.

As in Schur (3), integrating the sine-power recurrence gives
$$
 A_{u_d}(w)=
 \frac{6!(\pi/L)^6}{\|v_d\|_2}\, w^{d-7}(w^2-1/4)
 \prod_{\ell=1}^{3}(1+(2\pi\ell)^2/(w^2L^2))^{-1}.
$$
By rescaling $t/L$, $\|v_d\|_2\sim c_d L^{1/2-d}$ with $c_d>0$. Put
$a_d=6!\pi^6 p^{d-7}(p^2-1/4)/c_d$, $b=b(p)$ and $z=e^{i\gamma L}$. Rescale $u_d$ by $L^{r_\sigma/2}$ in the two-column form on $(u_d,p_\sigma)$, then multiply the form by $e^{-\Theta L}$. The shifted matrix tends, up to an entrywise $o(1)$ error, to the oscillating matrix
$$
 4m\sigma \Re\left[z\begin{pmatrix}a_d^2&a_d b\\a_d b&b^2\end{pmatrix}\right]. \tag{5}
$$
Indeed insert both exact transforms into the real pairing. At $p$ the highest exponential factor is $\sigma e^{pL}$, and negation and conjugation supply the factor four and real part. All other terms tend to zero in this normalization by dominated convergence, using (3), the sinc estimate and $S<\infty$. The mixed and direct image errors are still negligible after polynomial scaling. The whole shifted Gram contribution tends to zero under the same scaling.

The determinant in (5) equals $-16m^2(\Im(a_d\bar b))^2$. At least one choice of $d$ makes it strictly negative, since $b\ne0$ and $a_1/a_0$ is a positive real multiple of $p$. Fix this phase. The two degree-three diagonal oscillations have nonreal relative coefficient $-a_1^2/a_0^2$. Thus of the two opposite zeros per period of the chosen oscillation, one has the other oscillation strictly positive. Choose a fixed small neighborhood where the other stays positive and the chosen oscillation changes sign. For each late period continuity of the exact degree-three form and (5) gives an $L$ there with $W(u_d,u_d)=-(2/5)e^{\beta L}$.

At degree four the depth exceeds $D$ throughout these intervals for large $L$. To check this directly, take $(D_t^2-1/4)s_4$ and its second derivative. Both are legal even tests, of norms $O(\sqrt L)$. Their transform amplitudes after multiplication by $L^8$ converge at $p$ to a nonzero constant times $(1,p^2)$. The corresponding $e^{-\Theta L}L^{16}$ normalized form has a strictly negative determinant bounded away from zero by (5)'s computation with $\Im p^2\ne0$. All other sites are negligible as before by the exact sine product. Bounded entries and the variational principle give a bottom at most $-c e^{\Theta L}L^{-17}$.

Set $\eta=(2/5)D+g$ **after** choosing $L$. This meets both strict shift constraints for large $L$ and the predecessor eigenvalue in the chosen phase is exactly $g$. The other phase is safely above the margin. The degree-four depth gives the crossing. The signed loss equals minus the determinant of the actual shifted two-column form divided by the predecessor diagonal $g$. The nonzero limiting scaled determinant now proves (4). In particular the squared forcing cost survives the original direct and mixed terms.

## 4. A sharp upper after counting exceptional cubic-root nodes

Under the same unique-edge hypothesis, **without** a gap, every fixed-width block $[T,T+W]$ contains at most $O_W(1)$ nodes at which either phase violates
$$
 Z_\sigma\ll_W T^2 e^{\Theta L}. \tag{6}
$$
Indeed every successful crossing has $K=3$ or 4 by the degree-four argument. At $K=3$ use (1) directly. At $K=4$ if
$$
 |H_d(L)|\ge L^{-2},\qquad H_d(L)=e^{-\Theta L}L^{r_\sigma}W(u_d,u_d),
$$
then the sign must be positive by admissibility since the threshold dominates any polynomial shift. The denominator is at least $e^{\Theta L}L^{-r_\sigma-2}$ and (2)'s forcing estimate gives (6). The diagonal asymptotic in (5) holds in $C^1$ on the late tail, since the rational product and rescaled normalization have bounded derivatives converging to zero, and one additional $|w|$ is summable against the squared amplitude bound in (3). Thus $|H_d|<L^{-2}$ can occur only near the simple zeros of the leading oscillation. In a fixed neighborhood of each, $|H_d'|\gtrsim 1$, so the exceptional length there is $O(T^{-2})$. Spacing of the cubic-root nodes is comparable to $T^{-2}$.

**Stronger result with a gap.** Now also assume all other quartets have displacement at most $\Theta-\epsilon$ for some $\epsilon>0$. Then apart from $O(X^{2/5})$ nodes in $[X,2X]$,
$$
 \boxed{Z_\sigma\ll X^9 e^{\Theta L}\quad\text{for both phases.}} \tag{7}
$$
This gives, for either fixed phase and every $W>\pi/\gamma$,
$$
 \liminf_{T\to\infty}\ \max_{T\le n^{1/3}\le T+W}
 \frac{\log(1+Z_\sigma(n^{1/3}))}{n^{1/3}}=\Theta. \tag{8}
$$

To prove (7) replace the threshold $L^{-2}$ by $L^{-9}$. The implication for the loss holds with $X^9$. All other sites and lower exponential terms in $H_d$ now cost $O(e^{-\epsilon' L})$ with some $\epsilon'>0$. The leading term is a cosine with amplitude bounded above and below by positive constants and phase
$$
 \gamma L+\arg(\sigma a_d^2)+\phi(L),\qquad
 \phi(L)=-2\Im\sum_{\ell=1}^3\log(1+(2\pi\ell)^2/(p^2L^2)).
$$
The logarithms use the analytic branch near 1. Thus
$$
 \phi(L)=A L^{-2}+B L^{-4}+O(L^{-6}),\quad
 A=-2\Im(p^{-2})\sum_{\ell=1}^3(2\pi\ell)^2,\quad
 B=\Im(p^{-4})\sum_{\ell=1}^3(2\pi\ell)^4.
$$
Here $B\ne0$ since $\gamma>\Theta>0$, using the low-zero verification cited in the project (only height one is needed). Write $y_l=(\pi/2+\pi l-\arg(\sigma a_d^2))/\gamma$. Let $t(y)$ be the large real solution of $t+\phi(t)/\gamma=y$, which exists uniquely there by monotonicity. The exceptional nodes must have $|n^{1/3}-t(y_l)|\ll X^{-9}$, hence
$$
 |n-U(l)|\ll X^{-7},\qquad
 U(l)=t(y_l)^3=y_l^3-3A/\gamma-(3B/\gamma)y_l^{-2}+O(y_l^{-3}). \tag{9}
$$
The error can be differentiated termwise since the change of variable $1/y=(1/t)/(1+\phi(t)/(\gamma t))$ is analytic and tangent to the identity at zero. Thus $|U^{(4)}|\asymp X^{-6}$ with constant sign on this range. Each $l$ allows at most one integer $n$.

If five distinct indices $l_0,\dots,l_4$ of the same phase lie in a block of length $H=\lambda X^{3/5}$, take their fourth divided difference. Applied to $U$ its absolute value is $\asymp X^{-6}$ by the mean value theorem. Replacing the values by the corresponding integers changes it by $O(X^{-7})$, since each denominator is a product of four nonzero integers. The resulting rational is nonzero and its denominator divides $\prod_{i<j}|l_i-l_j|\le H^{10}$. Its absolute value is at least $\lambda^{-10}X^{-6}$, a contradiction for sufficiently small fixed $\lambda$. There are $O(X^{2/5})$ blocks, proving (7). No Diophantine property of a zero ordinate was assumed.

Finally the exceptional count leaves intervals of any fixed width entirely free of exceptions at arbitrarily large heights. This proves the upper direction in (8). For the lower direction, the direct detector energy in (5) has a cosine with nonzero amplitude, times $e^{\Theta L}$, up to a uniform $o(e^{\Theta L})$. Every interval longer than a half-period contains a negative portion with fixed margin depending on $W$. The dense grid and (1) give the lower bound. This proves (8).

**Boundary.** Equation (8) establishes an exact growth rate conditional on the specified zero configuration. It does not show $\Theta=0$. In particular the hypothetical resonant loss in (4) applies to the uniform real-aperture target and cannot be transferred to the discrete scan by rounding the aperture.

## Source ledger

The formal anchors at the 12 December revision are [OriginalDetectorSchurLoss](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/OriginalDetectorSchurLoss.lean#L28-L194), [IsometricDetectorSchur](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/IsometricDetectorSchur.lean#L67-L98), [CanonicalPhysicalTrialRealization](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/CanonicalPhysicalTrialRealization.lean#L339-L417) and [OriginalDetectorActualForcingError](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/OriginalDetectorActualForcingError.lean#L81-L124). The C-Schur report used the earlier December research pin. This note uses the paper formulas explicitly displayed here and the earlier image, counting and kernel estimates. No Lean compilation or equivalence of entire source revisions is claimed.
