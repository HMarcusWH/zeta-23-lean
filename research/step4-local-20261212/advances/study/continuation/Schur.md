# Low cutoffs, both parities, and the original signed Schur loss

**Paper results.** For the canonical source the two parity spectra count off-line zero quadruples in a precise asymptotic sense. The cutoff can be as small as any positive constant times \(L/\log L\). This gives a uniform restriction on the cutoff of every admissible selector below the zero frontier. A second argument strengthens the discrete signed-loss test to a test on arbitrarily sparse families of relative intervals. Neither argument establishes the missing independent upper bound.

## 1. Objects and inputs

Write \(w=\rho-1/2\), counting distinct nontrivial zeta zeros with multiplicity weights \(m_w\), and set \(\Theta=\sup(\{0\}\cup\{|\Re w|\})\). The set is invariant under negation and conjugation with equal multiplicities. It has no real points, is locally finite, and \(S=\sum m_w |w|^{-2}<\infty\). Write \(d_0=\inf|w|>0\). For \(b\ge0\), let \(M_b\) be the number of **distinct** quadruples represented by \(p=\delta+i\gamma\) with \(\delta>b,\ \gamma>0\). A multiple zero counts once in this number.

Use the actual native pole-neutral carriers, degree at most \(K\), with parity \(\sigma=+1,-1\) under \(t\mapsto L-t\). In physical coordinates these are trigonometric polynomials on \([0,L]\) with frequencies \(2\pi j/L\), \(|j|\le K\), whose first three jets of orders 0, 1, 2 vanish at the endpoints and whose transforms vanish at \(\pm1/2\). The physical norm is \(L^2\). With
\[
 F_f(w)=\int_0^L f(t)e^{-wt}\,dt,
 \qquad W(f)=\sum_w m_w F_f(w)\overline{F_f(-\bar w)},
\]
the canonical Rayleigh form is \(W\). In [Defs.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Defs.lean) the Fourier factor is \(e^{izt}\) and \(z=w/i\). In the negative Laplace convention this initially gives \(F_f(-w)\overline{F_f(\bar w)}\). Reindexing by \(w\mapsto-w\) preserves multiplicities and gives the displayed sum. These identifications are the ones in [BoundaryFlatFiniteSpace](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/BoundaryFlatFiniteSpace.lean), [CanonicalPhysicalTrialRealization](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/CanonicalPhysicalTrialRealization.lean) and [BoundaryFlatFiniteWeil](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExceptionalZero/BoundaryFlatFiniteWeil.lean). The [Round 7 note](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/research/RHRC/integration/opica_round4/arithmetic_frontier/round7/ROUND7_SELECTED_PREDECESSOR_AND_SCALAR_TARGET.md), §§1–3, gives the rational form, cutoff-three oscillation and the isolated dominant quadruple argument. Below the number of imposed transform zeros grows with the aperture.

## 2. A counting theorem for each parity

Fix \(a,c>0\), \(b\ge0\), and \(k=\lceil cL/\log L\rceil\). Let \(n_\sigma^-(L)\) and \(n_\sigma^+(L)\) count eigenvalues of the actual unshifted parity compression at degree \(k\) strictly below \(-a e^{bL}\) and strictly above \(a e^{bL}\), respectively, with spectral multiplicity. Then
\[
 \boxed{\lim_{L\to\infty} n_\sigma^-(L)
       =\lim_{L\to\infty} n_\sigma^+(L)=M_b.} \tag{1}
\]
A finite limit means eventual equality. An infinite limit means that every prescribed finite count is reached at all sufficiently large real apertures.

### Upper count

For \(2\pi k/L<d_0/2\), write \(f=L^{-1/2}\sum x_j e^{2\pi ijt/L}\). Integrating the modes gives
\[
 F_f(w)=(1-e^{-wL})A_f(w),\quad
 A_f(w)=L^{-1/2}\sum_{|j|\le k}\frac{x_j}{w-2\pi i j/L},\quad
 |A_f(w)|\le 2\sqrt{(2k+1)/L}\,\|f\|/|w|.
\]
Thus any subsum over \(|\Re w|\le b\) has absolute quadratic value at most
\(16S(2k+1)L^{-1}e^{bL}\|f\|^2=o(e^{bL})\|f\|^2\).
For one off-line quadruple use \(F_f(-w)=\sigma e^{wL}F_f(w)\). Its whole contribution is
\[
 4m_p\sigma\Re\bigl(e^{pL}F_f(p)\overline{F_f(\bar p)}\bigr).
\]
This is a pullback of a two-variable Hermitian form with one positive and one negative eigenvalue. If \(M_b<\infty\), intersecting the kernels of the \(M_b\) functionals \(F_f(p)\) kills the full exceptional sum on a subspace of codimension at most \(M_b\). The remaining norm bound proves both upper counts, including the case of zeros exactly at displacement \(b\).

### Lower count and the choice of zeros

Fix any integer \(1\le q\le M_b\). We will select \(q\) distinct representatives \(p_1,\ldots,p_q\) of displacement \(\delta_j>b\). Put \(\delta_{\min}=\min_j\delta_j\). We require a number \(U\ge0\) for which only finitely many quadruples have displacement greater than \(U\), and
\[
 U-4c/3<\delta_{\min}. \tag{2}
\]
For finite \(M_b\), take \(U=b\). Otherwise set \(r=\sup\{t\ge b:M_t=\infty\}\). Take \(U=r+c/3\). If \(r=b\), any \(q\) representatives above \(b\) work. If \(r>b\), choose the representatives above \(\max(b,r-c/3)\), where infinitely many are available by monotonicity. This avoids any assumption that the largest displacement is attained.

### Filtered native trials

Let \(R=L^{1/3}\). For each \(j\) form the real polynomial
\[
 H_j(u)=\prod_{v^2\in\mathcal V_j}(1-u/v^2),
 \quad
 \mathcal V_j=\{v^2: |v|\le R,\ v\text{ a centered zero}\}
                 \setminus\{p_j^2,\bar p_j^2\}.
\]
Each distinct square occurs once. The set is closed under conjugation. Its size \(h_j\le SR^2=O(L^{2/3})=o(k)\). The numbers \(|H_j(p_j^2)|\) stay bounded above and bounded away from zero since the product converges absolutely with no vanishing factor. Also \(|H_j(u)|\le\exp(S|u|)\).

Put \(D_t=d/dt\), \(s_k(t)=\sin^{2k}(\pi t/L)\), and \(d=0\) for even parity, \(1\) for odd parity. For real parameters \(s,t_0\) take
\[
 f_j =D_t^d(D_t^2-1/4)H_j(D_t^2)(s+t_0D_t^2)s_k .
\]
The highest derivative order plus two is eventually less than \(2k\). Hence boundary flatness follows from the endpoint vanishing order of \(s_k\). Differentiation preserves the cutoff, and two integrations by parts for the pole factor give pole neutrality. Reflection has the prescribed parity. The Fourier multiplier on the physical band has modulus \(O(1)\) for bounded parameters by \(2\pi k/L=o(1)\) and the displayed bound on \(H_j\). Therefore \(\|f_j\|\ll\sqrt L\).

The transform has the form above with
\[
 A_j(w)=w^d(w^2-1/4)H_j(w^2)(s+t_0 w^2)
 \frac{(2k)!(\pi/L)^{2k}}{w\prod_{l=1}^k(w^2+(2\pi l/L)^2)} . \tag{3}
\]
Indeed \((D_t^2+(2k\pi/L)^2)s_k=2k(2k-1)(\pi/L)^2s_{k-1}\), starting with \(s_0=1\), and all integrations by parts have zero boundary terms.

The map \((s,t_0)\mapsto s+t_0p_j^2\) is a real isomorphism onto \(\mathbb C\) because \(2\delta_j\Im p_j\ne0\). Take this last factor of unit modulus with a phase chosen separately at each \(L\). The parameters stay bounded. At \(p_j\) the modulus in (3) is \(\exp(o(L))\), in the two-sided logarithmic sense. In fact the log numerator of the fraction is \(2k\log(k/L)+O(k)=o(L)\) by Stirling and the log denominator is \(O_{p_j}(k+1)\). For a real function the quadruple contribution equals
\[
 4m_{p_j}\sigma\Re\bigl((e^{p_jL}+e^{-p_jL}-2) A_j(p_j)^2\bigr).
\]
We can thus make it either \(+\exp(\delta_j L+o(L))\) or \(-\exp(\delta_j L+o(L))\). All other trials vanish at that quadruple for large \(L\). Every other zero with \(|w|\le R\) is killed.

### The unfiltered tail

For \(|w|>R\) and bounded parameters,
\[
 |A_j(w)|\le \exp(o(L)) |w|^{-2k+2h_j+4}.
\]
Indeed \(|H_j(w^2)|\le (1+d_0^{-2})^{h_j}|w|^{2h_j}\), each quadratic denominator is at least \(|w|^2/2\) in modulus and \(2^k=\exp(o(L))\). Eventually every zero here has displacement at most \(U\). For \(f=\sum z_j f_j\) with complex \(z_j\), set \(h=\max h_j\). The absolute tail is bounded by
\[
 \|z\|_2^2\exp(UL+o(L)) S R^{-4k+4h+10}
 =\|z\|_2^2\exp((U-4c/3)L+o(L)).
\]
The extra factor \(R^2\) reserves the summable inverse square. This is exponentially smaller than the selected diagonal contributions by (2). For either common sign, the resulting quadratic form on the parameter space is definite with that sign and modulus at least \(\exp(\delta_{\min}L-o(L))\|z\|_2^2\). The synthesis map is therefore injective and \(\|f\|^2\ll_q L\|z\|_2^2\). The min–max principle proves the lower counts, hence (1).

## 3. Consequences for original selectors and parity

Let \(t_{\sigma,k}\) denote minus the parity Rayleigh bottom. The preceding proof gives the **ordinary limit**
\[
 \lim_{L\to\infty} L^{-1}\log(1+[t_{\sigma,k}]_+)=\Theta. \tag{4}
\]
Use (1) at every \(0\le b<\Theta\) and the upper estimate with \(b=\Theta\). The case \(\Theta=0\) follows immediately. Both signs of the extremal spectrum have the same rate. In particular, a subexponential upper for the negative part of the bottom of **one** parity along **any** unbounded sequence of these apertures would suffice for RH. For the threshold count at \(b=0\), even a fixed bound on the magnitude of the negative part along such a sequence suffices. The construction uses zero locations to prove existence, while the matrix test itself uses none.

Take \(N=\lceil L^4\rceil\), \(D=e^{\beta L}\), \(g=D/(12(N-1))\) as in [OriginalDetectorAdmissibleSelector](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/OriginalDetectorAdmissibleSelector.lean). If \(0<\beta<\Theta\), then at **every sufficiently late aperture** each parity has depth greater than \(D\) by cutoff \(k\). This remains true for varying positive \(\beta(L)\) with \(\limsup\beta(L)<\Theta\). Each admissible selector must have \(K\le k\), since otherwise the earlier-bottom margin fails. As \(c>0\) was arbitrary this proves
\[
 \sup_{\text{admissible selectors at }L}\frac{K\log L}{L}\longrightarrow0. \tag{5}
\]
Selectors do exist there. Put \(d_N=N-1\). Try the \(d_N\) shifts \(D/3+(2i+1)g\), \(0\le i<d_N\). Each earlier global depth for cutoffs 3 through \(k-1\) spoils at most one shift by distance strictly less than \(g\). Any surviving shift gives a first crossing by \(k\) with the required margins. Both detector normalizations hold eventually by [OriginalDetectorPaddedFinitePhaseNormalization](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/OriginalDetectorPaddedFinitePhaseNormalization.lean).

This bounds *all* allowed predecessor sizes strictly below the frontier. It says nothing about which parity first crosses or the original detector energy at a specified aperture. For \(\beta=\Theta>0\) the upper estimate in §2 in fact excludes a crossing at cutoffs \(o(L)\). No extension of (5) to that boundary is asserted.

### When a constant cutoff suffices

If \(0<M_b=q<\infty\), the two counts in (1) already equal \(q\) eventually at the **fixed cutoff** \(k=2q+2\). In (3) filter only the other \(q-1\) exceptional quadruples, with \(h_j=2(q-1)\). The largest derivative order plus two is at most \(4q+3<2k\). The selected contributions now have magnitude \(\gg e^{\delta_j L} L^{-4k}\), and the rest of the form has norm \(O_k(e^{bL}/L)\) by the upper count. The same proof applies. This cutoff is dimensionally minimal for obtaining both counts in each parity, since the parity dimension is \(k-2\).

Even if no gap below \(\Theta>0\) exists, **attainment of the supremum alone** implies a constant cutoff for every fixed \(\beta<\Theta\). Choose a representative \(p\) with displacement \(\Theta\) and least modulus among those representatives. Use (3) with \(H=1\), bounded \(s,t_0\) and \(|s+t_0p^2|=1\), choosing the sign negative. For fixed \(k\ge4\), multiply the energy by
\[
 e^{-\Theta L}\big((2k)!(\pi/L)^{2k}\big)^{-2}|p|^{4k+2}.
\]
The selected contribution tends to \(-4m_p|p|^{2d}|p^2-1/4|^2<0\). For each other quadruple of displacement strictly smaller than \(\Theta\) the scaled contribution tends to zero, as do the on-line terms. Dominated convergence for these terms holds at fixed \(k\), since the ratio of denominator products to their limiting values is bounded above and below uniformly in \(w\) for all sufficiently large \(L\), and the numerator grows at most as \(C_p(1+|w|)^5\) before squaring. For the other quadruples at \(\Theta\) the limiting upper bound on the absolute sum is
\[
 C_p\sum_{\Re v=\Theta,\ \Im v>0,\ v\ne p}
 m_v(1+|v|)^{10} (|p|/|v|)^{4k+2}.
\]
Here \(C_p\) is independent of \(k\) because the phase parameters are bounded solely in terms of \(p\) and the denominator ratios tend to one at each fixed \(k\). Every ratio is strictly below one, and the sum at \(k=4\) converges. Choose a sufficiently large fixed \(k\) to make this bound less than half the selected magnitude, for both parities. After normalization the negative depth is at least a constant times \(e^{\Theta L}L^{-4k-1}\) at all large \(L\), proving the claim. This argument requires no isolation in the real-part direction.

## 4. Every relative interval contains a large sample of the original detector

Here use the fixed physical source, with no change to its multiplier, lobe spacing or quartic padding. Write \(Q_\sigma(L)=q_A(p_\sigma)\), where \(p_\sigma\) is the original normalized padded vector. The inputs from C-Schur.pdf (not included), pp. 3 and 7–8, are
\[
 Q_\sigma(u)=E_\sigma(u)+O_B(e^{-Bu}),\qquad
 E_\sigma(u)=A_0+\sum_w a_{\sigma,w}e^{wu}\qquad (u>4\text{ sufficiently large}).
\]
Here \(B>0\) is arbitrary, the smooth energy is real, \(\sum|a_{\sigma,w}|<\infty\), and every off-line coefficient is nonzero. We absorb the factor \(e^{-2c_0 w}\) and the phase and mass into the coefficients. Also
\( |E_\sigma^{(r)}(u)|\le C H^r(r!)^2e^{\Theta u}\)
on the positive tail. These are the fixed sinc correlation, signed off-line visibility, Gevrey bound and image estimate. In particular the aperture exponent is \(w\), with no factor of two. The proof here strengthens the limsup sampling statement of that note.

Fix either phase, \(u_j=j^{1/3}\), and any \(\epsilon>0\). Then
\[
 \boxed{\lim_{T\to\infty}
 \max_{T\le u_j\le(1+\epsilon)T}
 \frac{\log(1+[-Q_\sigma(u_j)]_+)}{u_j}=\Theta.} \tag{6}
\]
The same conclusion holds for the positive part. The phase and sign are fixed before the interval, without any requirement that their maximizing nodes coincide.

### Gaussian localization

Write \(\phi(x)=x+x^2\), \(G_n(u)=(4\pi n)^{-1/2}\exp(-(u-n)^2/(4n))\), where \(n\to\infty\) is real. Extend the smooth energy to the whole real axis by its exponential series. For any fixed real \(\tau\),
\[
 \int_{\mathbb R} G_n(u)E_\sigma(u)e^{-i\tau u}\,du
 = A_0 e^{n\phi(-i\tau)}
    +\sum_w a_{\sigma,w} e^{n\phi(w-i\tau)}. \tag{7}
\]
The interchange follows from absolute summability and \(|\Re w|\le1/2\). The real exponent of a term is \(\phi(\Re w)-(\Im w-\tau)^2\). The part of the integral below any fixed lower cutoff is \(O(1)\), since on the negative axis
\(G_n(u)e^{|u|/2}=(4\pi n)^{-1/2} e^{-n/4-u^2/(4n)}\).

Suppose \(\Theta>0\), and put \(P=\phi(\Theta)>0\). The integral at \(\tau=0\) is \(O(e^{(P-\eta_0)n})\) for some \(\eta_0>0\) since \(\inf|\Im w|>0\). For any sufficiently small \(h>0\), one can fix \(\tau\) with a **unique** maximal real exponent \(p_*>P-h\). Start at the ordinate of a positive-displacement zero sufficiently close to the supremum. In a compact neighborhood only finitely many zeros can compete because of the quadratic penalty. Equal ordinates give strictly ordered exponents for distinct real parts, as \(\phi\) is strictly increasing on \([-1/2,1/2]\). For unequal ordinates exclude the finitely many crossing points. The constant term cannot win. The leading coefficient is nonzero and the next exponent is separated by a positive gap. Thus the modulus of (7) is at least \(C_\tau e^{p_* n}\) for every sufficiently large \(n\), irrespective of its complex phase.

### Passage to the grid

For a fixed large lower cutoff \(u_*\) the integral in (7) differs from
\[
 S_n(\tau)=\sum_{u_j\ge u_*}\frac{G_n(u_j)}{3u_j^2}Q_\sigma(u_j)e^{-i\tau u_j}
\]
by \(O_\tau(e^{(P-\eta_1)n})\), where \(\eta_1>0\) is independent of the chosen fixed \(\tau\). Here are details of the uniformity, which matters when the supremum is unattained.

The padded error contributes \(O(1)\) by exponential decay. Split the smooth integral and sum by the partition \(\psi(u-m)\) of C-Schur.pdf (not included), p. 7, formed by convolving the unit-interval indicator with the unit-mass compact Gevrey density. Fixed initial pieces are harmless. For \(m\le 10n\), the localized product \(F(u)=\psi(u-m)G_n(u)E_\sigma(u)e^{-i\tau u}\) has
\[
 |F^{(r)}(u)|\le C_\tau e^{\Theta m-(m-n)^2/(4n)}H_1^r(r!)^2.
\]
Indeed on a complex disk of radius one around a real support point the Gaussian modulus is at most a constant times \(e^{-(m-n)^2/(4n)}\), and the modulation costs at most \(e^{|\tau|}\). Cauchy's estimate for these two factors and the product rule give \(H_1\) independent of \(\tau\). The remaining pieces \(m>10n\) have exponentially small total absolute integral and sample sum by the Gaussian and \(\Theta\le1/2\). The total grid weight \(\sum 1/(3u_j^2)\) on any unit interval above \(u_*\) is bounded by an absolute constant.

Periodizing the compact smooth function \(F(x^{1/3})/(3x^{2/3})\), extended by zero to \(x\le0\), gives nonzero Fourier modes \(\int F(u)e^{2\pi i l u^3}\,du\). Integrate by parts \(k'\) times with \(D F=(u^{-2}F)'\). In \(D^{k'}F\) the multiplier of \(u^{r-3k'}F^{(r)}\) is bounded by \(\binom{k'}r(3k')^{k'-r}\), by counting differentiations of the powers. Thus with \(v=m-2\) each nonzero mode is bounded by
\[
 C_\tau e^{\Theta m-(m-n)^2/(4n)}
 \left(\frac{3k'/v^3+H_1(k')^2/v^2}{6\pi|l|}\right)^{k'}.
\]
Choose \(k'=\lfloor\alpha m\rfloor\) with fixed sufficiently small \(\alpha>0\). Summing the modes gains \(e^{-\xi m}\) for some fixed \(0<\xi<1/4\), independent of \(\tau\). The remaining sum over \(m\le10n\) is \(O_\tau(n e^{n\phi(\Theta-\xi)})\) by completing the square. Since \(\phi(\Theta-\xi)<P\), this proves the required saving.

### One-sided concentration and the block limit

All weights in \(S_n(0)\) are positive. Denote the sum with \(Q_\sigma\) replaced by \([-Q_\sigma]_+\) by \(B_n\). Then
\[
 2B_n\ge |S_n(\tau)|-|S_n(0)|.
\]
This follows by bounding the modulated sum by the weighted absolute values. Choose \(h<\min(\eta_0,\eta_1,P)/2\) in the isolation argument. The resulting lower bound and the trivial upper bound by \(O(e^{\Theta u})\) give
\[
 \lim_{n\to\infty} n^{-1}\log(1+B_n)=P
\]
by letting \(h\) decrease to zero. The same proof works with the other sign. In fact
\[
 \Theta u-(u-n)^2/(4n)=nP-(u-(1+2\Theta)n)^2/(4n).
\]
For \(n=(1+\epsilon/2)T/(1+2\Theta)\), the contribution outside the prescribed interval has a strict exponential saving in \(n\), by this identity and the bounded weight per unit interval. If every negative part inside were at most \(e^{(\Theta-\varepsilon')u_j}\) for a fixed \(\varepsilon'>0\), that contribution too would save \(e^{-\varepsilon'T}\) against the full upper bound, up to polynomial factors. This contradicts the ordinary limit of \(B_n\) along any such unbounded sequence of intervals. This proves (6). When \(\Theta=0\) the trivial upper suffices.

## 5. A narrower test on the actual Schur loss

At each large \(u_j=L\) take \(D=12(N-1)\), \(\beta(L)=\log D/L\), \(g=1\), and \(k=\lceil cL/\log L\rceil\) for any fixed \(c>0\). Try the first \(k\) shifts \(4(N-1)+1+2i\), \(0\le i<k\), in order. Use the first having an actual admissible selector with \(3\le K\le k\). Set \(Z_j=[\mathcal L_\sigma]_+\) there and zero on an empty scan. No additional choice of detector, parity winner, or inverse is required. The shift ranges are valid for large \(L\).

For any fixed \(\epsilon>0\), and even if **only one** phase is used,
\[
 \boxed{\mathrm{RH}\quad\Longleftrightarrow\quad
 \liminf_{T\to\infty}\max_{T\le u_j\le(1+\epsilon)T}
 \frac{\log(1+Z_j)}{u_j}=0.} \tag{8}
\]
Indeed RH makes every scan empty by the sum-of-squares formula. Otherwise §3 guarantees a successful scan at every late node, since at most \(k-3\) earlier cutoffs can spoil shifts. Let \(J\) be the centered isometry from degree \(K-1\) into the degree-\(N\) carrier, \(T=A+\eta I\), \(P_0=J^*TJ\) and \(F=J^*Tp_\sigma\) with the full shifted forcing. Completing the square as in [IsometricDetectorSchur](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/IsometricDetectorSchur.lean#L90-L98) for the loss in [OriginalDetectorSchurLoss](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/OriginalDetectorSchurLoss.lean) gives
\[
 \mathcal L_\sigma=-Q_\sigma(L)-\eta+\langle F,P_0^{-1}F\rangle
 \ge -Q_\sigma(L)-6(N-1).
\]
By (6) the liminf in (8) is at least \(\Theta>0\). For fixed \(0<\beta<\Theta\) the same lower rate holds if the shifts are instead taken as in §3, since \(e^{\beta L}/2\) is still negligible at the nodes from (6). No uniformity in \(\beta\) follows from the original fixed-depth contract or is needed here.

**Remaining assertion.** Neither (1) nor (8) supplies an independent upper on the arithmetic matrices. Their proofs use the off-line terms with their actual signs. Canceling the inverse correction alone cannot remove the lower bound above. The counting theorem gives a separate route requiring only one parity and one cofinal family of small matrices, but a bound sufficient for RH on those matrices remains to be proved. The arguments in this note have no Lean replay.
