# R004 | A fixed-aperture Jacobi comparison and the form core

**Paper result.** For the canonical matrix at any fixed $L>0$, an explicit irreducible Jacobi family has an exactly known simple spectrum and unit-Frobenius commutator of order $N^{-1/2}$. Its commutator divided by the spectral gap grows linearly. This failure of the gap estimate holds throughout a specified neighborhood of all traceless diagonal generators. It leaves the general fitted tridiagonal problem and the infinite-operator identification open.

## 1. The narrower registered target

The [Round 7 form-core proposition](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/verification/opica-round7-minimum-sufficient/R7Prop_MSM_R004_canonical_form_core.lean) follows directly from existing declarations. For $h\in C^2$ supported strictly within $(0,L)$ and $\eta>0$, [boundary-flat approximation](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/BoundaryFlatApproximation.lean#L555-L570) supplies $N\ge1$ and the same admissible $u$ for the two required $L^1$ errors. For this $u$, the [finite restriction theorem](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/LocalizedWeilRestriction.lean#L86-L98) identifies the additive RHS with the cutoff-free quadratic form. [The canonical matrix is definitionally this matrix](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/SourceNormalizationRepair.lean#L150-L174).

Suggested proof body in the target namespace, with the same open declarations. It has not been run in Lean.

~~~lean
theorem r004_core_from_existing : r004_canonical_form_core := by
  intro L hL h hh hs η hη
  obtain ⟨N, hN, u, hu, h₀, h₂⟩ :=
    exists_boundaryFlatFinite_WCONT_approx hL hh hs hη
  refine ⟨N, hN, u, hu, h₀, h₂, ?_⟩
  exact localizedWeilAdditiveRHS_finiteVector_eq_cutoffFreeQuadraticForm N u hL
~~~

This proves the stated approximation and equality on paper. It does not identify an external self-adjoint operator.

## 2. Source-specific displacement size

Fix $L>0$ throughout. Put $d=2N+1$, $D=\operatorname{diag}(-N,\ldots,N)$, $M=\mathrm{canonicalSourceMatrix}(L,N)$. The [canonical displacement identity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/SourceNormalizationRepair.lean#L170-L206) is $[D,M]=g\mathbf1^t-\mathbf1 g^t$. The real odd vector $g$ is the [literal pole, archimedean and prime-power sum](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/Displacement.lean#L12-L25). Define

$$
 p_n=\sum_{2\le k\le e^L}\frac{\Lambda(k)}{\pi\sqrt k}
        \sin(2\pi n\log k/L),\qquad
 v_L=\frac1{16}+\lim_{H\to\infty}\frac1H\sum_{n=1}^H p_n^2 .
$$

The limit exists by finite geometric summation after expanding in exponentials. Frequencies congruent modulo one must be combined before taking the mean square. No nonresonance is assumed. The mean of $p_n$ is zero, including any identically zero sine. Thus $v_L\ge1/16$.

For positive $n$, $g_n=1/4+p_n+O_L(1/n)$. Indeed the pole term is $O_L(1/n)$ and the [density in alphaL](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/Components.lean#L14-L77) equals $1/(2x)$ plus a smooth remainder on $[0,L]$. Integration by parts bounds the remainder. The singular part is $(2\pi)^{-1}\int_0^{2\pi n}\sin u\,du/u=1/4+O(1/n)$ by the Dirichlet integral and a tail integration by parts. Hence $\|g\|^2/d\to v_L$. Oddness gives $g\perp\mathbf1$, so the two nonzero singular values of $[D,M]$ are each $\sqrt d\,\|g\|$ for large $N$. In particular

$$
 \|[D,M]\|_F\sim\sqrt{2v_L}\,d,\qquad
 \|[D,M]\|_{\rm op}\sim\sqrt{v_L}\,d .
 \tag{1}
$$

We also need the estimate

$$
 \|M-(\log N)I\|_F=O_L(\sqrt d),\qquad
 \|M\|_F\sim\sqrt d\log N .
 \tag{2}
$$

Off diagonal $|M_{nm}|\le 2\sup_j|g_j|/|n-m|$, giving squared sum $O_L(d)$. On the diagonal the pole and betaL terms are bounded, as are the finitely many prime powers by [qBasis](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/Kernel.lean#L9-L20). In $-2\operatorname{gammaL}$ the only unbounded part is $\int_0^L(1-\cos(2\pi nx/L))\,dx/x=\log(1+|n|)+O_L(1)$ by splitting at scaled argument one and integrating the cosine tail by parts. The canonical scalar correction is fixed. Now $\sum_{n=1}^N\log^2(N/n)\le N\int_0^1\log^2 x\,dx=2N$, and the central term costs $O_L(1+\log^2N)$. This proves (2).

## 3. An explicit irreducible comparison

Let $U e_n=\sqrt{(N-n)(N+n+1)}\,e_{n+1}$ for $n<N$, $U e_N=0$, $S=(U+U^*)/2$, and for any fixed $\tau>0$ take

$$
 J=D+(\tau/N)S,\qquad H=J/\|J\|_F .
$$

This is real, symmetric, traceless and tridiagonal with positive off-diagonal entries. The spacing is exact. Put $K=(U-U^*)/2$. Direct multiplication gives $[D,K]=S$, $[S,K]=-D$. Thus $e^{-tK}De^{tK}=D\cos t+S\sin t$. Taking $\tan t=\tau/N$ with $0<t<\pi/2$ gives $J$ orthogonally similar to $\sqrt{1+\tau^2/N^2}\,D$. In particular $\|S\|_{\rm op}=N$ by the same rotation, and

$$
 \operatorname{gap}(H)=1/\|D\|_F,\qquad
 \|D\|_F^2=dN(N+1)/3.
$$

By (2), $\|[J-D,M]\|_F\le2\tau\|M-(\log N)I\|_F=O_{L,\tau}(\sqrt d)$. Consequently (1) gives the following [R004 diagnostics](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/research/RHRC/routes/R004_prolate_v2/README.md) for a fully specified generator.

$$
 \|[H,M]\|_F\sim\frac{2\sqrt{3v_L}}{\sqrt N},\qquad
 \frac{\|[H,M]\|_F}{\|M\|_F}\sim\frac{\sqrt{6v_L}}{N\log N},\qquad
 \frac{\|[H,M]\|_F}{\operatorname{gap}(H)}
 \sim\sqrt{2v_L}\,d .
$$

The operator-norm commutator divided by the same gap is asymptotic to $\sqrt{v_L}\,d$, by the same perturbation bound. Thus even a regular simple spectrum and a vanishing absolute commutator after unit-Frobenius scaling need not give a small gap ratio. The family supplies an upper bound on the optimal residual over the full search space. No identification with its minimizer is used.

## 4. A lower bound uniform over diagonal choices

For every real traceless $B=\operatorname{diag}(b_n)$,

$$
 \|[B,M]\|_F^2\ge\frac{1}{4N^2}
 \sum_{n,m}(b_n-b_m)^2(g_n-g_m)^2
 \ge\frac{\|b\|^2\|g\|^2}{2N^2}.
$$

The first step uses displacement and $|n-m|\le2N$. For the second, the double sum expands to $2d\sum_n b_n^2g_n^2+2\|b\|^2\|g\|^2+4(b^tg)^2$ since both vectors are centered. Therefore the smallest unit-Frobenius diagonal residual has exact order $N^{-1/2}$, by taking $D/\|D\|_F$ for the upper bound.

The lower order persists for any real symmetric traceless $J=B+E$ with $B\ne0$ as above and $\|E\|_{\mathrm{op}}=o(\|B\|_F/N)$. Indeed (2) bounds the perturbation commutator by $o(\|B\|_F/\sqrt N)$ and $\|J\|_F\sim\|B\|_F$. For ordered eigenvalues with minimum gap $\Delta$, the variance identity gives

$$
 \|J\|_F^2=d^{-1}\sum_{i<j}(\lambda_j-\lambda_i)^2
 \ge \Delta^2\|D\|_F^2 .
$$

Hence every such simple-spectrum sequence has $\|[J,M]\|_F/\Delta\gg_L N$. Repeated eigenvalues already give zero minimum gap.

The estimates concern fixed $L$. The bounded perturbation argument uses the centered matrix in (2), so scalar shifts preserve all absolute commutator and gap conclusions. The finite ratio involving $\|M\|_F$ still depends on normalization. Nothing here determines spectral signs, the behavior for growing apertures, or the minimum gap ratio among general tridiagonal matrices.
