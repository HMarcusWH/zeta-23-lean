# An attained positive edge reaches the empty predecessor

**Original selector, either multiplicity, any number of leading quartets.** Suppose $\Theta>0$ is attained. Then there are a single phase $\sigma_*$, constants $c,\ell,B>0$, and intervals of length $\ell$ in **every sufficiently late interval of length $B$** on which the following hold.

1. Both degree-three physical parity energies at unit norm are at most $-c L^{-r_\sigma}e^{\Theta L}$, with $r_+=13$, $r_-=11$.
2. The original padded detector in phase $\sigma_*$ has $Q_{\sigma_*}\le-c e^{\Theta L}$.
3. For each fixed $0<\beta<\Theta$, eventually all admissible selectors there have $K=3$. The discrete unit-gap scan of [SchurBounds](SchurBounds.md) succeeds there at its very first shift with $K=3$. In particular its exact signed loss in phase $\sigma_*$ is $-Q_{\sigma_*}-\eta\ge(c/2)e^{\Theta L}$.

No independence of ordinates, isolation in real part, simplicity, or positive gap is assumed. The argument uses the classical density estimate in [SchurShrinking](SchurShrinking.md) as well as the earlier low-zero verification only through height 100. The conclusion concerns the attained-edge branch. It cannot be used to assume that the displacement supremum is attained.

## Proof

Use the normalized degree-three vectors $u_d$ of SchurBounds §3. Let $\mathcal P$ be the set of sites $p=\Theta+i\gamma$ with $\gamma>0$. By the same dominated convergence argument, the exact diagonal and direct energies have the uniform late-time expansions
$$
 e^{-\Theta L}L^{r_\sigma}W(u_d,u_d)=G_d(L)+o(1),\qquad
 e^{-\Theta L}Q_\sigma(L)=\sigma C(L)+o(1),
$$
where
$$
 G_d(t)=4\sum_{p\in\mathcal P}m_p
       \Re\big(e^{i\gamma t}(-1)^d a_d(p)^2\big),\qquad
 C(t)=4\sum_{p\in\mathcal P}m_p\Re\big(e^{i\gamma t} b(p)^2\big).
$$
Here $a_d(p)=6!\pi^6p^{d-7}(p^2-1/4)/c_d$, with $c_d>0$ the norm constant, and $b(p)$ is the transform of the left lobe in SchurBounds §2. These series converge absolutely and uniformly by the squared amplitude and sinc estimates.

Both $G_0(0)$ and $G_1(0)$ are strictly negative. Indeed the sign of each summand is that of the real part of
$$
 (-1)^d p^{2d-10}\big(1-1/(4p^2)\big)^2 .
$$
At argument $\pi/2$ the first factor is negative real for both $d=0,1$. Since $\gamma>100$ and $\Theta\le1/2$, the change in angle is at most $10/(2\gamma)$, and the final factor changes the angle by at most $1/\gamma^2$. This gives negativity term by term. Continuity supplies an open interval about zero where both signs have a strict negative margin.

The function $C$ cannot vanish identically on this interval. In fact the density estimate at real part $1/2+\Theta/2$ gives $\sum_{p\in\mathcal P}1/\gamma<\infty$ by dyadic summation. Fix one positive frequency $\gamma_*$. To isolate it on any interval of length $a>0$, convolve the probabilities $(\delta_0+\delta_{\pi/\gamma})/2$ over all sufficiently high $\gamma>\gamma_*$, with total length less than $a/2$. This kills both signs of each such frequency while retaining nonzero transform at $\gamma_*$, since the individual factors there are nonzero and the deviations from one are summable. For each remaining signed frequency $\nu\ne\gamma_*$ convolve one more factor $\delta_0-e^{-i\nu h}\delta_h$ with $h>0$ so small that the remaining total length is less than $a/2$ and $0<|\gamma_*-\nu|h<1$. Integrating the series against this translated finite-variation measure leaves one nonzero term since $b(p_*)\ne0$. Thus $C$ has fixed nonzero sign and a positive absolute margin on a closed interval of positive length inside the common negative interval. Choose $\sigma_*$ to give negative direct sign there.

All three functions recur jointly and uniformly to the accuracy of half these margins with bounded gaps. To see this, approximate their series uniformly by finite sums on a common finite list of frequencies. In the compact closure of the finite torus flow, translates by orbit points of any identity neighborhood cover the closure and have a finite subcover. Subtracting the corresponding finite set of times produces a return within bounded time of every real time. For a sufficiently small neighborhood these shifts preserve all three margins by uniform control of the finite sums and tails. This argument works for arbitrary relations among the frequencies.

Translate the closed interval by such return times. The source errors tend to zero uniformly on the late tail, so the first two claims follow. The third follows because both degree-three depths exceed $\eta+g$ by an exponential margin and the predecessor is zero dimensional. Every sufficiently late such interval contains $\gg L^2$ original cubic-root nodes, with a constant depending on its length.

## Consequence for the research split

At a cubic-root node let $Y_n$ be the maximum positive loss over the two original phases if the selected $K$ equals 3, and zero otherwise. For an attained positive edge and all sufficiently large fixed $B$ we have
$$
 \lim_{T\to\infty}\ \max_{T\le n^{1/3}\le T+B}
      \frac{\log(1+Y_n)}{n^{1/3}}=\Theta.
$$
The lower bound follows from the intervals just obtained, and the upper bound follows from the same absolutely summable direct energy. A proof of subexponential growth on the empty-predecessor samples alone would therefore exclude every attained positive edge. It would leave the unattained case open. The latter is exactly where the earlier SchurLocal argument allows any fixed block width with one phase.
