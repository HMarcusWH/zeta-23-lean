# A shrinking block of original Schur samples with arbitrary omissions

**C-Schur · paper criterion.** This uses the same cubic-root nodes, actual shifted predecessor, original two phases, physical norm, detector padding and shift scan as §1 of [SchurBounds](SchurBounds.md). It permits choosing just one phase at each point by comparing the two direct energies. This choice differs from fixing one phase in advance. The fixed-phase test in the earlier SchurLocal note has a possibly nonzero minimum guaranteed block width.

Let $u_n=n^{1/3}$ and $Q_\pm(u_n)$ be the energies of the two padded unit detectors. Select the phase of smaller $Q_\sigma$ at that node (even at equality). Denote its actual positive loss by $Z_n^*$, with zero for an empty scan. We use $D=12(\lceil u_n^4\rceil-1)$ and the first admissible shift among the prescribed first $\lceil c u_n/\log u_n\rceil$ shifts, for any one fixed $c>0$. The selector tests both parities as before.

Put
$$
 W(T)=e^{-\sqrt{\log T}},\qquad
 I_T=\{n:T\le u_n\le T+W(T)\},\qquad
 m(T)=\lfloor T e^{\sqrt{\log T}}\rfloor .
$$
Thus $|I_T|\sim 3T^2 W(T)$ and $m(T)=o(|I_T|)$. Even if the $m(T)$ **largest** losses are disregarded, the following condition is equivalent to RH:
$$
 \boxed{\quad\liminf_{T\to\infty}
 \min_{\substack{R\subset I_T\\ |R|\le m(T)}}\
 \max_{n\in I_T\setminus R}
 \frac{\log(1+Z_n^*)}{u_n}=0.\quad} \tag{1}
$$
In fact the lower limit is at least $\Theta=\sup_\rho|\Re\rho-1/2|$. The same result holds if the maximum over the two losses is used in place of $Z_n^*$.

The proof below controls an absolute detector correlation first. At any positive displacement its worst-case retained maximum has ordinary rate $\Theta$. No upper on the inverse term is required for this implication. The independent proof of (1) is still missing.

## 1. Reduction to the smooth correlation

Write $E_\pm$ for the smooth energies and $f=(E_+-E_-)/2$. The original C-Schur report (not included) pp. 3 and 7–8 gives
$$
 E_\pm(t)=A_0\pm f(t),\quad f(t)=\sum_w a_w e^{wt},\quad
 \sum_w|a_w|<\infty,\quad
 |f^{(r)}(t)|\le C e^{\Theta t} H^r(r!)^2 \quad(t\ge 5).
$$
The distinct sites $w=\rho-1/2$ have no real points. Every off-line coefficient is nonzero. The function is real on the real axis. Padded energies differ by $O_B(e^{-Bt})$ for each fixed $B>0$. By [Continuation, Schur §§2–5](../../advances/study/continuation/Schur.md), when $\Theta>0$ the scan succeeds at every sufficiently late node. The exact square completion gives
$$
 Z_n^*\ \ge\ |f(u_n)|-|A_0|-6(\lceil u_n^4\rceil-1)-O_B(e^{-Bu_n}).
$$
If $\Theta=0$, all scans are empty. It is therefore enough to prove the following for $\Theta>0$:
$$
 \lim_{T\to\infty}\ \min_{|R|\le m(T)}\
 \max_{n\in I_T\setminus R}\frac{\log(1+|f(u_n)|)}{u_n}=\Theta. \tag{2}
$$

## 2. A short continuous interval suffices

Fix $b=\Theta/2$. Apply the fixed-conductor zero-density estimate used in Short §2, here for zeta alone, at $\sigma=1/2+b$. In particular for some $\alpha<1$ the number of sites with $\Re w\ge b$ and $|\Im w|\le X$ is $O_b(X^\alpha)$ for $X\ge2$. The classical [density estimate, Theorem 10.4](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/ik_chapter_10.pdf#page=12) suffices. This input controls the number of exceptional sites. It does not assert an empty region to the right of the critical line.

Choose $0<\delta<1-\alpha$. Uniformly for every interval $[t,t+T^{-\delta}]$ within $[T,T+1]$,
$$
 \sup_{0\le v\le T^{-\delta}} |f(t+v)|
 \ge \exp(\lambda T-o(T)) \tag{3}
$$
for each **fixed** site $p$ with $\lambda=\Re p>b$.

To prove (3), take a convolution supported in $[0,T^{-\delta}]$ whose transform $\int e^{wv}\,d\mu(v)$ kills every site with real part at least $b$ except $p$. For each upper conjugate pair with $\Re w\ge b$ and $\Im w>T$ use the probability
$$
 \frac{\delta_0+e^{-h_w\Re w}\delta_{h_w}}{1+e^{-h_w\Re w}},
 \qquad h_w=\pi/\Im w.
$$
This kills the pair. The sum of the lengths is $O_b(T^{\alpha-1})=o(T^{-\delta})$ by dyadic summation. The countable convolution exists as the law of the absolutely convergent sum of independent bounded variables. Its transform at $p$ tends to one since its entire support shrinks to zero.

For every remaining site $w\ne p$ with $\Re w\ge b$, including $\bar p$, use the complex measure $\delta_0-e^{-wh}\delta_h$ with $h=T^{-3}$. Its total variation is at most 2. Since $|p-w|h=O(T^{-2})$ and the fixed site $p$ is isolated, its transform at $p$ has modulus at least $c_p T^{-3}$. The $O(T^\alpha)$ such factors have total length $O(T^{\alpha-3})$, combined variation at most $e^{o(T)}$, and combined transform modulus at $p$ at least $\exp(-O_p(T^\alpha\log T))$. This finishes the construction.

Integration of $f(t+v)$ against this convolution keeps one term of modulus at least $\exp(\lambda T-o(T))$. All sites with real part less than $b$ together cost at most $\exp(bT+o(T))$ by absolute summability. Divide by the variation bound to get (3). No choice of site appears in the actual test.

## 3. Returning to the original nodes

For any deletion set $R$, partition the aperture block into disjoint intervals of length $T^{-\delta}$ (discard a final remainder and assign endpoints to one interval). At least one interval $J$ loses at most
$$
 O\big(T^{1-\delta} e^{2\sqrt{\log T}}\big)=o(T)
$$
nodes. The supremum over its closure satisfies (3). An endpoint assignment affects the count by at most two. The spacing in $J$ is between $c_1/T^2$ and $c_2/T^2$ for fixed positive constants. The interval contains $\gg T^{2-\delta}$ nodes, hence many more than $T$.

Fix a sufficiently small constant $a>0$, set $r=\lfloor aT\rfloor$, and let $x$ be any point of the closure of $J$. On the longer side of $x$ choose the nearest $r$ retained nodes $y_1<\cdots<y_r$ in $J$. Their distances from $x$ are at most $C_1r/T^2$ since only $o(T)$ nodes are missing in all of $J$. Their pairwise distances obey $|y_l-y_k|\ge c_1|l-k|/T^2$. The sum of the absolute Lagrange interpolation weights at $x$ is bounded by
$$
 \sum_{l=1}^r\frac{(C_1 r/c_1)^{r-1}}{(l-1)!(r-l)!}\le e^{C_2r}.
$$
The real interpolation error, including for one-sided extrapolation within $J$, is at most
$$
 \frac{\sup_J|f^{(r)}|}{r!}(C_1r/T^2)^r
 \le C_3 e^{\Theta T}(H C_1 a^2)^r
 \le C_3 e^{(\Theta-\xi_a)T}
$$
for some $\xi_a>0$. Here $a$ is chosen small first and $T$ is then sufficiently large depending on $a$. The constants $C_1,C_2$ are independent of $a$. This is why a vanishing fraction of removed nodes alone would not have justified the proof.

Choose a fixed site with $\Re p>\max(b,\Theta-\xi_a/2,\Theta-a)$ by the supremum property. Combining with (3), the retained maximum of $|f|$ is at least $\exp((\Theta-a-C_2a)T-o(T))$, uniformly over the deleted sets. Let $a$ decrease to zero after the lower limit in $T$. Absolute summability gives the opposite inequality. This proves (2), and then (1).

## 4. A quantitative form and the remaining work

More generally, at fixed positive displacement the same proof works with any $0<W(T)\le1$ and any omission budget $m(T)$ satisfying $T^\delta W(T)\to\infty$ and $m(T)=o(T^{1+\delta}W(T))$, for one admissible $\delta$ from §2. The displayed universal choices avoid specifying $\Theta$ or any zero-density exponent in the test. The derivation uses the original detector and the density estimate. The two-vector native determinant route is separate.

In finite terms, (1) asks for every $\epsilon>0$ and every lower horizon for a later block in which at most $m(T)$ nodes have $1+Z_n^*>e^{\epsilon u_n}$. A proof of this count must include the complete shifted forcing and inverse term. The refined estimate in SchurBounds still allows exponential growth. The reduction and estimates in this note are on paper with no Lean replay.
