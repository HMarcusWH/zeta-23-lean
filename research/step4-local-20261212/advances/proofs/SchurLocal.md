# Fixed-width tests on the original cubic-root Schur nodes

**C-Schur · an improvement to the growing-window criterion**

Adopt the exact phase, detector, padding, shift scan and notation of [Schur §§4–5](../study/continuation/Schur.md). In particular $u_j=j^{1/3}$, $Q_\sigma$ is the energy of the original padded detector and $\Theta=\sup_\rho|\Re\rho-1/2|$ is the maximal displacement in the supremum sense. Retain the off-line coefficients, Gevrey bound and padding estimate there from the C-Schur paper (not included). Thus
$$
 Q_\sigma(u)=E_\sigma(u)+O_B(e^{-Bu}),\qquad
 E_\sigma(u)=A_0+\sum_w a_{\sigma,w}e^{wu}
$$
for every fixed $B>0$, with absolutely summable coefficients on distinct sites $w=\rho-1/2$. All off-line coefficients are nonzero and the expansion is real with conjugation symmetry.

When $\Theta>0$ define
$$
 S_*=\sum_{\Re w=\Theta,\ \Im w>0}\frac{\pi}{\Im w}
$$
on distinct sites. Use $S_*=0$ if $\Theta=0$ or the positive supremum is unattained. Then $S_*<\infty$. For **any fixed width** $W>S_*$, fixed phase and either fixed sign $\tau=\pm1$,
$$
 \boxed{\quad\lim_{T\to\infty}
 \max_{T\le u_j\le T+W}
 \frac{\log(1+[\tau Q_\sigma(u_j)]_+)}{u_j}=\Theta .\quad} \tag{1}
$$
With $|Q_\sigma|$ in place of the positive part, **every** $W>0$ works. If $\Theta>0$ is attained and $W>S_*$, a positive fraction of the nodes in every sufficiently late block reach $\tau Q_\sigma(u_j)\ge c e^{\Theta T}$ for some fixed $c>0$. Each sign may use different nodes. The width $S_*$ is a sufficient threshold. Optimality is not asserted.

## 1. Smoothing on the physical nodes

For any small fixed $0<s<\min(1,W/4)$ take [Grid §2](../study/continuation/Grid.md)'s density $\psi$ with $s$ in place of $s_0$. Its transform $B_s(w)$ never vanishes at a site with positive real part, since the factors $\sinh(a_n w)/(a_n w)$ with $a_n=s/(n(n+1))$ have that property and their deviations from one are summable. Form
$$
 f(t)=\sum_{j\ge1}\frac{\psi(u_j-t)}{3u_j^2}\tau Q_\sigma(u_j).
$$
All weights are nonnegative, bounded by $C_s/t^2$ on the support, with sum bounded by a constant. For $\Theta>0$ we have for some $\xi>0$
$$
 f(t)=\tau A_0+\tau\sum_w a_{\sigma,w}B_s(w)e^{wt}
       +O(e^{(\Theta-\xi)t}). \tag{2}
$$
Here small fixed $s$ merely changes constants in [Grid §6](../study/continuation/Grid.md). For completeness the smooth product $F(u)=\psi(u-t)E_\sigma(u)$ has derivative bounds $C_s e^{\Theta t}H_s^r(r!)^2$ by the Gevrey assumption and the box product. In fact the first $c_s\sqrt{|\gamma|}$ factors of $B_s(i\gamma)$ have modulus at most $1/2$ at large height. Fourier inversion and the integral of $y^r e^{-c\sqrt y}$ give the stated order for $\psi$. Poisson summation on $F(x^{1/3})/(3x^{2/3})$, extended by zero, gives the integral in (2) as its constant term. At nonzero frequency $l$, integrate by parts $r$ times against $e^{2\pi i l u^3}$ using $F\mapsto(u^{-2}F)'$. The coefficient of $u^{j-3r}F^{(j)}$ is bounded by $\binom rj(3r)^{r-j}$ by counting derivatives hitting monomials. The mode is at most
$$
 C_s e^{\Theta t}
 \left(\frac{3r/(t-1)^3+H_s r^2/(t-1)^2}{6\pi|l|}\right)^r .
$$
Taking $r=\lfloor\alpha t\rfloor$ with small fixed $\alpha>0$ and summing proves (2). The padding error at the nodes is smaller.

## 2. A short test for the absolute value

Fix $0<b<\Theta$ with $b>\Theta-\xi$ and let $\mathcal P_b$ consist of sites with $\Re w\ge b$. By the fixed-conductor estimate [Short (2)](Short.md) for the zeta function with $v=1/2+b$, dyadic summation gives
$$
 S(b)=\sum_{w\in\mathcal P_b,\ \Im w>0}\pi/\Im w <\infty .
$$
Zeta has no real site in the open strip. These sums decrease to $S_*$ as $b\uparrow\Theta$, by convergence for any one smaller positive $b$. The contribution from outside $\mathcal P_b$ in (2) is $O(e^{bt})$.

Fix one $w_*$ of real part $\lambda>b$. On **any** interval $[t,t+l]$ of fixed length $l>0$,
$$
 \max_{0\le v\le l}|f(t+v)|\gg e^{\lambda t}. \tag{3}
$$
To see this use a complex measure on $[0,l]$ killing every exponential of $\mathcal P_b$ except $w_*$. Above a fixed height cutoff greater than $|\Im w_*|$ use for each conjugate pair the probability
$$
 \mu_w=\frac{\delta_0+e^{-(\Re w)h_w}\delta_{h_w}}
              {1+e^{-(\Re w)h_w}},\qquad h_w=\pi/\Im w\quad(\Im w>0).
$$
This kills both sites. Take the cutoff so high that the sum of these lengths is $<l/2$. Their infinite convolution exists by the absolutely bounded random sum. At $w_*$ the product is nonzero since each angle has absolute value below $\pi$ and the deviations from one are $O_{w_*}(h_w)$. For the finitely many remaining sites other than $w_*$ use separate factors $\delta_0-e^{-wh}\delta_h$ with $h>0$ small enough to have total length $<l/2$ and $0<|(w_*-w)h|<1$. Their product has nonzero transform at $w_*$. This finite-variation measure isolates a nonzero constant times $e^{w_*t}$ up to $O(e^{bt})$, proving (3). Taking $t=T+s$ and $l=W-2s$ proves the absolute version by bounded total weight and then taking the supremum over fixed sites. No estimate for the spacing of high zeros is used.

## 3. Either sign in the same fixed width

Choose $s$ so that $W-2s>S_*$ and then $b$ sufficiently close to $\Theta$ that $S(b)<W-2s$ and $b>\Theta-\xi$. Convolve the probabilities $\mu_w$ of §2 over **all** upper sites in $\mathcal P_b$. This probability is supported in $[0,S(b)]$ and kills all the high-real-part exponentials. Convolve once more with a fixed continuous probability density supported on $[0,W-2s-S(b)]$. The resulting density $p$ is continuous, nonnegative, has integral one and consequently is bounded below by a positive constant on a subinterval of positive length. In particular no flat plateau covering the entire original support is required.

For $t=T+s$,
$$
 \int p(v)f(t+v)\,dv=O(e^{bt}).
$$
To obtain a lower bound for the corresponding integral of $|f|$, use the complex measure of §2 with support length less than half the positive subinterval. Translate its start through the first half of that subinterval. Each translated integral has modulus $\gg e^{\lambda t}$ uniformly since the shifts are bounded. Integrate their absolute values over the starts, use the triangle inequality and then Fubini with the variation measure. The result is at most a fixed multiple of the integral of $|f|$ on the positive subinterval. Thus $\int p(v)|f(t+v)|\,dv\gg e^{\lambda t}$. The identity $2[f]_+=|f|+f$ gives this lower bound for the positive part as well. Since the sample weights are nonnegative and have bounded sum, the positive sample maximum is $\gg e^{\lambda T}$. Let $\lambda$ approach the supremum. The upper bound and the case $\Theta=0$ follow from absolute summability and padding. This proves (1).

At attainment use $\lambda=\Theta$ without any limiting loss. Each sample has magnitude $O(e^{\Theta T})$ on the block. Each contributes weight at most $C/T^2$ after integrating against $p$. Splitting off the samples below $ce^{\Theta T}$ for sufficiently small fixed $c>0$ therefore leaves $\gg T^2$ samples above the threshold. The whole block has $3WT^2+O_W(T)$ nodes, proving the positive proportion.

## 4. Consequence for the actual loss

Use [Schur §5](../study/continuation/Schur.md)'s first admissible shift among the prescribed $k=\lceil cL/\log L\rceil$ shifts, for any fixed $c>0$, $N=\lceil L^4\rceil$, $g=1$, and the same phase. Write $Z_j$ for the positive loss there, with zero on an empty scan. Under positive displacement the eventual successful scan and the lower estimate $Z_j\ge -Q_\sigma(u_j)-6(N-1)$ give a liminf at least $\Theta$ on **every fixed block width** $W>S_*$. Under RH all scans are empty. Consequently the following is equivalent to RH without knowing the threshold width in advance:
$$
 \text{For every positive integer }W,\qquad
 \liminf_{T\to\infty}\ \max_{T\le u_j\le T+W}
       \frac{\log(1+Z_j)}{u_j}=0.
$$
The lateness subsequence may depend on $W$. At an unattained positive supremum even width one would fail. At an attained supremum one sufficiently wide fixed block contains a positive proportion of violations. The missing arithmetic upper for the real loss remains necessary.
