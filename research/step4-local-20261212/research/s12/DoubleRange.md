# Square-root comparison through the square of the conductor scale

**S1/S2 · moving auxiliary primes · paper argument**

Put $M=18480$, $A=1/\varphi(M)$, $\mathcal D(D)=\{D\le d\le2D:\ d\text{ prime},\ d\equiv9239\bmod M\}$. Let $R_d$ be the original signed ramp. Let $R_*$ be the corresponding untwisted progression ramp, obtained by using $\lambda_*(n)=\mathbf1_{n\equiv1\bmod M}\Lambda(n)$ in place of $\lambda_d(n)=\lambda_*(n)(1-(n/d))$. In each case subtract $A\log x$ and the constant $C_i$, where $\sum \lambda_i(n)n^{-s}=A/(s-1)+C_i+A+O_i(s-1)$ near 1. This agrees with [Step 4 Advances, Prime §1](../../advances/proofs/Prime.md).

**Result.** For every fixed $\varepsilon>0$ there is $\nu>0$ such that outside $O_\varepsilon(D^{1-\nu})$ primes of $\mathcal D(D)$ one has
$$
 \boxed{\quad\sup_{2\le x\le D^2}\sqrt x\,|R_d(x)-R_*(x)|\ll_\varepsilon D^\varepsilon.\quad} \tag{1}
$$
This extends the individual comparison in Prime §2 from $D$ to $D^2$. No mean-square claim at this longer range is made. The common progression error remains present, and the horizon is bounded for each fixed $d$.

## 1. A density estimate up to height $D$

For $0<s<1/2$ let $\delta_s=s/(1-s)$. Sum over nontrivial zeros of the twisted family $L(\cdot,\xi\chi_d)$, $\xi\bmod M$, $\chi_d=(\cdot/d)$, counting multiplicities. We show for $2\le T\le D$ and any $\epsilon>0$
$$
 \sum_{d\in\mathcal D(D)}
 \#\{\rho:\ \Re\rho\ge1/2+s,\ |\Im\rho|\le T\}
 \ll_{s,\epsilon} T D^{1-\delta_s+\epsilon}. \tag{2}
$$
It suffices to treat one primitive inducing character $\xi_0$ of fixed conductor $f\mid M$. The primitive twist $\psi=\xi_0\chi_d$ has conductor $q=fd$ and is nonprincipal. Removed Euler factors have no zeros in the open critical strip. Its parity $\kappa\in\{0,1\}$ is constant as $d$ varies.

The sieve input is [Heath-Brown's quadratic large sieve as stated by Liu, (2)](https://arxiv.org/pdf/2505.09637#page=1). For coefficients $b_n$ independent of $d$, supported up to $K$,
$$
 \sum_{d\in\mathcal D(D)}
 \left|\sum_n b_n\chi_d(n)\right|^2
 \ll_\epsilon (DK)^\epsilon(D+K)
 \sum_{mn=\square}|b_m b_n| . \tag{3}
$$
For $|b_n|\le n^{-1/2}$ the final sum is $O(\log^3(2K))$ by grouping $n=r l^2$ by squarefree $r$. On $(K,2K]$, with $|b_n|\le\tau(n)n^{-1/2-s}$, the bound is $O_\epsilon(K^{-2s+\epsilon})$ by the divisor bound. Factors of $\log n$ are harmless by shrinking $\epsilon$.

### Critical-line mean square

For $|t|\le2D$ and $H=\lfloor D\rfloor$, put $P(w,\psi)=\sum_{n\le H}\mu(n)\psi(n)n^{-w}$. Then
$$
 \sum_d\big(|P(1/2+it,\psi)|^2+|L(1/2+it,\psi)|^2\big)
 \ll_\epsilon D^{1+\epsilon}. \tag{4}
$$
The first term follows from (3). For the second let $w=1/2+it$. Start with the integral of $L(w+z,\psi)e^{z^2}D^z/z$ on $\Re z=C>2$, divided by $2\pi i$. Move to $-C$ and take the residue at zero. In the second integral change $z$ to $-z$ and use the primitive functional equation
$$
 L(w-z,\psi)=\omega_\psi(q/\pi)^{1/2-w+z}
 \frac{\Gamma((1-w+z+\kappa)/2)}{\Gamma((w-z+\kappa)/2)}
 L(1-w+z,\bar\psi),\qquad |\omega_\psi|=1.
$$
This expresses $L(w,\psi)$ as the sum of two integrals on $\Re z=C$ with Dirichlet series absolutely convergent. Polynomial strip bounds for this shift also follow from periodicity on $\Re s\ge1/4$ and the functional equation on the left. The Gaussian factor ensures decay.

On $\Re z=c>0$ the gamma ratio is $O_c((1+|t|+|\Im z|)^c)$ by Stirling's formula and boundedness on compact sets. Fix a small $\tau>0$ and truncate both series on the initial line at $K=\lceil D^{1+\tau}\rceil$. With $|t|\le2D$ the tails cost $O_C(D^C K^{1/2-C})$, which is $O_\tau(D^{-3})$ for sufficiently large fixed $C$. Here $q/D$ is bounded and the Gaussian absorbs the remaining polynomial in $\Im z$.

Move both finite integrals to $\Re z=\tau$. No numerator gamma pole is crossed. Apart from the finite polynomials, the weights in absolute value are bounded uniformly in $d$ by $O_\tau(D^\tau e^{-(\Im z)^2}(1+|\Im z|)^\tau)$. The coefficients in each polynomial take out $\chi_d(n)$ and have modulus $\le n^{-1/2}$. Apply (3) at each integration point and the integral triangle inequality in $\ell^2(d)$. This gives the desired bound by making $\tau$ and the sieve loss small enough.

### Detection with the short inverse

For a zero $\rho=\beta+i\gamma$ counted in (2), put $U=D^{1/(1-s)}$, $b(n)=\sum_{l\mid n,\ l\le H}\mu(l)$. Mellin inversion and a shift to $\Re z=1/2-\beta$ give
$$
 e^{-1/U}+\sum_{n>H} b(n)\psi(n)n^{-\rho}e^{-n/U}
 =
 \frac1{2\pi i}\int_{(1/2-\beta)}
   L(\rho+z,\psi)P(\rho+z,\psi)\Gamma(z)U^z\,dz .
$$
Indeed $b(1)=1$ and $b(n)=0$ for $1<n\le H$. The zero cancels the gamma pole at zero. The new line stays a distance at least $s$ from it. Its contribution is bounded by
$$
 C_s U^{-s}\int_{\mathbb R}
  |LP(1/2+it,\psi)| e^{-c|t-\gamma|}\,dt \tag{5}
$$
for absolute $c>0$, with $LP$ denoting the product.

For each primitive twist there are $O(\log(q(2+|v|)))$ nontrivial zeros with ordinates in $[v,v+1]$. For example, apply Jensen from $2+i(v+1/2)$ with radii $9/4$ and $5/2$. The inner disk covers the required strip band, the center logarithm is bounded by the Euler series, and the maximum is polynomial in $q(2+|v|)$ by the preceding strip bounds. Thus summing (5) over such zeros with $|\gamma|\le T$ costs at most
$$
 O_{s,\epsilon}( U^{-s} T D^{1+\epsilon}).
$$
Here the sum of the exponential weights is $O(\log(2D)e^{-c'(|t|-T)_+})$ by the band estimate. Apply (4) and Cauchy–Schwarz up to $2D$. Beyond that, $T\le D$ makes the tail negligible by periodicity and the trivial bound for $P$. This already proves (2) for the zeros with integral of modulus at least $1/3$.

All other zeros have a sum over $H<n\le U D^\tau$ of modulus $\gg1$ for large $D$, since the exponential tail is negligible and $|b(n)|\le\tau(n)$, where $\tau(n)$ is the divisor function and $\tau$ the small fixed truncation exponent. On each dyadic block $(K,2K]$ starting at $H$ one can remove the factor $n^{1/2+s-\beta}e^{-n/U}$ by partial summation, paying at most the maximum of the prefix sums of
$$
 b(n)\xi_0(n)\chi_d(n)n^{-1/2-s-it}
$$
at $t=\gamma$. Partial last blocks can be truncated by setting coefficients to zero.

For precision about these maxima, a prefix is a disjoint union of $O(\log D)$ nodes of a binary interval tree, at most one per level. Its squared modulus is at most that logarithmic factor times the sum of squared moduli over every node. For each node polynomial $F_d$, the elementary one-dimensional Sobolev estimate bounds $|F_d(\gamma)|^2$ by a constant times $\int_{\gamma-1}^{\gamma+1}(|F_d|^2+|F'_d|^2)dt$. At most $O(\log D)$ such integration intervals overlap for each character by the unit-band bound, including multiplicities. Apply (3) at each $t$. At a fixed tree level the square-product sums add to at most the full square-product sum since the nodes are disjoint. The derivative costs a logarithm. Cauchy–Schwarz over the blocks and absorption of logarithms give the count
$$
 \ll_{s,\epsilon} T D^\epsilon
     \max_{H\le K\le U D^\tau} (D+K)K^{-2s}
 \ll_{s,\epsilon} T D^\epsilon (U D^\tau)^{1-2s}.
$$
Since $U^{1-2s}=D^{1-\delta_s}=D U^{-s}$, taking all intermediate losses and $\tau$ small enough proves (2).

## 2. Passing from counts to weighted mass

Fix a small $\alpha\in(0,1/8)$. Take all $s=l\alpha<1/2$, $l$ a positive integer, and all dyadic $2\le T\le D$. Include also $T=D$. By (2) and Markov's inequality, outside $O_\alpha(D^{1-\alpha/2})$ primes simultaneously for all these pairs one has
$$
 \#\{\rho:\beta\ge1/2+s,\ |\gamma|\le T\}
 \le T D^{-\delta_s+\alpha}.
$$
For example use loss $\alpha/4$ in (2), then absorb the logarithmic number of choices. Since $\delta_s>\alpha$, the count is zero for $T=2$ once $D$ is large. It is also zero whenever $T<D^{\delta_s-\alpha}$. A dyadic sum therefore gives
$$
 \sum_{\substack{\beta\ge1/2+s\\2<|\gamma|\le D}}
   \frac1{\gamma^2}
 \ll_\alpha D^{-2\delta_s+2\alpha}. \tag{6}
$$
For the final partial dyadic band use the count at $D$ and lower endpoint at least $D/2$. The absolute mass above $D$, with no restriction on real part, is $O(\log(2D)/D)$ by the unit-band estimate. These estimates concern twisted occurrences only.

## 3. The actual centering and the range

From [Continuation S12 (3)](../../advances/study/continuation/S12.md),
$$
 R_d(x)=\frac{C_d+\log d-A\log x}{x}
       +A\sum_\rho\frac{(U(\rho)-V_d(\rho))x^{\rho-1}}{\rho(1-\rho)}
$$
with $U,V_d$ total untwisted and twisted orders. For the primes retained in §2, $C_d=O_\alpha(\log(2D))$. Indeed the twisted family is zero-free in the disk about 2 of radius $2-(1/2+\alpha)$ since $T=2$ was excluded. Borel–Carathéodory for the logarithm there, using the bounded Euler logarithm at 2 and the polynomial upper bound, followed by Cauchy's derivative estimate at 1 gives this bound for all twisted logarithmic derivatives. The untwisted regularized terms are fixed.

The corresponding untwisted formula is
$$
 R_*(x)=A\sum_{\rho}\frac{U(\rho)x^{\rho-1}}{\rho(1-\rho)}
        +O_M((1+\log x)/x).
$$
For clarity, invert each primitive logarithmic derivative with the ramp multiplier $x^{s-1}/(s(s-1))$, shifting to $-1/2$. At 1 the residue supplies the logarithm and the specified Laurent constant after subtracting the pole coefficient. At 0 the possible double pole costs $O_M((1+\log x)/x)$. The new vertical line costs $O_M(x^{-3/2})$ by the primitive functional equation and Stirling's formula. On selected horizontal lines the logarithmic derivatives cost $O_M(T)$, as in S12 §2 with the functional equation used to the left of $1/16$, so the horizontal integrals vanish. For imprimitive characters each deleted Euler factor removes a weighted geometric series of prime powers of a fixed prime dividing $M$. After the constant at 1 is adjusted, the omitted tail in the $1/n$ term is $O_M(1/x)$ and the accumulated $1/x$ term costs $O_M((1+\log x)/x)$. This justifies subtracting the two zero expansions with precisely the project normalization.

In the twisted sum the zeros with $\beta<1/2+\alpha$ have total reciprocal mass $O_\alpha(\log(2D))$. At low height, reflection and conjugacy exclude $\beta<1/2-\alpha$ as well, keeping both denominator factors away from zero. At higher heights use the unit-band estimate. After multiplying by $\sqrt x$, this part costs $O_\alpha(D^{2\alpha}\log(2D))$ on $2\le x\le D^2$. Above height $D$ even the crude factor $x^{1/2}\le D$ costs just a logarithm after summation. The remaining slabs $1/2+s\le\beta<1/2+s+\alpha$ contribute by (6) at most
$$
 C_\alpha D^{2s+2\alpha-2\delta_s+2\alpha}\le C_\alpha D^{4\alpha}.
$$
Summing the fixed number of slabs and taking $4\alpha<\varepsilon$ proves (1).

## 4. Consequence for the full positive window

Take $D=Y^{3/4}$, so $[Y,Y^{3/2}]\subset[2,D^2]$. By the Lipschitz property of positive part and the triangle inequality,
$$
 \left|\sqrt{E_d(Y)}-\sqrt{E_*(Y)}\right|
 \ll_\varepsilon D^\varepsilon\sqrt{\log Y}
$$
for every retained $d$. In particular if $\Theta_*$ is the supremum of real parts of nontrivial untwisted zeros, for every $\epsilon>0$ and sufficiently large $Y$,
$$
 \left|\frac{\log(1+E_d(Y))}{\log Y}-3(\Theta_*-1/2)\right|<\epsilon
$$
outside $O_\epsilon(D^{1-\nu})$ primes, with some $\nu>0$. Use the untwisted baseline in Prime (10) and take the approximation loss sufficiently small, below the positive baseline exponent for the square root if that exponent is positive. One can separately impose any finite list of fixed twist-avoidance rectangles by (2).

Thus a moving prime on the square-root-of-the-endpoint scale already sees the common untwisted exponent on this complete window. The conclusion is an individual estimate for most primes on their own conductor scale. The full selected targets still ask for one fixed prime before all lateness bounds. Nor does (1) make the untwisted progression error small.
