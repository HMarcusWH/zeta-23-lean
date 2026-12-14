# One comparison of positive integers

The only inputs in the test below are multiplication, addition, least common multiples and a binary shift. There is no prescribed fitted slope, zero height or tolerance parameter. Its proof uses the actual zeta explicit formula. The word “every” in (1) is equivalent to “arbitrarily large” in the same display. This is a reduction. We lack an independent proof of the inequality for an unbounded sequence.

## 1. Statement

Put $L_0=A_0=1$, $U_0=0$ and, for $n\ge1$, compute
$$
 L_n=\operatorname{lcm}(n,L_{n-1}),\qquad A_n=L_{n-1}A_{n-1},
 \qquad U_n=L_{2n-2}L_{2n-1}U_{n-1}+A_n^4 .
$$
The $L$ and $A$ arrays may be computed first. In particular $A_1=1$. Then RH is equivalent to
$$
 \boxed{ U_{m^2}\le 2^{\lfloor m^3/2\rfloor} A_{2m^2}
                      \quad\text{for every integer } m\ge1.}        \tag{1}
$$
In the notation of [Prediction](../local/proofs/Prediction.md), RH is $D=0$ by reflection. Thus (1) is a test of the missing spectral upper in different variables.

Write $\delta_*=\sup_\rho(\Re\rho-1/2)$ over nontrivial zeros. If $\delta_*>0$, the failure of (1) is eventual, with
$$
 \log(U_N/A_{2N})=N^{3/2+\delta_*+o(1)}.                          \tag{2}
$$
This is an ordinary limit of exponents, with no rightmost zero assumed. The proof will show the same rate for the maximum of either sign of $\log(A_n^4/A_{2n})$ over just the last part $N/(10\log N)\le n\le N$. In particular the always positive summation in (1) does not hide a choice of sign depending on the zeros.

## 2. Passing from the exact integers to a continuous sum

By prime factorization $\log L_n=\psi(n)$ where $\psi(x)=\sum_{k\le x}\Lambda(k)$. Hence for
$$
 I(x)=\int_1^x\psi(v)\,dv,\qquad J(x)=4 I(x)-I(2x)
$$
one has $I(n)=\log A_n$ exactly. Since $A_{2n}/A_{2n-2}=L_{2n-2}L_{2n-1}$, the recurrence gives
$$
 U_N/A_{2N}=\sum_{n=1}^N \exp J(n).                              \tag{3}
$$
In particular its log lies between the largest $J(n)$ and that value plus $\log N$.

For $x\ge1$ the once integrated formula is
$$
 I(x)=\frac{x^2}{2}-\sum_\rho\frac{x^{1+\rho}}{\rho(1+\rho)}
       -x\log(2\pi)+C-\sum_{k\ge1}\frac{x^{1-2k}}{2k(2k-1)} .
 \tag{4}
$$
All zeros in sums are counted with multiplicity unless specified. For $x>1$ integrate $-(\zeta'/\zeta)(s)x^{s+1}/(s(s+1))$ on the vertical line at 2 with measure $ds/(2\pi i)$. Mellin inversion gives the sum of $\Lambda(n)(x-n)$ for $n\le x$. Shift first to a fixed negative odd integer below $-1$. The horizontal edges vanish along the separated heights from [the sieve argument §3](entropy.md), by the same Hadamard difference estimate on each fixed strip. On $\Re s=-2j-1$ the functional equation bounds the logarithmic derivative by $O(\log(2+j+|\Im s|))$ uniformly for $j\ge1$ since the trivial zeros stay separated. The new vertical integral vanishes as $j\to\infty$. The pole at 1 supplies the quadratic term and the residue at 0 uses $\zeta'/\zeta(0)=\log(2\pi)$ from the functional equation. The pole of the rational factor at $-1$ gives the constant $C$. The remaining residues give the two displayed sums. The unit count implies absolute and compact uniform convergence down to $x=1$, where $I(1)=0$.

## 3. The direction with an explicit constant

Assume RH. By the logarithmic derivative identity in [Sphere §2](../local/proofs/Sphere.md),
$$
 \sum_\rho \frac1{|\rho(1+\rho)|}
 \le\sum_\rho\frac1{|\rho|^2}
 =2+\gamma_E-\log(4\pi)<0.047 .
$$
For example $\gamma_E<H_{1000}-\log 1000<0.57772$ by the decreasing harmonic approximants and $\log(4\pi)>2.5309$. Elementary bounds listed here can be verified by the positive series for $2\operatorname{arctanh}$ as in [the controls](checks.py). At $x=1$ the last sum in (4) is $\log2$. Thus $C\le\log(2\pi)-1/2+0.047+\log2<2.1$.

The quadratic part cancels in $J$ and the trivial zero contribution is nonpositive. For $x\ge2$ the linear and constant terms also sum to a negative quantity since $3C-2x\log(2\pi)<0$. Consequently
$$
 J(n)\le (4+2^{3/2})\cdot 0.047\, n^{3/2}
          <0.47(\log2)n^{3/2}
$$
for $n\ge2$, and $J(1)=0$. For $m\ge7$ we have $2\log_2 m+1\le0.03m^3$ by the value at 7 and differentiation. Equation (3) therefore implies (1). For $m=1,\ldots,6$ it follows by direct integer calculation, reproduced in [checks.py](checks.py). This uses no numerical verification of any zero.

## 4. Both signs when a site is displaced

In this section assume $\delta_*>0$. For $u\ge0$ equation (4) gives
$$
 e^{-3u/2}J(e^u)=V(u)+O(e^{-u/2}),\qquad
 V(u)=\sum_{\rho\ {\rm distinct}} c_\rho e^{(\rho-1/2)u},\qquad
 c_\rho=-\frac{m_\rho(4-2^{1+\rho})}{\rho(1+\rho)} .
$$
Here $m_\rho$ is the multiplicity. Every coefficient is nonzero since $\Re\rho<1$. The series is absolutely convergent at every real argument and $|V(u)|\ll e^{\delta_*|u|}$. In particular $|J(x)|\ll x^{3/2+\delta_*}$.

Fix any site $w=\rho-1/2=\delta+i\gamma$ with $\delta>0$ and $\gamma>0$. Use the positive probability densities $p_\pm$ constructed in [Theta §3](../local/proofs/Theta.md) for this pair and its full multiplicity. Their bilateral transforms vanish at all sites except this conjugate pair and take opposite nonzero values there. In detail the base density $p$ has transform $\xi(1/2+z)/\xi(1/2)$. Dividing that transform by $((z-w)(z-\bar w))^{m_\rho}$ gives a real inverse $q$ bounded by a constant times $p$ by outward integration at each tail. Subtract its mass times $p$ and add or subtract a sufficiently small fixed multiple of this zero-mass function from $p$. This gives the two densities with $p/2\le p_\pm\le3p/2$.

Absolute convergence permits integration, yielding
$$
 \int p_\pm(v)V(t+v)\,dv = \pm 2\Re(B_w e^{wt}),\qquad B_w\ne0 .
$$
Let $r=\tfrac12\log(2\log N)$ and take $t$ in $[\log N-r-1,\log N-r]$ to give absolute cosine one. Every positive ordinate exceeds four by Sphere §2. Since $p(v)\ll e^{9|v|/2-\pi e^{2|v|}}$ on the tails, truncating to $|v|\le r$ costs $O(N^{1/2}(\log N)^2 N^{-2\pi})$ using the growth bound for $V$. Thus each sign of $V$ reaches at least $c_w e^{\delta t}$ there. For $x=e^{t+v}$ the range is $N/(2e\log N)\le x\le N$. Restoring $J$ proves, for each sign, a lower bound $\gg_w (N/\log N)^{3/2+\delta}$ for its signed maximum. Passing to $\lfloor x\rfloor$ costs $O(N\log N)$ by the elementary bound for $\psi$, and the rounded point remains in $[N/(10\log N),N]$ for large $N$.

Taking the supremum of the resulting lower exponents and using the upper just proved yields (2) by (3). In particular no infinite subsequence in (1) can survive even one off-line zero. Proving the comparison on such a subsequence by any independent means remains the arithmetic content of this criterion.
