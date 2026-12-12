# Exact energy of the fixed signed-comb test

Use the single $m=4$ seed and the physical vectors from RotatedComb §5. This calculation gives an exact dichotomy for the phase average. The normalization is independent of which zeta zeros are on the critical line. The proof does not furnish the small side of the dichotomy unconditionally.

## 1. Rate and leading constant

For $B_4(z)=\sum_{k=4}^{12}a_k z^k$ and $V_L$ as above write
$$
 E_L=\frac1{16L}\sum_{j=0}^{16L-1}
      |V_L(2\pi j/(16L))|^2,\quad
 R=\max_w |q(w)|,\quad M=B_4(-R).
$$
The maximum is attained since $R=1$ throughout the line case, and otherwise $R>1$ while $|q(w)|\to1$ at high ordinates. Put $p_k=|a_k|R^k/M$ and $\sigma^2=\sum k^2p_k-(\sum kp_k)^2>0$. These are probabilities with consecutive support. Then
$$
 \boxed{\displaystyle
 \lim_{L\to\infty} \frac{\sqrt L}{M^{2L}} E_L
 =\frac{1}{2\sqrt\pi\,\sigma}\sum_{|q(w)|=R}|C_w|^2 .}
$$
In the off-line case $M>1$ and the constant is strictly positive by the visibility of the leading sites. Under RH, $M=1$ and $\sigma^2=\sum_{r=0}^3(1+\cos(\pi r/8))^{-1}$. Thus the genuinely missing upper can equivalently be taken as $E_L\le1$ at arbitrarily late integers, or the much sharper $E_L=O(L^{-1/2})$ on any unbounded subsequence. Neither assertion needs a verified height to imply RH.

## 2. Proof

Since $V_L$ uses frequencies $4L,\ldots,12L$, finite Parseval identifies $E_L$ with the continuous phase average using normalized measure $d\theta/(2\pi)$. Subtracting the truncation in (1) of RotatedComb changes the phase function by at most $S\epsilon^{4L}$. After division by $M^L$ the change is exponentially small. In the off-line case all sites below the largest radius give total normalized error $O(S(R'/R)^{4L})$, for $R'<R$ bounding those radii. All normalized sums are bounded by $S$ before the cutoff, so these changes are negligible even after multiplying the energy by $\sqrt L$.

Let $\phi(x)=\sum_{k=4}^{12}p_k e^{ikx}$. The normalized contribution of a tied site $w$ is $C_w\phi(\theta-\theta_w)^L$ where $e^{i\theta_w}q(w)=-R$. The angles $\theta_w$ are distinct modulo $2\pi$ because $q$ is injective. Since the support of $p$ contains consecutive integers, $|\phi|=1$ only at zero modulo $2\pi$. Near zero,
$$
 |\phi(x)|^2=1-\sigma^2 x^2+O(x^4).
$$
Outside a fixed neighborhood its modulus is bounded away from one. Inside a sufficiently small neighborhood use $|\phi|^{2L}\le e^{-L\sigma^2x^2/2}$ and substitute $y=\sqrt L x$. Dominated convergence gives
$$
 \sqrt L\int_{-\pi}^{\pi}|\phi(x)|^{2L}\frac{dx}{2\pi}
 \longrightarrow \frac{1}{2\sqrt\pi\,\sigma}.
$$
For each pair of distinct centers, the product of the two moduli has supremum strictly below one by compactness, so its integrated $L$-th power times $\sqrt L$ tends to zero. Cauchy–Schwarz in the ordinary angle integral bounds every such scaled correlation by the preceding diagonal integral times $\sqrt L$, uniformly bounded. The absolutely summable double series of weights $|C_w C_{w'}|$ justifies passing the limit through the sum, including infinitely many arbitrarily close angles under RH. Finally at $R=1$ the probability generating function is the product of a deterministic shift and four quadratics with masses proportional to $(1,2c_r,1)$. Their variances add to the stated value.

## 3. A finite checkable envelope

The actual coefficients of $B_4^L$ have squared sum at most
$$
 \int_{-\pi}^{\pi}\cos^{4L}(x/2)\frac{dx}{2\pi}
 =16^{-L}\binom{4L}{2L},
$$
using just the $r=0$ factor in $B_4(-e^{ix})$, with the other factors bounded by one. Therefore
$$
 E_L\le \max_{4L\le k\le12L}|W(u_k,g)|^2\,16^{-L}\binom{4L}{2L}.
$$
Under RH the maximum modulus is less than $.002$. For $12L\le10^{27}$ the same bound follows from the separately verified height input and the uniform $0\le b\le1$ estimates of [Cayley §5](../research/det2/Cayley.md), now at $b=0$. Hence
$$
 E_L<4\cdot10^{-6}\,16^{-L}\binom{4L}{2L}
 \qquad(1\le L\le\lfloor 10^{27}/12\rfloor).
$$
This finite range extends to every $L$ if RH is assumed. The estimate alone supplies no arbitrarily large successes.
