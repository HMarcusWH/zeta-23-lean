# The exact integer boundary form and its signed tail

This is a calculation with the unmodified integer lattice. It gives a sign at every sufficiently large integer sample, a limiting mass $1/8$ for the whole signed tail, and an exact description of the term still needed at the central dilation. No estimate for a perturbed fractional part is used.

## 1. The lattice equation and Poisson duality

Let $\rho=\beta+i\gamma$ be a nontrivial zeta zero. For $x>0$ define
$$
 f_\rho(x)=x^{-\rho}\sum_{n\le x}' n^{\rho-1}-\frac1\rho .
$$
A prime on a summation sign gives half weight to an endpoint. Equivalently we take midpoint values at jumps. For integrals this choice is immaterial. We use $L^2(0,\infty;dx)$ with the inner product linear in the first entry. The lattice gives three compatible identities.
$$
 \begin{aligned}
 (x\partial_x+\rho) f_\rho &= \sum_{n\ge1}\delta_n-1,\\
 \int_0^\infty f_\rho(x)x^{-s}\,dx &= \frac{\zeta(s)}{s+\rho-1}
                 &&(0<\Re s<1),\\
 \widehat f_\rho&=-f_{1-\rho},\qquad
 \int_0^\infty f_\rho(x)\,dx=\frac1{2(1-\rho)}.
 \end{aligned} \tag{1}
$$
In the Fourier identity take even extensions and the transform with kernel $e^{-2\pi i x\xi}$. The final integral is an ordinary improper integral.

Indeed the jump at $n$ is $1/n$, which proves the first equation distributionally. Euler summation and $\zeta(1-\rho)=0$ give
$$
 f_\rho(x)=\frac{b(x)}x+O_\rho(x^{-2})\quad(x\ge1),
 \qquad b(x)=\tfrac12-\{x\}\ (x\notin\mathbb Z),\quad b(n)=0.
$$
This gives square integrability and convergence of the Mellin integral down to $\Re s>-1$ at infinity by the bounded primitive of $b$. On $[1,\infty)$ first integrate the partial sum term at $\Re s>1$ and subtract the constant term. Continuing and adding the integral on $(0,1)$ gives (1), with the removable value at $s=1-\rho$. At $s=0$ use $\zeta(0)=-1/2$. For the Fourier identity, even Fourier transformation sends the Mellin transform $G(s)$ on the critical line to $\chi(s)G(1-s)$, where $\chi(s)=2(2\pi)^{s-1}\Gamma(1-s)\sin(\pi s/2)$. This follows from the cosine integral on smooth test functions and then by Plancherel. The zeta functional equation gives the asserted minus sign.

For a positive rational $q$ write
$$
 t_q(f)=\int_0^\infty f(x)\,dx -q\sum_{n\ge1} f(qn).
$$
For $f=f_\rho$ the series converges, since the midpoint sawtooth $b(qn)$ is periodic with zero mean. For two zeros $\rho,\nu$ one has the exact boundary identity
$$
 (\rho+\bar\nu-1)\int_0^\infty f_\rho(qx)\overline{f_\nu(x)}\,dx
   =-q^{-1}t_q(f_\rho)-\overline{t_{1/q}(f_\nu)}.             \tag{2}
$$
To verify this without any interchange of conditional sums, integrate the product rule for $x f_\rho(qx)\overline{f_\nu(x)}$ on a finite interval. At simultaneous jumps the change of a product equals the first change times the second midpoint plus the second change times the first midpoint. The dilated source is $q^{-1}\sum_n\delta_{n/q}-1$. The boundary term vanishes at both ends in the limit by the displayed asymptotic and constancy near zero.

Taking $\nu=1-\bar\rho$ gives the lattice Poisson identity including its midpoint convention. Taking $\nu=\rho$ at $q=1$ gives the central sign.
$$
 \boxed{\quad
 t_q(f_\rho)=-q\,t_{1/q}(f_{1-\rho}),\qquad
 \Re t_1(f_\rho)=(1/2-\beta)\|f_\rho\|_2^2.
 \quad}                                                       \tag{3}
$$
The second formula uses the squared norm on the actual half-line. In particular it cannot be replaced by zero merely from Poisson duality. That duality pairs opposite displacements, which give opposite real parts.

## 2. A sign on every integer sample past the frequency threshold

Suppose $\gamma\ge10^{12}$. For **every** integer $n$ with $2\pi n\ge\gamma$,
$$
 \boxed{\quad
 -\Re f_\rho(n)\ge \frac1{100\sqrt\gamma}
       \exp\left(-(2\pi n-\gamma)\sqrt{3.1/\gamma}\right)>0 .
 \quad}                                                       \tag{4}
$$
The estimate is uniform for $0<\beta<1$. The high threshold is convenient for clean constants. Negative ordinates follow by conjugation.

Put $a=1-\beta$, $p=2\pi n$, $\theta=\arctan u$, $v=\tfrac12\log(1+u^2)$ and $d=p-\gamma$. The Abel–Plana formula at an integer gives
$$
 f_\rho(n)=-2\int_0^\infty
 \frac{(1+u^2)^{-(a-i\gamma)/2}\sin((a-i\gamma)\arctan u)}
      {e^{p u}-1}\,du.                                      \tag{5}
$$
For a derivation set $b_0=1-\rho$. The gamma integral for the Hurwitz zeta $\zeta(b_0,n)$, initially for $\Re b_0>1$, splits into $n^{1-b_0}/(b_0-1)$, $n^{-b_0}/2$, and the integral with kernel
$$
 (1-e^{-t})^{-1}-t^{-1}-1/2
       =2\int_0^\infty\frac{\sin(t y)}{e^{2\pi y}-1}\,dy .
$$
The last equality follows by expanding the denominator and using the partial fractions of $\coth(t/2)$. The remaining integral is absolutely justified for $\Re b_0>0$ by $|\sin(ty)|\le ty$. Integrating first in $t$ gives the factor $(n^2+y^2)^{-b_0/2}\sin(b_0\arctan(y/n))$. Use
$\sum_{k\le n}'k^{-b_0}=\zeta(b_0)-\zeta(b_0,n)+n^{-b_0}/2$, $\zeta(b_0)=0$ and $y=nu$. This proves (5).

In the variable $v$, write
$$
 -\tfrac12\Re f_\rho(n)
  =\int_0^\infty [A(v)\cos(\gamma v)+B(v)\sin(\gamma v)]\,dv ,
$$
$$
 A(v)=\frac{e^{(2-a)v}\sin(a\theta)\cosh(\gamma\theta)}
                 {u(e^{pu}-1)},\qquad
 B(v)=\frac{e^{(2-a)v}\cos(a\theta)\sinh(\gamma\theta)}
                 {u(e^{pu}-1)}.
$$
Both amplitudes are positive. As a function of $u$, the logarithmic derivative of $B$ is at most
$$
 \frac{2u}{1+u^2}-\frac1u
   +\frac{\gamma+1/\theta}{1+u^2}-\frac{\gamma}{1-e^{-\gamma u}}
 \le\frac{2u-\gamma u^2}{1+u^2}-\frac{\gamma}{e^{\gamma u}-1}<0.
$$
Here $\coth x\le1+1/x$, $\theta\ge u/(1+u^2)$ and $p/(1-e^{-pu})$ increases with $p$. For $u<2/\gamma$ the possible positive term is at most $1/\gamma$, while the subtracted term is at least $\gamma/(e^2-1)$. For larger $u$ the first term is nonpositive.

Pair successive positive and negative sine lobes. Retain the difference of the first two on $1/(2\gamma)\le v\le 3/(2\gamma)$. On this interval, with $u_1=u(3/(2\gamma))\le\sqrt{3.1/\gamma}$,
$$
 B(v)\ge .25\sqrt\gamma\, e^{-d u_1},\qquad
 B(v+\pi/\gamma)\le .60 B(v).
$$
For the first bound $\cos(a\theta)\ge.99$, $1-e^{-2\gamma\theta}\ge.99$, and $\gamma(u-\theta)\le\gamma u^3/3\le.01$. For the second use the expression
$$
 B(v)=\frac{e^{(2-a)v}\cos(a\theta)}{2u}
       e^{-du-\gamma(u-\theta)}
       \frac{1-e^{-2\gamma\theta}}{1-e^{-pu}} .
$$
The ratio $u(v)/u(v+\pi/\gamma)$ is at most $\sqrt{1.5/(1.5+\pi)}<.57$ by convexity of $e^{2v}-1$. All other factors in the ratio together cost at most $e^{2\pi/\gamma}/.99$. Since $\sin(1/2)>.47$, the sine integral is at least $.047\gamma^{-1/2}e^{-du_1}$.

The negative part of the cosine integral can occur only for $v\ge\pi/(2\gamma)>3/(2\gamma)$. Return to $u$ and use $\sin(a\theta)\le u$, $\cosh(\gamma\theta)\le e^{\gamma\theta}$ and $(1-e^{-pu})^{-1}\le2$ there. Its absolute cost is at most
$$
 2e^{-du_1}\int_0^\infty u e^{-\gamma(u-\arctan u)}\,du
 \le 4 e^{-du_1}\gamma^{-2/3}.
$$
Indeed $u-\arctan u\ge u^3/6$ below one and $\ge u/6$ above one. The resulting bound before the outer factor two is $(6/\gamma)^{2/3}\Gamma(2/3)/3+(6/\gamma+36/\gamma^2)e^{-\gamma/6}<2\gamma^{-2/3}$. Now $4\gamma^{-1/6}\le.04$, proving (4).

## 3. The limiting mass is exactly one eighth

Put $N=\lceil\gamma/(2\pi)\rceil$. Uniformly for the zeros under consideration as $\gamma\to\infty$,
$$
 R_\rho:=-\sum_{n\ge N}\Re f_\rho(n)\longrightarrow\frac18 .          \tag{6}
$$
Here are details controlling the conditional oscillatory limit. Replace $1/(e^{2\pi n u}-1)$ in (5) by the sum over $n\ge N$,
$$
 W_N(u)=\sum_{l\ge1}\frac{e^{-2\pi Nl u}}{1-e^{-2\pi l u}} .
$$
For fixed $\gamma$ the interchange is absolute. Near zero the numerator in (5) is $O_\gamma(u)$, and $W_N(u)=O(u^{-1}\log(2/u))$. Also for $\gamma u\ge1$ we have
$$
 W_N(u)\le C(1+1/u)e^{-\gamma u}.
$$
The total absolute cosine contribution tends to zero. On $0<u\le1/\gamma$ use $W_N\ll u^{-1}(1+|\log(\gamma u)|)$, obtained by summing $e^{-\gamma l u}(1+1/(2\pi l u))$. On the rest use $C(1+u)e^{-\gamma(u-\theta)}$ as an integrable majorant tending to zero, bounded for $\gamma\ge1$ by $C(1+u)e^{-(u-\theta)}$.

For the sine part set $t=\gamma v$ and write $B_\Sigma$ for the sum of the $B$ amplitudes over $n\ge N$. For each fixed $t>0$,
$$
 \frac{B_\Sigma(t/\gamma)}{\gamma}\longrightarrow\frac1{8\pi t}.
$$
Indeed $u\sim\sqrt{2t/\gamma}$, $\gamma(u-\theta)\to0$, and $W_N(u)\sim e^{-2\pi Nu}/(2\pi u)$ since all $l\ge2$ are negligible. The factor $\sinh(\gamma\theta)$ contributes $e^{\gamma\theta}/2$. On each bounded interval $0<t\le K$ the integrand after multiplication by $\sin t$ is bounded independently of large $\gamma$. For $\gamma u\ge1$ use $B_\Sigma/\gamma\ll1/(\gamma u^2)\ll1/t$. For $\gamma u<1$ use $\sinh(\gamma\theta)\ll\gamma u$ and $\gamma u(1+|\log(\gamma u)|)\ll1$ to get the same bound. The amplitude is decreasing by §2. Thus the absolute value of the integral from $K$ to infinity has upper limit at most $2/(8\pi K)$ by the alternating integral estimate. Letting $K\to\infty$, the integral $\int_0^\infty\sin t\,dt/t=\pi/2$ and the factor two from (5) give (6).

## 4. What the integer calculation settles

For every integer $m\ge N$, (3) and (4) imply
$$
 \Re t_m(f_\rho)>\frac{1-\beta}{2|1-\rho|^2}>0,\qquad
 \Re t_{1/m}(f_\rho)<0.
$$
The second inequality uses (4) for the reflected zero $1-\rho$ by conjugation. Thus the two sides of the dilation family have different signs even at actual line zeros. The required sign cannot follow just by transporting the large-dilation sign by Poisson inversion.

For $q=1$ the remaining finite sum is
$$
 \boxed{\quad
 \sum_{1\le n<N}\Re\left(n^{-\rho}\sum_{k\le n}'k^{\rho-1}-1/\rho\right)
 =R_\rho+\frac{1-\beta}{2|1-\rho|^2}
       +(\beta-1/2)\|f_\rho\|_2^2.\quad}                        \tag{7}
$$
The tail on the right is explicit from (5), strictly positive, and tends to $1/8$. The norm is strictly positive by the value on $(0,1)$. In fact it is at least $1/4$ at the heights used here by integrating on $1<x<2$, where $f_\rho(x)=x^{-\rho}-1/\rho$. Therefore a right zero forces a strict excess in (7) of at least $(\beta-1/2)/4$ over the first two terms. Replacing $R_\rho$ by its limiting constant in this single formula would lose arbitrarily small displacements. The reflected comparison below avoids that loss.

## 5. A fixed gap for the finite form

Let $\rho=1/2+\delta+i\gamma$ be a putative right zero with $\delta>0$ and $\gamma\ge10^{12}$. With the same $N=\lceil\gamma/(2\pi)\rceil$, define the real finite sum
$$
 K_\delta(\gamma)=-
 \sum_{1\le k<n<N}
  \frac{\cos(\gamma\log(n/k))}{\sqrt{nk}}\,
  \frac{\sinh(\delta\log(n/k))}{\delta}.
$$
The finite sum has a fixed lower bound independent of the size of the displacement.
$$
 \boxed{\qquad K_\delta(\gamma)>.692 .\qquad}                 \tag{8}
$$

To prove this, use the integral on the right of (5), summed over $n\ge N$ and with the negative real part taken, as a definition of $R(a)$ for **all** $0\le a\le1$ at fixed $\gamma$. At the two relevant zeros the values are the actual tails. Differentiation costs at most $(v+\theta)e^{\gamma\theta}$ inside the integral, where $v=\log(1+u^2)/2\le u/2$ and $\theta\le u$. Since
$$
 W_N(u)\le\sum_{l\ge1}(1+1/(2\pi l u))e^{-\gamma l u},
$$
we obtain
$$
 |R'(a)|\le3\left(
 \int_0^\infty (u+1/(2\pi))e^{-\gamma(u-\theta)}du
   +\frac{\zeta(2)}{\gamma^2}+\frac{1}{2\pi\gamma}\right)
 \le 2\gamma^{-1/3}.
$$
Indeed, the two extra terms follow by integrating the $l\ge2$ terms with $\theta\le u$. The integral of $u$ times the exponential was bounded in §2 by $2\gamma^{-2/3}$. Its unweighted integral is at most $(6/\gamma)^{1/3}\Gamma(1/3)/3+(6/\gamma)e^{-\gamma/6}<2\gamma^{-1/3}$ by the same split at one. These integrable bounds also justify differentiation.

Apply (7) to $\rho$ and $\rho'=1-\bar\rho$, subtract, and divide by $2\delta$. Writing $V(x)=x/(x^2+\gamma^2)$ and $L=(V(\beta)-V(1-\beta))/(2\delta)\ge0$ gives
$$
 K_\delta(\gamma)
 =\frac{\|f_\rho\|_2^2+\|f_{\rho'}\|_2^2}{2}
    +(N-3/2)L+\frac{R(1-\beta)-R(\beta)}{2\delta}.
$$
The diagonal terms cancel. The average of the two squared norms on $1<x<2$ alone is at least $\log 2-2/\gamma$, since $(x^{-2\beta}+x^{-2(1-\beta)})/2\ge x^{-1}$. Thus the right side is at least $\log 2-2/\gamma-2\gamma^{-1/3}>.692$. This proves (8).

The fixed gap removes the need to resolve the unknown tail at precision proportional to $\delta$. An upper for this finite form at the putative reflected pairs is still missing. Equation (8) gives no upper for arbitrary parameters and does not prove that the Hardy inner factor is absent.
