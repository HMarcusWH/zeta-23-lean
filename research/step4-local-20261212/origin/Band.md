# How small can a fixed-width boundary test be?

The sign in [Uniform §4](../blocks/Uniform.md) is equivalent to the vanishing of a sum over zeros to the right of the line. Here we change the test while retaining its Fourier support $[-1/2,1/2]$, its value one at zero and the pole correction. The resulting residual satisfies
$$
 0\le I(W)<10^{-650\,000\,000\,000}.
$$
The test remains strictly sensitive to every possible right zero beyond the verified height. Its sensitivity is exponentially small. A two-sided comparison in §4 makes the loss explicit.

First we solve the uniform approximation problem on the two tails of the line. The best bounds for arbitrary signs and for a nonnegative test differ. We then obtain the same leading exponential rate with the extra positivity required off the line. These bounds concern the size of the test. They imply neither a positive lower bound on the zeta residual nor its vanishing.

## 1. Exact minimum on the line

Let $h,H>0$ and let
$$
 W(w)=\int_{-h}^h e^{xw}\,d\mu(x),\qquad W(0)=1,\qquad
 M_H(W)=\sup_{|t|\ge H}|W(it)|,
$$
where $\mu$ is a finite complex measure. The exact bounds are
$$
 \boxed{\quad
 M_H(W)\ge\frac{1}{\cosh(hH)},\qquad
 M_H(W)\ge\frac{2}{1+\cosh(hH)}
       \quad\text{if }W(it)\ge0\text{ for }|t|\ge H .
 \quad}                                                       \tag{1}
$$
Both minima occur already for even probability measures. For the second one it even suffices to assume $\Re W(it)\ge0$ on the tails.

**Interpolation proof.** Symmetrize $W$ by averaging its values at $w,-w$, which preserves the normalization and the sign hypothesis and cannot increase the supremum. Use this even transform to form
$$
 G(z)=W(i\sqrt{H^2+z^2}).
$$
Evenness makes $G$ entire, with $G(iH)=1$. For any square root,
$$
 |\Im\sqrt{H^2+z^2}|^2
 =\tfrac12\big(|H^2+z^2|-H^2-\Re z^2\big)\le|\Im z|^2.
$$
Hence $|G(z)|\le\|\mu\|_{\rm TV}e^{h|\Im z|}$, and $|G(x)|\le M_H(W)$ on the real axis. As a first bound, the bounded analytic function $e^{ihz}G(z)$ in the upper half-plane has modulus at $iH$ at most its boundary supremum, giving $M_H(W)\ge e^{-hH}$. This follows also by dividing by $1-i\varepsilon z$, applying the maximum principle on growing semicircles and sending $\varepsilon$ to zero.

For the sharp constant put $x_n=n\pi/h$. For every even entire $G$ obeying the indicated growth bound and every $y>0$,
$$
 G(iy)=\sum_{n\in\mathbb Z}(-1)^n b_n(y)G(x_n),
 \qquad b_n(y)=\frac{y\sinh(hy)}{h(x_n^2+y^2)}>0 .                \tag{2}
$$
Indeed, integrate $G(z)/((z^2+y^2)\sin(hz))$ around the square with sides $\Re z,\Im z=\pm(N+1/2)\pi/h$ in their respective directions. On the vertical sides $|\sin(hz)|=\cosh(h\Im z)$, and on the horizontal sides it is at least $\sinh(h|\Im z|)$. The contour integral is $O(1/N)$. The residues at $\pm iy$ sum to $-G(iy)/(y\sinh(hy))$, and the remaining residues give (2) by absolute convergence.

Apply (2) to $\cos(hz)$ and to $1$ to get
$$
 \sum_n b_n(y)=\cosh(hy),\qquad
 \sum_n(-1)^n b_n(y)=1 .
$$
For $y=H$ the triangle inequality gives the first assertion of (1). When $\Re G(x_n)\ge0$, take real parts and keep only even indices. Their weights sum to $(1+\cosh(hH))/2$, giving the second assertion.

Define
$$
 C_{a,L}(w)=\cosh\!\left(a\sqrt{L^2+w^2}\right).
$$
The extremizers for (1) are respectively
$$
 \frac{C_{h,H}(w)}{\cosh(hH)},\qquad
 \frac{1+C_{h,H}(w)}{1+\cosh(hH)}.                               \tag{3}
$$
On the tails $C_{h,H}(it)=\cos(h\sqrt{t^2-H^2})$. The second transform is also nonnegative between the tails. Section 2 verifies the measure representations. Among even transforms with real values on the line, equality forces the stated extremizer in each case. Indeed every $b_n(H)$ is positive, so equality prescribes all sample values, alternating between the two extremes of the allowed interval. Then (2) determines $G(iy)$ for every $y>0$, hence $G$ and $W$ by analytic continuation.

## 2. Positive measures and decay

For $a,L>0$ write $I_0(r)=\sum_{k\ge0}(r^2/4)^k/(k!)^2$. The sphere calculation in [Sphere §2](../local/proofs/Sphere.md) gives
$$
 \frac{\sinh(a\sqrt{L^2+w^2})}{\sqrt{L^2+w^2}}
   =\frac12\int_{-a}^a e^{xw} I_0(L\sqrt{a^2-x^2})\,dx .
$$
In detail, for real $w$ average $a e^{a(wX+LY)}$ on the unit sphere in three dimensions. Rotation and the uniform coordinate law give the left side. Conditioning on $X=x/a$ gives the right side by the circular average of the exponential, whose power series is $I_0$. Entire continuation proves the identity for complex $w$. Differentiation in $a$ shows that $C_{a,L}$ is the transform of half a unit atom at each of $\pm a$ and the density
$$
 \frac12\partial_a I_0(L\sqrt{a^2-x^2}),\qquad |x|<a .
$$
Termwise differentiation is valid up to the endpoints by the power series in $a^2-x^2$. The density is nonnegative, even and smooth up to either endpoint from within. The total mass is $\cosh(aL)$.

For $0<\eta<h$ let
$$
 f(z)=\frac{\cosh 1-\cosh z}{(\cosh 1-1)(1-z^2)}.
$$
The transform $f(\eta w)$ is precisely $W_\eta$ of [Uniform §4](../blocks/Uniform.md), with removable poles. Its measure has continuous density
$$
 a_\eta(x)=\frac{\sinh(1-|x|/\eta)}{2\eta(\cosh 1-1)}
                 \mathbf 1_{\{|x|\le\eta\}} .
$$
This is an even probability density, with second distributional derivative a finite signed measure. Multiplying any probability transform of support $[-(h-\eta),h-\eta]$ by $f(\eta w)$ gives a probability density $p$ supported in $[-h,h]$ by convolution. It is continuous, Lipschitz and has finite measure second derivative. Consequently $p(x)e^{2|x|}$ has the same regularity, including the possible derivative jump at zero. Both Fourier transforms are $O((1+t^2)^{-1})$ by distributional integration by parts twice.

The two minima (1) remain the **infima** for this decaying class. Replace $h$ in (3) by $h-\eta$, multiply by $f(\eta w)$, and use $0<f(i\eta t)\le1$. Then let $\eta\downarrow0$. For strict positivity on the whole line in the second case one can also replace both additive constants $1$ in the second quotient by $1+\varepsilon$ and let $\varepsilon\downarrow0$. No decaying transform attains either minimum since equality in (2) at $y=H$ would force infinitely many samples of fixed positive modulus, even after symmetrization.

## 3. A test positive throughout the unverified part of the strip

The extremizers (3) control only the line. To make every possible right-zero contribution positive we now require
$$
 \Re W(v+it)>0\qquad(0\le v\le1/2,\ |t|\ge H).
$$
Take $H\ge 8$, $1/H<h\le1/2$, and set
$$
 R=H^{1/3},\quad L=H-R/2,\quad \eta=1/H,\quad
 a=h-\eta,\quad A=a(L-R),\quad B=\cosh(aR).
$$
Our test is
$$
 \boxed{\quad W(w)=f(\eta w)
 \frac{C_{a,L}(w)+3B}{\cosh(aL)+3B}.\quad}                        \tag{4}
$$
By §2 this has an even probability density supported in $[-h,h]$ with the stated decay properties. It also satisfies $W(it)>0$ on the entire line, since $C_{a,L}(it)\ge-1$. For $0\le v\le1/2$ and $|t|\ge H$ we claim
$$
 \frac{e^{-A}}{8(1+t^2/H^2)}
 \le \Re W(v+it)\le |W(v+it)|
 \le\frac{48e^{-A}}{1+t^2/H^2}.                                 \tag{5}
$$

To see this, put $q=t^2-L^2-v^2$. Then
$$
 \frac q{t^2}\ge\frac{H^2-L^2-1/4}{H^2}
 =\frac{HR-R^2/4-1/4}{H^2}\ge\frac1{2R^2}.
$$
The shift from $H$ to $L$ thus gives
$$
 \left(\Re\sqrt{L^2+(v+it)^2}\right)^2
    =\frac{\sqrt{q^2+4v^2t^2}-q}{2}\le\frac{v^2t^2}{q}\le R^2.
$$
It follows that $|C_{a,L}(v+it)|\le B$.

For $z=x+iy=\eta(v+it)$ we have $0\le x\le1/16$. The numerator $\cosh1-\cosh z$ has real part at least $1.5-1.01=0.49$, imaginary part of modulus at most $0.07$ and modulus at most $1.55+1.01$. The factor $1-z^2$ has real part $1-x^2+y^2$, and the ratio of the absolute imaginary part to this real part is at most $x/\sqrt{1-x^2}<0.07$. Thus $|\arg f(z)|\le0.07/0.49+0.07<1/4$. Using $1-x^2+y^2\le |1-z^2|\le1+x^2+y^2$ and $0.5<\cosh 1-1<0.55$ gives
$$
 \Re f(z)\ge0.9|f(z)|,\qquad
 \frac{0.8}{1+y^2}\le |f(z)|\le\frac{6}{1+y^2}.
$$
Consequently the numerator after multiplying by $f$ in (4) has real part at least $(3\cdot0.9-1)B|f|$ and modulus at most $4B|f|$. Since $L\ge R$,
$$
 \tfrac18e^{-A}\le\frac{B}{\cosh(aL)+3B}\le2e^{-A}.
$$
Combining these bounds proves (5).

For fixed $h$ and growing $H$, $A=hH-O_h(H^{1/3})$. By (1) and (5), the infimum of the uniform strip-tail supremum of $|W|$ for normalized even probability transforms with this decay and strict strip-tail positivity lies between $2/(1+\cosh(hH))$ and $48e^{-A}$. Its logarithm divided by $H$ tends to $-h$. The exact minima in (1) were for the line alone.

## 4. The zeta identity and the price of attenuation

Take $H=3\cdot10^{12}$ and $h=1/2$ in (4). Write $\rho=1/2+\delta+i\gamma$ for the nontrivial zeros with multiplicity, counting both signs of the ordinate. Define
$$
 I(W)=\int_{\mathbb R}W(it)\log|\zeta(1/2+it)|\,\frac{dt}{2\pi}
          +\int_0^{1/2}W(v)\,dv .
$$
The proof of [Uniform §4, equation (10)](../blocks/Uniform.md) gives
$$
 I(W)=\sum_{\delta>0}\int_0^\delta \Re W(v+i\gamma)\,dv.           \tag{6}
$$
Indeed, for the density $p$ of (4), the inverse test $\psi(t)=\int e^{itx}e^{2|x|}p(x)\,dx$ is real, even and $O((1+t^2)^{-1})$ by §2. Its Fourier support lies below $\log 2$ in absolute value. Poisson convolution at width $2$ gives $W(it)$, and averaging the convolutions at $2\pm v$ gives $\Re W(v+it)$. Thus the absolutely convergent logarithm on $\Re s=5/2$ integrates to zero, while the pole gives the displayed correction. The convolution with $|\psi|$ is $O((1+t^2)^{-1})$ uniformly at widths $2\pm v$ by the Cauchy kernel convolution law. This justifies the interchanges by the weighted absolute integrability of the boundary logarithm established in Uniform and the summability of $\delta/(1+\gamma^2)$ over right zeros.

By [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) every term of (6) has $|\gamma|>H$. Thus (5) makes each such term strictly positive. Using $\sum_\rho\gamma^{-2}<0.11$ from [Sphere §2](../local/proofs/Sphere.md) and $\delta\le1/2$ gives
$$
 0\le I(W)\le24H^2e^{-A}\sum_\rho \gamma^{-2}
      <3H^2 e^{-A}<10^{-650\,000\,000\,000}.                      \tag{7}
$$
For the last inequality, $R<15\,000$, $A>1.5\cdot10^{12}-12\,000$, $\log(3H^2)<60$ and $\log 10<2.303$ suffice. This uses the finite verification and a global mass bound. It extends no zero-verification height.

Finally the displacement in [Uniform §1](../blocks/Uniform.md) satisfies
$$
 \frac{10\delta}{\gamma^2}\le
 \alpha_\lambda=\frac12\log\left(1+
  \frac{40\delta}{(10-\delta)^2+\gamma^2}\right)
 \le\frac{20\delta}{\gamma^2}\qquad(|\gamma|>H,\ \delta>0)
$$
by $u/(1+u)\le\log(1+u)\le u$. Since $H^2/(2\gamma^2)\le(1+\gamma^2/H^2)^{-1}\le H^2/\gamma^2$, (5) and (6) give, with $D=\sum_{\delta>0}\alpha_\lambda$,
$$
 \boxed{\quad \frac1{320}H^2 e^{-A}D
       \le I(W)\le\frac{24}{5}H^2 e^{-A}D .\quad}                \tag{8}
$$
In particular $I(W)=0$ is equivalent to the required sign in Uniform (11). The small upper in (7) comes with the same exponential factor in the lower comparison (8). Dividing it out gives no new small bound on $D$. The minimax obstruction in §1 concerns a uniform envelope over all possible ordinates. It leaves open a proof using the actual zeta boundary values to establish the exact sign.
