# Negative-time leakage for the completed zeta quotient

**Result and gap.** The functional equation gives a unitary multiplier without RH. Its response to a single causal exponential has a localized defect. Each zero to the right of the line contributes precisely its multiplicity to a positive energy limit. Any such zero forces a fixed scalar response exceeding $0.72$ on every sufficiently late grid. It also forces the negative-time energy fraction to reach $1-O(1/n)$ on finer grids. A single boundary derivative in §5 counts all off-line pairs with strictly positive weights. Proving that it vanishes remains open. The polynomial checks below verify two constants in the scalar test.

## 1. The actual operator

Let $\Xi(w)=\xi(1/2+w)$, where $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$. Use the even functional equation, real symmetry and the classical facts that $\Xi$ is entire of order one with zeros in $|\Re w|<1/2$, and the unit-height zero count is $O(\log(3+|t|))$ by the Riemann–von Mangoldt formula. For $0\le a\le1/2$ use

$$
 \Theta(a,t)=\frac{\Xi(-a+it)}{\Xi(a+it)}
            =\frac{\overline{\Xi(a+it)}}{\Xi(a+it)}.
$$

Fill isolated undefined values by any unit phases. Write $U_a$ for this Fourier multiplier with $\widehat f(t)=\int e^{-itv}f(v)\,dv$. Write $P_+$ and $P_-$ for the orthogonal projections onto positive and negative time. For $\epsilon>0$ put

$$
 k_\pm(v)=\sqrt{2\epsilon}\, e^{-\epsilon|v|+i\tau v}\mathbf 1_{\{\pm v>0\}},
 \qquad
 A_\epsilon(a,\tau)=\langle k_-,U_a k_+\rangle
 =\int_{\mathbb R}
 \frac{\epsilon\,\Theta(a,t)}{\pi(\epsilon+i(t-\tau))^2}\,dt .
$$

Here the inner product is conjugate linear in the first argument. Plancherel and $|\Theta|=1$ give the unconditional inequalities

$$
 |A_\epsilon|^2\le E_\epsilon(a,\tau)
 :=\|P_-U_a k_+\|^2=1-\|P_+U_a k_+\|^2\le 1. \tag{1}
$$

Under RH the quotient $\Xi(w-a)/\Xi(w+a)$ is holomorphic and contractive on $\Re w>0$. Indeed the even Hadamard product pairs the roots $\pm i\gamma$ and each distance factor satisfies $|w-a\pm i\gamma|\le |w+a\pm i\gamma|$. The even pairing cancels the genus-one exponentials, and the remaining exponential is constant by evenness. At $a=0$ the quotient is identically one. By the Hardy space characterization of Fourier transforms supported in positive time, multiplication by this bounded analytic function of $w=it$ preserves that space. Thus $E_\epsilon=A_\epsilon=0$ under RH. Inferring this analyticity from boundary unitarity alone would be circular.

## 2. A local calculation at any one zero

Fix $p=\delta+i\gamma$ with $\delta\ge0$ of multiplicity $m$. Set $x=(\delta-a)/\epsilon$, $y=(\tau-\gamma)/\epsilon$, $t=\gamma+\epsilon u$. Factoring the analytic function at $p$ gives, locally,

$$
 \Theta(a,t)=g(a,t)\,\beta_x(u)^m,\qquad
 \beta_x(u)=\frac{x+iu}{x-iu}.
$$

The smooth unit factor $g$ is the conjugate of the nonvanishing analytic cofactor divided by that cofactor. Put $g_0=g(\delta,\gamma)$. For bounded $x,y$ we have

$$
 A_\epsilon(a,\tau)=g_0H_m(x,y)+O_p(\epsilon\log(1/\epsilon)),\qquad
 H_m=\int_{\mathbb R}\frac{\beta_x(u)^m}{\pi(1+i(u-y))^2}\,du .
 \tag{2}
$$

The constants here and below can depend on the fixed bounded range. In a sufficiently small fixed neighborhood, $|g-g_0|\le C_p\epsilon(|x|+|u|)$. Outside it the two unit multipliers differ by at most two. Integrating against the absolute kernel $du/(\pi(1+(u-y)^2))$ proves (2). Integrating the **squared** multiplier difference against that same measure gives $O_p(\epsilon)$, since on $|u|\le c_p/\epsilon$ the integrand is $O_p(\epsilon^2)$ and the complementary mass is $O_p(\epsilon)$. This latter integral is exactly the squared $L^2$ error on the unit input by Plancherel.

For $x\le0$, $H_m=0$ by closure below (at zero $\beta_0=-1$ almost everywhere). For $x>0$ close above. The only enclosed pole is double at $u=y+i$, giving $-2i(\beta_x^m)'(y+i)$ and hence

$$
 H_m(x,y)=\frac{4mx}{(1+x-iy)^2}
 \left(\frac{x-1+iy}{1+x-iy}\right)^{m-1},\qquad
 |H_m|=m r^{m-1}(1-r^2),\qquad
 r=\left|\frac{x-1+iy}{1+x-iy}\right|.
 \tag{3}
$$

There is a stronger statement for (1). When $x>0$, the positive-time part of the model output is exactly $g_0\beta_x(y+i)^m k_+$. Indeed subtracting this term removes the pole at $u=y+i$ in the transformed output. The remaining rational function tends to zero at infinity and has poles only below, so is supported in negative time by partial fractions. Thus

$$
 \left|\sqrt{1-E_\epsilon(a,\tau)}-r^m\right|\le C_p\sqrt{\epsilon}
 \quad(x>0). \tag{4}
$$

For $x\le0$ the model preserves positive time, since its poles are above or removable. A zero on the line therefore produces no such signal in $a\ge0$.

## 3. Two finite-grid criteria

Let $\epsilon=1/n$ and take all multiples of the stated mesh in $0<a<1/2$ and $|\tau|\le n$. For each of the following tests, success for arbitrarily large integers $n$ implies RH. Under RH both tests succeed for every $n\ge1$.

* On mesh $\epsilon^2$, require $1-E_\epsilon\ge n^{-1/2}$ at every site. More generally any threshold $b_n\in[0,1]$ with $n b_n\to\infty$ works.
* On mesh $\epsilon/512$, require $|A_\epsilon|\le 18/25$ at every site.

Indeed if RH fails, fix a single zero $p$ with $\delta>0$ by symmetry. For the first grid take the nearest point to $(\delta-\epsilon,\gamma)$. Eventually it is in range and $x=1+O(\epsilon)$, $y=O(\epsilon)$. By (4), $1-E_\epsilon=O_p(1/n)$ there. Thus the first test fails eventually, even for zeros of high multiplicity.

For the second grid take the nearest point to $(\delta-(2m-1)\epsilon,\gamma)$. Eventually $|x-(2m-1)|, |y|\le1/1024$. In the model integral translate $u=y+v$. The derivatives of $\beta_x$ have bounds $|\partial_x\beta_x|\le1/x$ and $|\partial_u\beta_x|\le2/x$ for $x>0$. Thus $|\partial_x H_m|\le m/x\le2$ and $|\partial_y H_m|\le2m/x\le4$ along this short displacement. The model changes by at most $6/1024$ and eventually the error in (2) is less than $1/250$. The resulting complex error is less than $1/100$.

The central magnitude is $q=1$ for $m=1$. For $m\ge2$ write $t=1/m$ so

$$
 q=(2-t)(1-t)^{1/t-1}\ge 2/e>25/34 .
$$

Indeed $(1/t-1)\log(1-t)=-1+\sum_{j\ge1}t^j/(j(j+1))$. Exponentiating the sum and keeping degrees through three gives the lower bound $1+t/2+7t^2/24+3t^3/16$. The exact identity

$$
 (2-t)(1+t/2+7t^2/24+3t^3/16)-2
 = t^2\left(\frac7{192}+\frac{t}{12}+\frac3{16}(1/4-t^2)\right)
 \tag{5}
$$

is nonnegative for $0\le t\le1/2$. Taylor's series through degree six with tail at most $8/(7\cdot7!)$ gives $e<68/25$.

For an arbitrary unit phase $X+iY$ and error $U+iV$ of modulus at most $1/100$, put $c=(63/64)(25/34)^2-63/10000>(18/25)^2$. We have

$$
\begin{aligned}
 &(qX+U)^2+(qY+V)^2-c\\
 &= (qX/8+8U)^2+(qY/8+8V)^2
    +\tfrac{63}{64}(q^2-(25/34)^2)\\
 &\quad +63(1/10000-U^2-V^2)
   +\tfrac{63}{64}q^2(X^2+Y^2-1)\ \ge0 .
\end{aligned}\tag{6}
$$

Applying this with central value $g_0 H_m(2m-1,0)=q(X+iY)$ proves failure of the second test at all sufficiently late grids. The argument requires no rightmost zero, uniform isolation radius or bound on multiplicities.

### A scalar version of the finer test

The first criterion also works with a directly integrable finite surrogate for $E_\epsilon$. Define, for $1\le j\le n$,

$$
 B_{\epsilon,j}(a,\tau)=
 \int_{\mathbb R}
 \frac{\epsilon}{\pi(\epsilon^2+(t-\tau)^2)}
 \left(\frac{\epsilon-i(t-\tau)}{\epsilon+i(t-\tau)}\right)^j
 \Theta(a,t)\,dt .
$$

Here $B_{\epsilon,1}=A_\epsilon$. This is an inner product of $U_a k_+$ against a unit negative-time probe whose Fourier transform is
$\widehat k_+(t)((\epsilon+i(t-\tau))/(\epsilon-i(t-\tau)))^j$.
The pole in the upper half-plane cancels and the remaining poles are below. Thus $|B_{\epsilon,j}|^2\le E_\epsilon$, in particular every probe vanishes under RH.

Take the same nearest finer-grid point as for (4), and eventually $j=m\le n$. In the scaled variable $u$ the probe multiplier is $\beta_1(u-y)^m$. Since $|x-1|+|y|=O(\epsilon)$, the derivative estimates in §3 give
$|\beta_x(u)^m-\beta_1(u-y)^m|\le C_m\epsilon$ uniformly in $u$. By the squared error estimate after (2), the squared distance between the unit output and $g_0$ times this probe is $O_p(\epsilon)$. Consequently
$2-2\Re(\overline{g_0} B_{\epsilon,m})=O_p(\epsilon)$.
The finer test therefore remains equivalent to RH with $E_\epsilon$ replaced by $\max_{1\le j\le n}|B_{\epsilon,j}|^2$. The upper index $n$ can be replaced by any positive integer sequence tending to infinity.

Individual scalar tests admit finite absolute-precision enclosures. Outside $|t-\tau|\le R\epsilon$ the omitted mass is at most $2/(\pi R)$. On the compact interval enclose the quotient on subdivisions, using the whole unit disk wherever the denominator may vanish. This converges under refinement with increasing precision, by continuity off finitely many zeros and the arbitrarily small kernel mass of neighborhoods of these zeros. For example $\zeta(s)$ on each such fixed vertical segment can be evaluated by the alternating series divided by $1-2^{1-s}$, nonzero for $1/2<\Re s<1$. Summation by parts bounds the alternating tail after $N$ terms by $(1+|s|/\Re s)N^{-\Re s}$. The gamma integral has convergent tails there. This is a finite approximation argument, with no uniform complexity or guarantee of deciding an equality at threshold.

## 4. A positive energy identity with multiplicity

The following limit sharpens localization. Set $\mathcal S=[0,1/2]\times\mathbb R$, use the two real weak derivatives in $(a,\tau)$, and let $\phi$ be continuous on $\mathcal S$ with $|\phi(a,\tau)|\le C/(1+\tau^2)$. Then

$$
 \boxed{\quad
 \lim_{\epsilon\downarrow0}\frac1{2\pi}
 \int_{\mathcal S}\phi(a,\tau)\,
   \big|\nabla |A_\epsilon(a,\tau)|\big|^2\,da\,d\tau
  =\sum_{p=\delta+i\gamma,\ \delta>0}m_p\,\phi(\delta,\gamma).
 \quad} \tag{7}
$$

In particular the choice
$\phi=\tfrac12\log(((10+a)^2+\tau^2)/((10-a)^2+\tau^2))$
gives exactly the displacement sum $D$ in the project's prediction determinant calculation. With $\phi=(1+\tau^2)^{-1}$ the right side is strictly positive in every case of failure of RH.

### The model energy

The map $z=(x+iy-1)/(x+iy+1)$ carries $x>0$ conformally onto the unit disk with $|z|=r$. Formula (3) vanishes continuously on $x=0$ and its extension by zero has no jump. Conformal invariance of the two-dimensional Dirichlet integral gives

$$
 \int_{\mathbb R^2}\big|\nabla |H_m|\big|^2
 = 2\pi m^2\int_0^1
 \left((m-1)r^{m-2}-(m+1)r^m\right)^2 r\,dr=2\pi m .
$$

For $m=1$ the first term is zero and the integral is one. Otherwise the integral is $(m-1)/2-(m^2-1)/m+(m+1)/2=1/m$. The full complex gradient of $H_m$ also has finite squared integral. Its derivatives on $x>0$ are $O_m((1+x^2+y^2)^{-1})$ by (3), and there is no boundary jump.

### Uniform controls in height

Write $N_k=\log(3+|k|)$ for integer $k$. On $k-1\le t\le k+2$ let $d$ be the distance from $a+it$ to the nearest zero with $|\gamma-k|\le 6$, capped at one (one if there are none). Include zeros on both sides. Off the zeros,

$$
 |\nabla\Theta|\ll N_k/d,\qquad
 |\nabla^2\Theta|\ll N_k^2/d^2,\qquad
 \left\|\int_k^{k+1}|\nabla\Theta(a,t)|\,dt\right\|_{L^2(da)}
 \ll N_k .\tag{8}
$$

For the first two bounds subtract the logarithmic derivative $\Xi'/\Xi$ at $2+ik$ in the Hadamard expansion. The reference value is $O(N_k)$ by Stirling and absolute convergence. Terms with $|\gamma-k|>6$ in the difference and in the derivative are bounded in sum by $O(\sum_{j\ge 5}\log(3+|k|+j)/j^2)=O(N_k)$. The near poles give a sum of $O(N_k)$ individual reciprocal distances for the first derivative and reciprocal squares for the second logarithmic derivative. Apply the quotient rule using modulus one. For the last estimate integrate each reciprocal distance first in $t$, obtaining $O(1+\log^+(1/|a-\delta|))$ with uniformly bounded $L^2(da)$ norm on $[0,1/2]$. Weak first derivatives coincide locally with the punctured derivatives, since deleting disks of vanishing radii gives vanishing boundary integrals of the bounded function.

Let $T_\epsilon$ denote convolution in $t$ with the reflected kernel from §1, so $A_\epsilon=T_\epsilon\Theta$. Its kernel has absolute integral one and $L^2$ norm $O(\epsilon^{-1/2})$. Its Fourier multiplier has modulus at most $2\epsilon|\nu|e^{-\epsilon|\nu|}$ by the Laplace representation $(\epsilon+it)^{-2}=\int_0^\infty v e^{-(\epsilon+it)v}\,dv$. Thus $T_\epsilon$ tends strongly to zero on $L^2$ and $\|T_\epsilon V\|_2\le2\epsilon\|\partial_t V\|_2$. Differentiation commutes with the convolution in distributions by (8), using compact cutoffs in height and the quadratic decay of the kernel. In particular for $\tau\in[k,k+1]$ the gradient contribution from outside $[k-1/2,k+3/2]$ has $L^2(da\,d\tau)$ norm $O(\epsilon N_k)$ by summing (8) with weights $O(\epsilon/(1+|k-j|)^2)$ on slabs $j$.

We claim uniformly for $0<\epsilon<1/4$ that

$$
 \int_{[0,1/2]\times[k,k+1]}|\nabla A_\epsilon|^2\ll N_k^5 .\tag{9}
$$

Take a smooth cutoff in $[k-1,k+2]$ equal to one on $[k-1/2,k+3/2]$ with uniformly bounded derivative. Split the cutoff times $\nabla\Theta$ by a Lipschitz function of $d/\epsilon$, into a part supported on $d\le 2\epsilon$ and a regular part supported on $d\ge\epsilon$.

* The near part is bounded by $C N_k$ times the sum over sites of reciprocal distances truncated to disks of radius $2\epsilon$. Each truncated term has $L^2_a L^1_t$ norm $O(\sqrt\epsilon)$ by scaling and the integrable squared logarithm used in (8). Young's inequality in $t$ and the kernel $L^2$ norm give $O(N_k^2)$ in $L^2$ after convolution.
* The regular part has $t$ derivative bounded by $C N_k^2/d^2$ on $d\ge\epsilon$, including the derivative of the split since $d$ is Lipschitz. Its derivative has $L^2$ norm $O(N_k^2(1+\sqrt{N_k}/\epsilon))$ by integrating $d^{-4}$ outside the deleted disks, using the sum of the individual bounds plus one. The multiplier derivative estimate gives $O(N_k^{5/2})$ after convolution.

Combining these estimates and the far contribution proves (9). In particular all height tails with the stated weight are uniformly negligible. The sum in (7) has the same tail property by the unit-height count.

### Local convergence and the boundary

On a small fixed rectangle about $p$ containing no other zero, the difference
$\Theta(a,t)-g_0\beta_{\delta-a}(t-\gamma)^m$
has bounded weak first derivatives. This follows from the factorization since $g-g_0=O(|a+it-p|)$ and the phase derivative is $O_m(1/|a+it-p|)$. Restrict to a smaller rectangle with positive margin in the $t$ direction, intersecting $\mathcal S$ as necessary. With a smooth cutoff in $t$ supported in the first rectangle and equal to one on a neighborhood of the smaller $t$ interval, the difference of the two gradients is locally an $L^2$ input there. Strong convergence of $T_\epsilon$ gives, on the smaller rectangle,

$$
 \left\|\nabla\left(A_\epsilon-g_0 H_m((\delta-a)/\epsilon,
                   (\tau-\gamma)/\epsilon)\right)\right\|_2=o(1).
 \tag{10}
$$

Indeed the excluded part contributes $O_p(\epsilon)$ by (8) and the analogous elementary bound for the single model. The same argument without subtraction gives vanishing local energy at every regular point. For $\delta=0$, the model is zero throughout $a\ge0$, so no boundary term survives. There are no zeros on $a=1/2$.

For $\delta>0$ rescale about $p$ on any fixed disk in $(x,y)$. Equation (10) is scale invariant for the squared gradient integral and (2) gives uniform convergence there. The modulus gradients converge strongly in $L^2$ as well. In the chain rule, replace the complex gradients by their limit at $o(1)$ cost in $L^2$, then use convergence of the phases where the limit is nonzero and the vanishing of the limiting gradient almost everywhere on its zero set. The part of the small fixed rectangle outside the rescaled disk has limiting upper energy bounded by the tail of the **complex** model gradient integral, by (10) and $|\nabla |A_\epsilon||\le|\nabla A_\epsilon|$. That tail tends to zero as the disk grows. Thus each interior point $p$ contributes exactly $2\pi m_p$ before normalization. Finite coverings on compact sets and (9) now give (7).

## 5. One real integral with a sign at the boundary

One can dispense with the grid if one can control a single first-order limit. With $\epsilon=1$ and $\tau=0$ the response is real by conjugation symmetry, and $A_1(0,0)=0$. We have the unconditional identity

$$
 \boxed{
 \lim_{a\downarrow0}\frac{-A_1(a,0)}{a}
 =\lim_{a\downarrow0}\frac1{\pi a}\int_{\mathbb R}
      \frac{1-\Theta(a,t)}{(1+it)^2}\,dt
 =4\sum_{p=\delta+i\gamma,\ \delta>0}
 m_p\frac{\gamma^2-(1+\delta)^2}{(\gamma^2+(1+\delta)^2)^2}.
 }\tag{11}
$$

The sum includes both signs of $\gamma$. Each summand is positive by $|\gamma|>4$ (for example by the elementary first zero sum in the project's tilted coefficient proof). In particular $A_1(a,0)\ge -o(a)$ along any sequence $a\downarrow0$ would suffice for RH. Establishing this opposite inequality remains open.

**Product and tail control.** Write $K(t)=1/(\pi(1+it)^2)$, $W=|K|$. The even Hadamard product gives a factor for each pair of line zeros and each quartet of off-line zeros, repeated with multiplicity. For $0<a<1/2$ use

$$
 L(u)=\frac{iu-a}{iu+a},\qquad
 R_\delta(u)=\frac{(iu-a)^2-\delta^2}{(iu+a)^2-\delta^2},\qquad
 G_{\delta,\gamma}(t)=R_\delta(t-\gamma)R_\delta(t+\gamma)
 \quad(\delta,\gamma>0).
$$

For line pairs use $G_{0,\gamma}(t)=L(t-\gamma)L(t+\gamma)$. Denote their product by $P_a$. All factors have unit boundary modulus, with removable values filled by continuity. The integral $\int K P_a$ is zero by closing below for finite products and dominated convergence. This step keeps the complete line contribution, for which pointwise differentiation through the integral need not be valid.

Let $S_a=\sum |G_{\delta,\gamma}-1|$ over all these groups. With $\|\cdot\|_W$ the $L^2(W\,dt)$ norm we claim

$$
 \|S_a\|_W=O(\sqrt a),\qquad
 \lim_{H\to\infty}\ \sup_{0<a<1/2}
 \frac1{\sqrt a}\left\|\sum_{\gamma>H}|G_{\delta,\gamma}-1|\right\|_W=0 .
 \tag{12}
$$

Indeed $|R_\delta(u)-1|\le4a/\sqrt{a^2+u^2}$ by factoring its denominator and using $|u|\le\sqrt{(a-\delta)^2+u^2}$. The same bound holds for $L$. For $|u|\ge1$, their derivatives in $u$ are $O(a/u^2)$ uniformly, by differentiating $R_\delta-1=-4iau/((iu+a)^2-\delta^2)$ and $L-1=-2a/(iu+a)$. Since $G_{\delta,\gamma}(0)=1$, groups with $\gamma>2(|k|+2)$ contribute $O(a|t|\sum_{\gamma>2(|k|+2)}\gamma^{-2})=O(a N_k)$ on $[k,k+1]$ in the notation of §4. Among the remaining single factors, those whose centers $\pm\gamma$ are at distance at least one from this interval contribute $O(a N_k^2)$ by summing reciprocal distances in unit shells. At most $O(N_k)$ factors are left, each with squared integral of its difference from one at most $16\pi a$. Using $|G-1|$ bounded by the sum of the two single differences for the latter two estimates gives
$\int_k^{k+1} S_a^2\,dt\ll a N_k^4$.
This also bounds every tail. The weighted sum converges, and on each fixed slab the first estimate for $\gamma>H$ tends to zero after division by $\sqrt a$, uniformly in $a$. This proves (12).

**Linearization.** Let $U_a^\circ=\sum_{\delta>0,\gamma>0}|G_{\delta,\gamma}-1|$ over the off-line groups only. For each fixed $\delta>0$, $R_\delta-1=O_\delta(a)$ uniformly in $u$ once $a<\delta/2$, by its factored denominator. Hence (12) and a finite truncation give $\|U_a^\circ\|_W=o(\sqrt a)$. Telescoping products of unit phases gives

$$
 \left|\Theta-P_a-\sum_{\delta>0,\gamma>0}(G_{\delta,\gamma}-1)\right|
 \le U_a^\circ S_a.
$$

Indeed each off-line difference is multiplied by the product of $P_a$ and earlier groups, which differs from one by at most $S_a$. The series are absolutely integrable against $W$ by (12). Cauchy–Schwarz now gives the integrated error $o(a)$. This justifies retaining only the separate off-line groups with no lower bound on their horizontal distances.

**Residues.** In $w=it$, define $r_\delta(z)=((z-a)^2-\delta^2)/((z+a)^2-\delta^2)$. In each $\int K(G_{\delta,\gamma}-1)$ close the vertical line to the right, clockwise. If $\delta\le a$ there is no interior pole and a boundary pole at equality is removable. Otherwise the poles are $w=\delta-a\pm i\gamma$, each coming from one factor with residue $-2a(1-a/\delta)$. The factor $dw/(\pi i)$ contributes $-2$ under this closure. Thus the group integral divided by $a$ is

$$
 4(1-a/\delta)\sum_{\sigma=\pm1}
 \frac{r_\delta(\delta-a+2i\sigma\gamma)}
      {(1+\delta-a+i\sigma\gamma)^2}\qquad(\delta>a).
$$

The numerator factor is uniformly bounded and tends to one, since its denominator factors have imaginary part $2\sigma\gamma$. The entire expression is $O(\gamma^{-2})$ with a summable majorant. Taking the limit group by group and pairing conjugates proves (11), including the sign. No simplification of $A_1(a,0)$ by assuming analytic continuation of the quotient into the right half-plane was used.

## 6. Scope of verification

[checks.py](checks.py) expands (5) and (6) in SymPy and sends explicit rational sum-of-squares witnesses through the Encabulator function `verifySemialgebraicBound`. Run `python3 -IB checks.py /absolute/path/to/Encabulator` with Node available. The [recorded run](checks.txt) used checkout `bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884`. The two witnesses passed and fourteen changes of direction, value or polynomial terms were rejected. Rational thresholds are checked separately in Python.

These checks do not verify the complex analysis, the boundary derivative or any zeta grid. The missing step is an unconditional estimate preventing near-total transfer into negative time or excluding the scalar peaks on arbitrarily late grids. A sign bound on the derivative energies follows from either such success by §3 and the ordinary sum of squares on the critical line. No such success is established here.
