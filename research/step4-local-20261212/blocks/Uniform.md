# A uniform lower estimate from the compressed shift

Use the notation of [Prediction](../local/proofs/Prediction.md). In particular $F(z)=(s-1)\zeta(s)/s$ for $s=1/2+10(1+z)/(1-z)$ belongs to $H^2$. The open disk zeros $\lambda$ are counted with multiplicities. Set $\alpha_\lambda=-\log|\lambda|$, $D=\sum\alpha_\lambda$ and $d=1-e^{-2D}$. Let $E_M$ denote the polynomials of degree less than $M$, $\Pi_N$ projection onto the first $N$ coefficients and $S$ the Hardy shift.

For every $M,j\ge1$ and every $Q\in E_M$ we have
$$
 \boxed{\quad
 \|\Pi_{M+j}(1-FQ)\|^2
 \ge d-O\left(\frac{\log^2(2+j)}{\sqrt j}\right).
 \quad}                                                     \tag{1}
$$
In particular this holds before optimizing $Q$, with constants independent of both sizes. Together with the full-norm upper from [the cutoff argument](cutoff.md) it gives
$$
 d-O\left(\frac{\log^2(2+k)}{\sqrt k}\right)
 \le \min_{Q\in E_M}\frac1k\sum_{j=1}^k
              \|\Pi_{M+j}(1-FQ)\|^2
 \le d+O\left(\frac{\log^2(2+M)}{\sqrt M}\right).              \tag{2}
$$
The key point is that removing many zeros by a finite Blaschke product costs no Hardy norm. We control the extra coefficients this creates by a compressed shift bound independent of the number and spacing of those zeros.

## 1. Counting and clearing factors

For $0<c<1/10$ let $B_c$ be the finite Blaschke product for $\alpha_\lambda\ge c$, with value one if there are none. Put $U_c=F/B_c$ and $L=\log(2/c)$. The local disk argument of Prediction §5 gives $O(\log(5+k))$ right zeros with $k\le|\Im s|\le k+1$. For a right zero $s=1/2+\delta+i\gamma$,
$$
 \alpha_\lambda=\tfrac12\log\left(1+\frac{40\delta}{(10-\delta)^2+\gamma^2}\right)
 \le\frac{10}{\gamma^2}.
$$
Hence $\#\{\alpha_\lambda\ge v\}\ll v^{-1/2}\log(2/v)$ for small $v$. Integration of this estimate implies
$$
 \sum_{\alpha_\lambda<4c}\alpha_\lambda\ll\sqrt c\, L.        \tag{3}
$$

We require the following three bounds, for all sufficiently small $c$:
$$
 \max_{|z|=e^{-2c}}|1/U_c(z)|\le e^{C L^2},\qquad
 \max_{|z|=e^{-c/2}}|1/B_c(z)|\le e^{C L^2},\qquad
 \max_{|z|=e^{-3c}}|1/B_{4c}(z)|\le e^{C L^2}.                \tag{4}
$$
Here and below $C$ denotes an absolute constant which may increase between occurrences. We prove all three without a separation assumption.

For any of these circles write $w=10(1+z)/(1-z)$, $s=1/2+w$. Then $\Re w\gg c$ and $|w|\ll 1/c$. For $\Re s\ge2$ the Euler product gives $|F|\ge1/4$. For $1/2\le\Re s\le2$, take $k=\lfloor |\Im s|\rfloor$ and center a disk at $2+i(k+1/2)$, reflecting for the lower half-plane. In this paragraph use the analytic function $(s-1)\zeta(s)/s$ in the $s$-plane. Its modulus at the center is at least $1/4$ and on the disk of radius $15/8$ is bounded by $9(k+5)$ by the fractional-part formula of Prediction (3). Jensen bounds the number of zeros in radius $7/4$ by $C L$. Divide by their disk Blaschke factors for radius $7/4$. The quotient is nonvanishing there, bounded above by $9(k+5)$ and has center modulus at least $1/4$. Harnack applied to the logarithm of the upper bound divided by its modulus gives a lower bound $e^{-CL}$ for the quotient at $s$, since the distance to the center is at most $\sqrt{5/2}<8/5$. Each Blaschke factor has modulus at least $|s-\rho|/4$, so
$$
 |F(z)|\ge e^{-CL}\prod_{\rho\ \mathrm{local}}\frac{|s-\rho|}{4}.    \tag{5}
$$
The zeros in this disk are called local only for this estimate.

For the first bound of (4) divide (5) by $|B_c|$. A local right zero removed by this division has $v=\rho-1/2$ and factor of modulus $|w-v|/|w+\bar v|$. Thus its numerator in (5) becomes $|w+\bar v|\ge\Re w\gg c$. Removing any nonlocal factor can only increase the modulus. Local left and line zeros already have $|s-\rho|\ge\Re w$. For any local unremoved right zero, $|\lambda|>e^{-c}$, so
$$
 |s-\rho|=\frac{20|z-\lambda|}{|1-z||1-\lambda|}
 \ge5|z-\lambda|\ge5(e^{-c}-e^{-2c})\gg c .
$$
Each of the $O(L)$ factors therefore costs at most $O(L)$ in the logarithm. Division at a removable point is understood by continuity. The first bound follows, including $\Re s\ge2$ by $|U_c|\ge |F|$ there. Also $1/U_c$ is analytic throughout a neighborhood of the disk of radius $e^{-2c}$.

For either remaining bound, let $B$ be the indicated product and $r$ the indicated circle radius. Every zero selected by $B$ has modulus at most $r-c/C$. At the point in question let $B'$ be the finite product for the local right zeros **not** selected, taking $B'=1$ for $\Re s\ge2$. The preceding lower argument now gives $|F/B'|\ge e^{-CL^2}$. Indeed the selected local factors have distance at least $5c/C$ in the $s$-plane, and the other local right factors were removed. The product $B B'$ divides $F$ with multiplicities, so $\|F/(BB')\|_2=\|F\|_2\le\sqrt{40}$. Point evaluation bounds the quotient by $\sqrt{40}/\sqrt{1-r^2}\ll c^{-1/2}$. Dividing this upper by the lower for $|F/B'|$ proves the other parts of (4). The auxiliary product $B'$ may vary with the point.

## 2. Two uses of the same shift bound

For a finite Blaschke product $B$ write $K_B=H^2\ominus BH^2$, $P_B$ for orthogonal projection onto $K_B$, and $V_B=P_B S|_{K_B}$. Then $P_B S=V_B P_B$ and $V_B^*=S^*|_{K_B}$ by invariance of $BH^2$. In the empty case $K_B=0$ and all the bounds below hold trivially.

For $|u|<1$ and $B(u)\ne0$, multiplication by
$$
 h_u(z)=\frac{1-B(z)/B(u)}{u-z}
$$
on the quotient by $BH^2$ inverts $uI-V_B$, since $(u-z)h_u=1-B/B(u)$. Hence its norm is at most $(1+|1/B(u)|)/(1-|u|)$ by the boundary modulus. The spectrum lies in the disk zeros of $B$. Indeed $K_B$ is finite dimensional, the inverse formula excludes all other interior points, and a unit modulus eigenvector would give equality in the orthogonal projection of its shift, hence an eigenvector of $S$ itself. The contraction bound excludes the exterior.

For the two circles enclosing the respective zeros in (4), the matrix Cauchy formula for powers gives
$$
 \|V_{B_c}^{j}\|\le e^{-cj/2+CL^2},\qquad
 \|V_{B_{4c}}^{N}\|\le e^{-3cN+CL^2}.                          \tag{6}
$$
The factor $1/(1-|u|)$ is absorbed in $e^{CL^2}$. Equivalently these bound the corresponding powers of $S^*$ on the two model spaces.

Set $N=M+j$ and $y=\Pi_N(FQ)$. For every $h\in H^2$,
$$
 \langle (S^*)^M B_c Q,B_c h\rangle
 =\langle Q,z^M h\rangle=0 .
$$
Consequently $(S^*)^M B_c Q\in K_{B_c}$, of norm at most $\|Q\|$. By the first bound of (6)
$$
 \|(I-\Pi_N)B_c Q\|\le e^{-cj/2+CL^2}\|Q\| .                  \tag{7}
$$
When the exponential is below $1/2$, the isometry of multiplication by $B_c$ gives $\|Q\|\le2\|\Pi_N B_c Q\|$. Exact formal multiplication gives $\Pi_N B_c Q=\Pi_N((1/U_c)y)$. For a multiplier $g$ analytic on a neighborhood of $|z|\le r$, $r<1$, the truncated multiplication has norm at most $r^{1-N}\max_{|z|=r}|g(z)|$, by conjugating by $\operatorname{diag}(1,r,\ldots,r^{N-1})$. The first bound in (4) proves
$$
 \|FQ\|\le \sqrt M\|F\|_2\|Q\|
 \le \exp(2cN+CL^2+C\log(2N))\|y\|.                           \tag{8}
$$

On the other hand $FQ\in B_{4c}H^2$. Write $FQ=y+z^N h$. By $P_B S=V_B P_B$, the second estimate of (6) and (8) yield
$$
 \|P_{B_{4c}} y\|
 =\|V_{B_{4c}}^N P_{B_{4c}}h\|
 \le \exp(-cN+CL^2+C\log(2N))\|y\|.                            \tag{9}
$$
This bounds the visible projection even when the full norm beyond the truncation is large.

## 3. Choice of radius

Take $c=A\log^2(2+j)/j$ with a sufficiently large absolute $A$. For all sufficiently large $j$, the exponential in (7) is below $1/2$ and that in (9) is at most $e^{-cN/2}$. This is uniform in $N\ge j$, since $L=O(\log j)$ and $\log(2N)/N$ decreases for $N\ge2$.

If $\|1-y\|>1$ the lower bound is automatic. Otherwise $\|y\|\le2$, so (9) implies
$$
 \|1-y\|^2\ge\|P_{B_{4c}}1\|^2-4e^{-cN/2}
 =1-\exp\left(-2\sum_{\alpha_\lambda\ge4c}\alpha_\lambda\right)-4e^{-cN/2}.
$$
The equality uses the projection of $1$ onto $B_{4c}H^2$, of norm $|B_{4c}(0)|$. Applying (3) and $N\ge j$ proves (1). The small indices are covered by increasing the constant. Averaging uses $\sum_{j\le k} j^{-1/2}\le2\sqrt k$ and proves (2). The bound still depends on the unknown $d$ and does not establish $d=0$.

### Optional zero-density improvement

The proof above needs only the local counting bound. With the classical [Selberg density estimate, stated in Simonič, *Explicit zero density estimate for the Riemann zeta-function near the critical line*](https://arxiv.org/abs/1910.08274), the lower errors in (1) and (2) improve further to $O(\log^{3/2}(2+j)/\sqrt j)$ and $O(\log^{3/2}(2+k)/\sqrt k)$ respectively. Indeed, integrating $N(1/2+u,T)\ll T^{1-u/4}\log T$ over $0<u<1/2$ gives $\sum_{0<\gamma\le T,\,\delta>0}\delta\ll T$. With $\alpha_\lambda\le20\delta/\gamma^2$, dyadic summation for $|\gamma|>T$ and the ordinary count below $T$ give
$$
 \sum_{\alpha_\lambda<4c}\alpha_\lambda
 \ll cT\log T+1/T\ll\sqrt{c\log(2/c)}
$$
on taking $T=(c\log(2/c))^{-1/2}$. Substitute this for (3) only.

The same count gives $\#\{\alpha_\lambda\ge c\}\ll T\log T+1/(cT)\ll\sqrt{\log(2/c)/c}$. In [Leakage (2)](../transfer/Leakage.md), taking $c=\log^3(N+1)/(4N)$ therefore improves the growth bound to $B_N\ll\sqrt{N}/\log N$. This is an upper on growth, with no conclusion that the limiting count is zero.

## 4. A single test using only the boundary values, below the first prime frequency

This gives a direct link between the norm obstruction in (2) and the exact Dirichlet series. It uses no zero list in the test. The derivation is a Poisson version of the logarithmic identity underlying [Prediction](../local/proofs/Prediction.md). It is important to keep the pole contribution even though the Dirichlet frequencies disappear.

For $0<h\le1/2$ define
$$
 W_h(w)=\frac{\cosh 1-\cosh(hw)}{(\cosh 1-1)(1-h^2w^2)},\qquad
 I_h=\int_{\mathbb R} W_h(it)\log|\zeta(1/2+it)|\,\frac{dt}{2\pi}
          +\int_0^{1/2} W_h(v)\,dv .
$$
The two apparent poles of $W_h$ are removable. Write $\rho=1/2+\delta+i\gamma$, counting zeros with multiplicity. Then
$$
 \boxed{ I_h=
    \sum_{\delta>0}\int_0^\delta \Re W_h(v+i\gamma)\,dv
    \ \asymp\ \sum_{\delta>0}\frac{\delta}{1+h^2\gamma^2}.}        \tag{10}
$$
In particular $I_{1/2}\asymp D$. This is an exact sign question at a **fixed** width. The upper needed is
$$
 \int_{\mathbb R}
  \frac{\cosh 1-\cos(t/2)}{1+t^2/4}\log|\zeta(1/2+it)|\,\frac{dt}{2\pi}
 \ \le\ -\int_0^{1/2}\frac{\cosh 1-\cosh(v/2)}{1-v^2/4}\,dv.       \tag{11}
$$
The reverse weak inequality holds unconditionally. Any strict positive slack on the left after moving the right side across is compatible with a sufficiently distant quartet. In addition
$$
 \lim_{h\downarrow0} I_h=\sum_{\delta>0}\delta
 \quad\text{in }[0,\infty].                                      \tag{12}
$$
This last limit counts horizontal distances without the inverse-square loss at large height. It is not a normalized mean.

### Proof of the identity

Use the Fourier convention $\widehat f(x)=\int f(t)e^{-ixt}\,dt$. The elementary formula
$$
 W_h(w)=\int_{-h}^h e^{x w}\,a_h(x)\,dx,\qquad
 a_h(x)=\frac{\sinh(1-|x|/h)}{2h(\cosh 1-1)}\quad (|x|\le h)
$$
follows by integrating the two exponentials. Extend $a_h$ by zero. Fix $b=2$ and let $\psi(t)=\int e^{itx} e^{b|x|}a_h(x)\,dx$. This is real, even and $O_h((1+t^2)^{-1})$ by integration by parts on each half, since the density is continuous and piecewise smooth. For the Poisson kernel $P_y(t)=y/(\pi(y^2+t^2))$ one has
$$
  P_b*\psi(t)=W_h(it),\qquad
 \tfrac12(P_{b-v}+P_{b+v})*\psi(t)=\Re W_h(v+it)
 \quad(0\le v\le1/2).
$$
Indeed the Poisson multiplier is $e^{-y|x|}$.

Write $u(t)=\log|\zeta(1/2+it)|$. It is absolutely integrable against $(1+t^2)^{-1}dt$ by Prediction §§2–3. The outer identity in [cutoff §1](cutoff.md) and conformal change of Poisson kernel give
$$
 P_b*u(t)=\log|H(z(b+it))|
 =\log|\zeta(1/2+b+it)|-K_{1/2}(t)
      +\sum_{\delta>0}K_\delta(t-\gamma),
$$
where $z(w)=(w-10)/(w+10)$ and
$$
 K_\delta(t)=\log\left|\frac{b+\delta+it}{b-\delta+it}\right|
       =\pi\int_0^\delta(P_{b-v}(t)+P_{b+v}(t))\,dv .
$$
The negative term is exactly the pole removal. The sum is the log modulus of the reciprocal of the inner factor. Multiply by $\psi(t)$ and integrate with measure $dt/(2\pi)$. Interchange of $P_b$ and the test follows from $P_b*|\psi|(t)\ll_h (1+t^2)^{-1}$. Interchange with the sum follows from the same bound uniformly for $b\pm v$ and $\sum\delta/(1+\gamma^2)<\infty$.

The absolutely convergent logarithm on $\Re s=1/2+b$ contributes zero. Indeed its real part is a sum of cosines of frequencies $\log(p^m)\ge\log 2>h$ while $\widehat\psi$ is supported in $[-h,h]$. Equivalently, only the constant term one and the first gap of the normalized absolutely convergent series were needed here. Each $K_\delta$ gives the indicated integral by the second Poisson formula. This proves equality in (10), including the factor $1/(2\pi)$.

### Strict positivity throughout the strip

Set $x=hv$, $y=h\gamma$, so $0\le x\le1/4$. The numerator of the real part after multiplying by the conjugate denominator, before division by the constant $\cosh 1-1$, is
$$
 (\cosh1-\cosh x\cos y)(1-x^2+y^2)+2xy\sinh x\sin y .
$$
It is bounded below by
$$
 \left(\tfrac{15}{16}(\cosh1-\cosh(1/4))
           -\tfrac14\sinh(1/4)\right)(1+y^2)>0,
$$
using $2|y|\le1+y^2$. The upper is $O(1+y^2)$ and $|1-(x+iy)^2|^2\asymp (1+y^2)^2$. This proves (10). For fixed $h=1/2$ compare term by term with the displacement formula in §1. For (12) the integrands tend pointwise to one and are uniformly bounded. Use dominated convergence for a finite total and Fatou's lemma for an infinite total.

### What the frequency gap actually supplies

One can discard prime frequencies **after** Poisson extension to $b=2$. Replacing that extension by the value of the pole-cancelled function there would omit the whole positive sum in (10). This is precisely where a derivation by naively shifting the series to the line would fail. Establishing (11) independently is still required. The same test applies to functions with a continuous Mellin perturbation far beyond the first frequency if they satisfy the same factorization and gap hypotheses. Having a gap by itself cannot justify that replacement.

Here the [perturbation of the fractional part](matrix.md) actually gives examples. At $b=2$ the nonconstant Mellin measure for $Z$ is supported at logarithmic distances at least $\log2$, with total variation bounded by
$$
 \zeta(5/2)-1+\tfrac23\|d_{\rm pert}\|_\infty M^{-3/2}<1 ,
$$
where $d_{\rm pert}$ denotes the perturbation called $d$ in that construction. The bound follows from the integer atoms by integral comparison and the continuous tail beyond $M\ge2$. The power series for $\log(1+u)$ therefore gives an absolutely convergent measure expansion with the same gap. The normalized model lies in $H^2$, continues through the circle off $1$ and tends to one along the radius to $1$, so the proof excluding a singular atom in Prediction §3 applies verbatim. It has no zero on or to the right of $\Re s=1$. The pole correction is unchanged. The inserted right zero consequently makes (10) strictly positive for the model. This rules out a proof of (11) based just on the gap, the pole, the exact gamma symmetry and the other shared properties. It does not rule out using the exact integer measure.
