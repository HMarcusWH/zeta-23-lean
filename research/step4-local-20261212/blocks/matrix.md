# A limitation of the Hardy-space and functional-equation bounds

The exact integer translation law of the fractional part is a substantially stronger input than its bounds, slopes, jumps and the zeta functional equation taken together. Here is a construction showing the distinction. It uses no unproved assertion about zeros.

## 1. Statement

Use $Y(x)=\{x\}$, $x>0$. Fix an integer $M\ge2$, a tolerance $0<\varepsilon<1/10$, a height $H$, and any finite list of Taylor coefficients of the regularized function in Prediction. There is a real perturbation $Y_*$ with the following properties.

* It agrees with $Y$ through $M$, and on a fixed neighborhood of **every** integer. In each unit interval it agrees off a set of length less than $\varepsilon$. It has the same unit jumps, takes values in $[0,1)$, and has derivative between $1-\varepsilon$ and $1+\varepsilon$ between jumps. The difference is smooth and decreases faster than every power at infinity.
* Its transform
  $$
  Z(s)=-s\int_0^\infty Y_*(x)x^{-s-1}\,dx\qquad (0<\Re s<1)
  $$
  is $\zeta(s)$ plus an entire function. It has the same pole and residue, real symmetry, exact gamma functional equation, no zeros on $\Re s\ge1$, the same trivial zeros and the same zeros with multiplicities through height $H$ in the critical strip. Its completed function has an even, strictly positive theta density. The prescribed coefficients of $(s-1)Z(s)/s$ agree exactly.
* Nevertheless $Z(3/4+iT)=0$ for an arbitrarily high $T>H$ where $\zeta(3/4+iT)\ne0$.

Consequently the model can match any fixed initial segment of the triangular matrices and can be arbitrarily close in the ordinary Hardy norm and in the operator norm of the rank-one perturbation below. Its reciprocal energy grows exponentially. **This is a counterexample to deductions from the listed properties alone.** The model does not have the exact period-one fractional part, or the zeta Dirichlet series.

## 2. A simultaneous spatial and Fourier constraint

Write $\widehat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\,dx$. We use real even Schwartz functions $d$ with $\widehat d=d$ such that $d$ vanishes for $|x|\le M$ and has zero integral on every unit interval. The primitive $\int_0^x d$ will also vanish off a small fixed set modulo one.

Take an integer $k>2M+6$. Choose a nonnegative smooth function $P$ of period $1/k$ with nonzero mean, supported modulo $1/k$ in an interval strictly inside $(0,1/k)$. Choose another nonnegative smooth function $A$ of period $k$ with nonzero mean, supported modulo $k$ on a compact subinterval of $(M+1,M+2)$. Take the two support intervals so short that their images and reflections modulo one, including the $k$ translates of the first by $j/k$, have union $E\subset(0,1)$ of length less than $\varepsilon$. Enlarge the intervals slightly inside the same constraints if needed. Let
$$
 A(\xi)=\sum_{j\in\mathbb Z}a_j e^{-2\pi i j\xi/k},\qquad a_0>0 .
$$
Let $T\to\infty$, $X=T^{1/3}$ and $b$ be a fixed nonnegative, nonzero smooth function compactly supported in $(1,2)$. Start with
$$
 h_0(x)=b(x/X) P(x)x^{1+iT}\quad (x>0),
$$
extended by zero. Write $h_n^{\rm cell}$ for its restriction to $[n/k,(n+1)/k]$ extended by zero. Each such piece is smooth. Only indices $n\asymp X$ occur.

We need a small correction to $A$ on each cell. For each such $n$, there exists a smooth $k$-periodic $A_n$ supported in the same allowed interval as $A$ with Fourier coefficients
$$
 a_j^{(n)}=0\quad (|n+j|\le k(M+1)),
 \qquad \|A_n-A\|_{C^r}=O_{r,L}(X^{-L})\quad\text{for all fixed }r,L.
$$
Indeed, the map taking a smooth function supported in the allowed interval to its Fourier coefficients at $|l|\le k(M+1)$ is onto. A relation would give a trigonometric polynomial vanishing on an interval. Fix a complex-linear right inverse and apply it to the entries $a_{l-n}$, rapidly decreasing in $n$. Subtract the resulting function times $e^{2\pi i n\xi/k}$ from $A$. This proves both assertions.

Define
$$
 \widehat h=\sum_n A_n\widehat {h_n^{\rm cell}},\qquad
 f(x)=T^{-2}x h''(x).
$$
In physical space $h$ is the sum of the translates $a_j^{(n)} h_n^{\rm cell}(x-j/k)$. Hence $f$ vanishes through $|x|\le M$, and the primitive $T^{-2}(x h'-h)$ does too. Both are supported in the physical intervals specified above. In Fourier space
$$
 \widehat f(\xi)=\frac{i}{2\pi T^2}\partial_\xi\big((2\pi i\xi)^2\widehat h(\xi)\big).
$$
Thus $\widehat f$ and its primitive vanish on $|\xi|\le M$ and outside the Fourier intervals specified above. In particular both $f$ and $\widehat f$ have zero integral in every unit interval. All these assertions hold exactly.

Let $p(x)=f(x)+f(-x)$ and form the real functions
$$
 d_1=\Re p+\widehat{\Re p},\qquad d_2=\Im p+\widehat{\Im p}.
$$
Fourier inversion on even functions gives $\widehat d_j=d_j$. Their primitives starting at zero vanish wherever the fractional part of $x$ is outside $E$.

## 3. Large Mellin values with bounded spatial amplitude

For $v$ on the positive half-line put $D_v(s)=\int_0^\infty v(x)x^{-s}\,dx$ whenever the integral converges. It is entire for the functions just constructed, since both physical and Fourier gaps hold. With $\sigma=3/4$ and $s_T=\sigma+iT$ we claim
$$
 \|d_j\|_\infty\ll1,\qquad
 (D_{d_1}(s_T),D_{d_2}(s_T))
 =-c X^{1-\sigma}(1+o(1),-i+o(1)),\qquad c>0.             \tag{1}
$$
Also $D_{d_j}$ and all fixed derivatives are $O_L(T^{-L})$ on each fixed compact set for every $L$.

In estimating Schwartz seminorms we may replace $\widehat h$ by $A\widehat h_0$ up to $O_L(T^{-L})$ for all $L$. This follows from the bounds for $A_n-A$, since only $O(X)$ cells occur and each fixed seminorm of each cell grows at most polynomially in $T$. To estimate the resulting physical expression write $y=x-j/k$. Its summands are $a_j$ times
$$
 T^{-2}(y+j/k)\frac{d^2}{dy^2}\big(b(y/X)P(y)y^{1+iT}\big).
$$
They are bounded by $C(1+|j|)$ before multiplication by $a_j$, proving $\|f\|_\infty\ll1$. Moreover $\|\widehat f\|_\infty\ll X/\sqrt T$. To see this, expand $P$ and its first two derivatives into absolutely convergent Fourier series. Each resulting integral has phase $T\log y+v y$ for real $v$, and a smooth amplitude whose supremum and total variation are $O(1+|j|)$ times the respective Fourier coefficient modulus. Indeed the remaining factors are powers of $y/X$, $b$ and its derivatives, and bounded multiples of $X/T$ or $(X/T)^2$. The second derivative of the phase has modulus at least $T/(4X^2)$. The second derivative estimate follows directly by bounding the interval where the first derivative has modulus at most $\sqrt T/X$ by $8X/\sqrt T$, then integrating by parts on either side. Summation gives the claimed bound.

For Mellin estimates on the real axis of integration, discard $|j|>kX/2$ at a cost smaller than every inverse power in all Schwartz seminorms. When using this replacement for integrals near zero, both the original and the retained expression vanish on $|x|\le M$ for large $T$. The retained terms have $x\asymp X$ positive. For $D_f(s_T)$ the term $j=0$ has main term
$$
 -a_0\int b(y/X)P(y)y^{-\sigma}\,dy
 \sim -2cX^{1-\sigma},\qquad
 2c=a_0\operatorname{mean}(P)\int b(v)v^{-\sigma}\,dv .
$$
The error from the other differentiated terms is $O(X^{1-\sigma}X/T)$. For $j\ne0$ the main phase becomes $T(\log y-\log(y+j/k))$. Its derivative has modulus $\gg T|j|/X^2$ with constants depending on $k$, and the second derivative divided by the first is $O(1/X)$. One integration by parts saves $O(X^2/(T|j|))$ relative to the absolute bound. Here the periodic amplitude and its first derivative are bounded. For the conjugate wave the phase is $-T(\log y+\log(y+j/k))$, saving $O(X/T)$. Reflected terms on the positive half-line are negligible. These estimates give the two leading terms in (1) before taking Fourier transforms.

For even $v$ with the two gaps, the cosine Mellin identity gives
$$
 D_{\widehat v}(s)=\chi(s)D_v(1-s),\qquad
 \chi(s)=2(2\pi)^{s-1}\Gamma(1-s)\sin(\pi s/2).
$$
This follows by integrating the cosine against $x^{-s}$ in $0<\Re s<1$ with an exponential convergence factor, then continuing. At $s_T$ the transform contribution is $O(T^{1/2-\sigma} X^\sigma)$ by Stirling and the physical absolute bound at $1-s_T$. Its ratio to $X^{1-\sigma}$ is $O((X^2/T)^{\sigma-1/2})=o(1)$. This proves (1).

For $s$ on any fixed compact set the physical integrals instead have phase $\pm T\log y$. Repeated integration by parts gains a factor $O(X/T)$ each time, against a fixed polynomial cost from $x^{-s}$ and interval length. Thus these integrals decay faster than every inverse power. The cosine Mellin identity proves the same for the Fourier terms off the poles of $\chi$. Use small enclosing circles and the maximum principle at those poles, and Cauchy estimates for derivatives.

## 4. Inserting a zero while keeping specified data

We can require prescribed finite homogeneous real linear conditions on values and derivatives of $D_d$ at any fixed finite list of points, including real and imaginary parts. Apply their joint map to the real space of allowed $d$ of §2 with the same $M,E$ and gap at least $M+1$, and choose a fixed right inverse on its finite-dimensional image. Subtract the images under that inverse of the conditions evaluated on $d_1,d_2$. Each correction is a linear combination of fixed allowed functions with coefficients smaller than every inverse power of $T$, by §3. Hence (1) and the compact estimates persist. Include the conditions that preserve the desired Taylor coefficients, and impose vanishing to full multiplicity at the finitely many original zeros in the strip through height $H$.

There are arbitrarily large $T$ with $0<|\zeta(3/4+iT)|\ll1$. For a direct check on $[V,2V]$, truncate the Dirichlet sum at $L=\lfloor V^{3/2}\rfloor$. Euler summation bounds the error by $O(L^{1-\sigma}/V+V L^{-\sigma})=O(1)$. The diagonal in the integrated square is $O(V)$, and the off-diagonal is
$$
 \ll\sum_{m<n\le L}\frac{(mn)^{-\sigma}}{\log(n/m)}
 \ll L^{2-2\sigma}\log(2L)=o(V).
$$
For the last estimate split at $m=n/2$ and use $\log(n/m)\ge(n-m)/n$ near the diagonal. Remove the isolated zeros from the positive-measure set with bounded values.

For such heights the two complex numbers in (1) form a well-conditioned real basis after division by $X^{1/4}$. Take a real combination $d$ of the two corrected functions with coefficients $O(X^{-1/4})$ satisfying $D_d(s_T)=-\zeta(s_T)$. In particular $\|d\|_\infty=O(T^{-1/12})$. Set
$$
 Y_*(x)=Y(x)-\int_0^x d(v)\,dv,\qquad Z(s)=\zeta(s)+D_d(s).
$$
The integral identity in §1 follows by parts. The exact support and primitive conditions give the endpoint and agreement assertions. Since the slopes are $1-d$ and the endpoints are unchanged, the full inequalities $0\le Y_*<1$ hold. The perturbation and its primitive are rapidly decreasing for each fixed model. These bounds are not uniform in all Schwartz seminorms as $T$ varies.

The identity $D_d(s)=\chi(s)D_d(1-s)$ proves the functional equation. Compact convergence, the imposed homogeneous conditions and Rouché's theorem applied to $(s-1)Z(s)$ and $(s-1)\zeta(s)$ on the boundary of $[0,1]\times[-H',H']$ in real and imaginary coordinates with $H'>H$ sufficiently close to $H$ give precisely the old zeros through height $H$ in the strip. One may choose the enlarged height between $H$ and the next ordinate.

For completeness there are no extra zeros on $\Re s\ge1$. Each fixed Schwartz seminorm of $d$ is polynomially bounded in $T$. Splitting the defining integral at a sufficiently large fixed power of $T$ and using $\|d\|_\infty\ll T^{-1/12}$ and the initial gap gives
$$
 |D_d(s)|\ll T^{-1/12}\log T\qquad (\Re s\ge1).
$$
One integration by parts also gives $|D_d(s)|\ll T^C/|\Im s|$ for some absolute exponent $C$ for this construction. These bounds suffice against $|\zeta(s)|\gg(\log(3+|\Im s|))^{-10}$ in this region. Here is an elementary verification. In $1\le\Re s\le2$, $|t|=|\Im s|\ge3$, Euler summation to $\lfloor t^2\rfloor$ and its derivative give upper bounds $O(\log |t|)$ and $O(\log^2 |t|)$ for $\zeta$ and $\zeta'$. The Euler product and $3+4\cos u+\cos(2u)\ge0$ give $1\le\zeta(\beta)^3 |\zeta(\beta+it)|^4 |\zeta(\beta+2it)|$ for $\beta>1$. At $\beta\ge1+\log^{-12}|t|$ up to $2$, this yields the lower bound $\gg\log^{-37/4}|t|$. Extending to $1$ costs $O(\log^{-10}|t|)$ by the derivative estimate. For bounded heights the same Euler product inequality as $\beta\downarrow1$ excludes line zeros at $1+it$ with $t\ne0$, and the pole is harmless. For $\Re s\ge2$ the Euler product gives a constant lower bound. Compare first to height $T^{C+2}$, then use the integrated bound beyond it. Reflection now gives the same trivial zeros on the left.

## 5. The positive theta kernel and the operator

In the theta formula of the project, write
$$
 A_*(u)=e^{u/2}\left(\sum_{n\ge1}e^{-\pi n^2 e^{2u}}
       +\int_0^\infty d(x)e^{-\pi x^2e^{2u}}\,dx\right).
$$
The added term is even by the Fourier transform of the Gaussian and $\widehat d=d$. Consequently $\Phi_*=(\partial_u^2-1/4) A_*$ is even. For $u\ge0$ each original summand in $\Phi_*$ is positive. The perturbation is bounded in absolute value by
$$
 \|d\|_\infty\int_M^\infty
 (4\pi^2 x^4 e^{9u/2}+6\pi x^2 e^{5u/2})e^{-\pi x^2 e^{2u}}\,dx .
$$
Dividing by the original first summand gives $O_M(\|d\|_\infty)$ uniformly for $u\ge0$. This preserves strict positivity. Integration by parts and the gamma integral give its bilateral transform as $\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)Z(s)$ at argument $s-1/2$. In particular this completion still has order one by the same double-exponential tail and the real asymptotic at $+\infty$.

At $s=1/2+10(1+z)/(1-z)$ write $F_*=(s-1)Z(s)/s$. Include $F_*(0)=F(0)$ in the finite matching conditions. The real construction of Prediction §2 applies with $Y_*$ in place of $Y$. By Mellin Plancherel,
$$
 \|F_*-F\|_{H^2}^2
 \le 20\int_1^\infty |Y_*(x)-Y(x)|^2\frac{dx}{x^2}
 \le 20\|d\|_\infty^2 .
$$
For the Hardy shift $S$ let $u=S^* F/F(0)$ and $Vx=Sx-\langle x,u\rangle e_0$, with inner product linear in $x$. Then $V^*V=I+u\otimes u$ and $\|V_*-V\|\le\|F_*-F\|_2/F(0)$. The formal reciprocal coefficients $g_j$ satisfy
$$
 V^{N-1}e_0=F(0)(g_{N-1},\ldots,g_0,0,\ldots),\qquad
 C_N=\|V^{N-1}e_0\|^2/F(0)^2 .
$$
These follow directly by convolution since both germs have real coefficients. For the perturbed data let $\lambda$ be the disk image of the inserted zero. Writing $p_N=\sum_{j<N}g_{*,j}z^j$ gives $F_*p_N=1+z^N h_N$, so
$$
 |\lambda|^{-N}=|h_N(\lambda)|
 \le \frac{\|F_*\|_2\sqrt{N C_{*,N}}}{\sqrt{1-|\lambda|^2}} .
$$
This proves exponential growth from below at every sufficiently large index despite the preceding estimates. The discrepancy is compatible with every fixed finite initial check, since the model is chosen after specifying the checks.

The excluded information is explicit. On the half-plane of absolute convergence $Z$ is the Mellin transform of $\sum_{n\ge1}\delta_n+d(x)\,dx$. The signed continuous part integrates to zero on every unit interval, and is nonzero because the inserted point was chosen away from the original zeros. It violates exact discreteness. Uniqueness of the transform follows by ordinary Fourier uniqueness on a vertical line after taking logarithms. A proof using the exact unit translation law, or another input distinguishing this continuous part, is not ruled out.

There are even exact periodization identities. Extend the perturbation $r(x)=-\int_0^x d(v)\,dv$ to the real line. It is Schwartz since $d$ is and its separate half-line integrals vanish. For $2\pi i\xi\,\widehat r(\xi)=-d(\xi)$ the right side vanishes in a neighborhood of each integer. Indeed the physical and Fourier supports in §2 stay in $E$ modulo one. Hence $\widehat r$ and all its derivatives vanish at the integers, including zero by continuity. Applying Fourier series to the periodization gives
$$
 \sum_{n\in\mathbb Z} P(x+n)r(x+n)=0
$$
for every polynomial $P$. These two-sided constraints still allow the perturbation.

## 6. A linear number of missing zeros at every sufficiently large height

Fix one of the nontrivial perturbations above. Write $h=\inf\{v>0:d(v)\ne0\}$. The stated gap gives $h\ge M$. In fact one can take $h\ge M+1$. The physical translates with $|n+j|\le k(M+1)$ were removed, the periodic Fourier intervals avoid $[-M-1,M+1]$ since $k>2M+6$, and the right inverse in §4 can be chosen on the image of the subspace with this stronger gap. The original two functions belong to that subspace.

For the rest of this section use the **centered variable** $z=s-1/2$. Let $X$ and $X_*$ be the completed functions for $\zeta$ and $Z$, and put $J=X_*-X$. For an entire function $G\not\equiv0$ let $m_G(w)$ denote its zero order, zero at a regular nonzero value. Count both signs of the ordinate and put
$$
 N_{\rm miss}(R)=\sum_{|\Im w|\le R}\big(m_X(w)-m_{X_*}(w)\big)_+ .
$$
Then
$$
 \boxed{\displaystyle\liminf_{R\to\infty}\frac{N_{\rm miss}(R)}{R}
          \ \ge\ \frac{2\log h}{\pi}.}                                      \tag{2}
$$
This is an asymptotic statement for each fixed model. It is compatible with matching every prescribed finite initial segment by changing the model.

### Logarithms in a half-plane

Here is the analytic estimate with details up to the boundary. If $B$ is a bounded analytic function on $\Re z>0$, not identically zero, then for a constant $a\ge0$
$$
 |B(x+iy)|\le \|B\|_\infty e^{-ax},\qquad
 \frac1R\log|B(Rz)|\ \longrightarrow\ -a\Re z
 \quad\text{in }L^1(\{\Re z>0,\ |z|<K\},dA)
 \tag{3}
$$
for each $K<\infty$, with $dA$ planar area. We normalize $\|B\|_\infty=1$. The logarithm has the representation
$$
 -\log|B(x+iy)|=ax+\int_{\mathbb R}
      \frac{x}{x^2+(y-t)^2}\,d\mu(t)
      +\sum_{\alpha}\log\left|\frac{z+\bar\alpha}{z-\alpha}\right|,
 \qquad z=x+iy,                                                        \tag{4}
$$
where $\mu$ is positive, $\alpha$ runs through the zeros with multiplicity, and
$$
 \int\frac{d\mu(t)}{1+t^2}<\infty,\qquad
 \sum_{\alpha}\frac{\Re\alpha}{1+|\alpha|^2}<\infty .
$$
For a derivation choose $c>0$ with $B(c)\ne0$ and map the half-plane to the disk by $w=(z-c)/(z+c)$. Jensen at zero gives $\sum_{\beta}(1-|\beta|)<\infty$ for the disk zeros $\beta$, which implies the displayed sum since $1-|\beta|^2=4c\Re\alpha/|\alpha+c|^2$. The product of
$$
 \frac{|\beta|}{\beta}\frac{\beta-w}{1-\bar\beta w}
$$
converges on compact subsets, since each factor differs from 1 by $O_r(1-|\beta|)$ on $|w|\le r<1$. After division by any finite partial product the modulus is at most 1 by the maximum principle on circles approaching the boundary. In the limit the quotient is bounded by 1 and zero-free. Its negative log modulus is a nonnegative harmonic function $u$. Applying the disk Poisson formula on circles of radii $r\uparrow1$ and taking a weakly convergent subsequence of $u(re^{i\theta})d\theta/(2\pi)$ gives the Poisson formula against a positive finite boundary measure, since those measures have fixed mass $u(0)$. The boundary point 1 contributes a multiple of $x/c$. At the point corresponding to $it$ the Poisson kernel is $(c^2+t^2)x/(c|z-it|^2)$. Absorb the prefactor $(c^2+t^2)/c$ into the measure, giving the stated integrability. Each disk factor has modulus $|(z-\alpha)/(z+\bar\alpha)|$, which gives (4).

Every term on the right of (4) is nonnegative, giving the pointwise bound in (3). For the convergence let $L\ge1$ and integrate on the right half-disk of radius $L$. When $|t|\le2L$ the integral of the Poisson kernel in (4) is at most $\pi L$ by integration first in $y$. For $|t|>2L$ it is $O(L^3/t^2)$ by distance. For a zero $\alpha=p+iq$, $p>0$, one has
$$
 \int_{\mathbb R}\log\left|\frac{x+iy+\bar\alpha}{x+iy-\alpha}\right|dy
 =\pi(x+p-|x-p|)=2\pi\min(x,p).
$$
Indeed, the integrand is the integral of $r/(r^2+(y-q)^2)$ from $|x-p|$ to $x+p$. Thus the half-disk integral is at most $2\pi Lp$ when $|\alpha|\le2L$. For $|\alpha|>2L$ use $\frac12\log(1+4xp/|z-\alpha|^2)$ to bound it by $O(L^3p/|\alpha|^2)$. Divided by $L^3$ each integral tends to zero for a fixed point and is dominated respectively by $C/(1+t^2)$ or $Cp/(1+|\alpha|^2)$. Tonelli and dominated convergence show that the last two terms of (4) have combined area integral $o(L^3)$. Set $L=KR$ and rescale to obtain (3). Undoing the constant normalization has no effect on the limit.

### Applying the estimate to the exact gamma quotient

For $s=1/2+z$ consider the bounded analytic functions on the right half-plane
$$
 B_1(z)=h^z D_d(s),\qquad
 B_2(z)=\frac{s-1}{s^2}\zeta(s).
$$
For the first, the bound follows from $\int_h^\infty |d(v)|v^{-1/2}dv<\infty$. For the second, use
$$
 \frac{s-1}{s}\zeta(s)=1-(s-1)\int_1^\infty\{v\}v^{-s-1}\,dv
$$
and divide by $s$. Because $B_2(x)\sim1/x$ on the positive ray, its $a$ in (3) vanishes.

The same is true of $B_1$ when $h$ is the actual lower support endpoint as chosen above. Indeed
$$
 B_1(z)=\int_0^\infty e^{-zt}\psi(t)dt,\qquad
 \psi(t)=h^{1/2}e^{t/2}d(he^t).
$$
If $a>0$, let $\varphi$ be any smooth function supported on a compact subset of $(0,a)$ with upper support endpoint $b<a$. Fourier inversion against this test gives, for $x>0$,
$$
 \int_0^\infty\psi(t)\varphi(t)dt
 =\frac1{2\pi}\int_{\mathbb R} B_1(x+iy)
       \left(\int_{\mathbb R} e^{(x+iy)t}\varphi(t)dt\right)dy .
$$
The inner integral is $O_\varphi((1+x^2)e^{bx}/(1+y^2))$ by two integrations by parts for $|y|>1$ and the direct bound otherwise. By (3) the right side tends to zero as $x\to\infty$. This forces $\psi=0$ on $(0,a)$, contrary to the definition of $h$.

The gamma factors cancel in $J/X=D_d(s)/\zeta(s)$. By (3) on the right half-plane, then by evenness on the left,
$$
 \frac1R\log\left|\frac{J(Rz)}{X(Rz)}\right|
       \ \longrightarrow\ -(\log h)|\Re z|\qquad\text{in }L^1_{\rm loc}(\mathbb C).
 \tag{5}
$$
The extra rational factor from $B_2$ has no effect. Each scaled log of a linear factor has area norm $O_K((1+\log R)/R)$ on $|z|<K$ by local integrability of $\log|z|$ and translation. The common boundary has area zero, and (3) already covers the full half-disks. Thus no convergence of boundary values is needed.

### Counting the missing multiplicities

For a smooth compactly supported test $\phi$ apply the distributional Laplacian to (5). Locally factoring an analytic function at each zero and using $\Delta\log|z|=2\pi\delta_0$ gives
$$
 \frac1R\sum_w \big(m_X(w)-m_J(w)\big)\phi(w/R)
 \ \longrightarrow\ \frac{\log h}{\pi}\int_{\mathbb R}\phi(iy)\,dy ,
$$
since $\Delta|\Re z|$ is twice line measure on the imaginary axis. The sum uses only the compact support of the test after scaling. At every site
$$
 (m_X-m_J)_+=(m_X-m_{X_*})_+
$$
because $X_*=X+J$. Now take $0\le\phi\le1$ supported in $|\Im z|<1$ and equal to one on the imaginary segment $|\Im z|\le1-\eta$, for any $0<\eta<1$. The finite signed sum divided by $R$ is at most $N_{\rm miss}(R)/R$. Taking the lower limit and sending $\eta$ to zero proves (2). The proof only needs smooth tests for the signed counts. It makes no passage from their distributional convergence to convergence for a discontinuous indicator.

The same bound holds for **new** multiplicities. Interchange $X$ and $X_*$, replacing $J$ by $-J$. The analogue $(s-1)Z(s)/s^2$ of $B_2$ is bounded analytic on the same half-plane and still asymptotic to $1/x$ on the positive ray, by the bound on $B_1$. Thus
$$
 \liminf_{R\to\infty}\frac1R\sum_{|\Im w|\le R}|m_X(w)-m_{X_*}(w)|
 \ \ge\ \frac{4\log h}{\pi}.
$$
More locally, using tests inside $a<\Im z<b$ shows that in each fixed scaled band $aR<\Im w<bR$ the lower limit of each one-sided count divided by $R$ is at least $(b-a)\log h/\pi$. These inequalities concern changes of the divisor, regardless of whether the sites lie on the critical line.
