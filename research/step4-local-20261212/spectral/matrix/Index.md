# Strictly positive subspaces in the linear-cutoff Weil matrices

## Two estimates at unbounded apertures

Take the direct canonical Weil matrix with physical Euclidean metric on the Fourier coefficients. Either $K=\lfloor L/4\rfloor$ or $K=\lceil L/4\rceil$ is allowed. In each parity we work inside the eight-moment seed space of the Encabulator. Here we extend the mathematical coefficient convention to the complexified spaces at arbitrary cutoffs. The finite checker itself accepts only rational input with $K=\lceil L/4\rceil\le12$. Our lower counts for strictly positive eigenvalues also hold on the larger parity spaces. The upper counts below extend to those spaces with $O(1)$ extra dimensions.

**Strict sign.** For every sufficiently large integer $n$, at every $L\in[n,n+1]$ except a set of measure $O(e^{-n/2000})$, **each** parity has at least $0.13L$ strictly positive eigenvalues. In particular more than half of each parity space is positive on those apertures. The excluded sets admit covers by $O(n^2)$ intervals of exponentially small length. For any fixed offset $t\in[0,1]$ outside a set of Hausdorff dimension zero, this conclusion holds at $L=n+t$ for every sufficiently large integer $n$.

**Small negative part outside a subspace.** For every sufficiently large real $L$, without excluding any apertures, the number of eigenvalues strictly below $-e^{-L/\log L}$ in either parity is at most
$$
 \left(\frac{15}{416}+o(1)\right)\frac{L}{\log L}. \tag{1}
$$
This counts eigenvalues below a moving negative threshold. It leaves open both the number of smaller-magnitude negative eigenvalues and the worst eigenvalue. Neither estimate proves the independent spectral upper bound.

**Inputs.** The trace method in Sections 2–3 was inspired by the preprint of [Alpöge and Furman, §§2–6](https://arxiv.org/abs/2608.13637). We give the estimates and the separation argument used here, with no numerical or theorem-level assumption from that preprint. The inputs for the strict sign are the classical Weil explicit formula, Riemann–von Mangoldt counting, the prime number theorem, Stirling asymptotics and the classical fixed-strip zero-density bound, for example [Ingham (1940)](https://doi.org/10.1093/qmath/os-11.1.201). Section 7 alone uses the published [Guth–Maynard density estimate](https://annals.math.princeton.edu/2026/203-2/p06). There is no assumption of RH, simplicity, a lower gap for all zeros, or a terminal arithmetic bound.

## 1. The rational transform of the actual slice

Let $z=(\rho-1/2)/i=\gamma-i\delta$, where $\rho$ is a nontrivial zero with multiplicity $m_\rho$. Use
$$
 f(x)=L^{-1/2}\mathbf 1_{[0,L]}(x)\sum_{k=-K}^K u_ke^{i\omega kx},
 \quad \omega=2\pi/L,\quad F(z)=\int f(x)e^{-izx}\,dx.
$$
The direct form on the legal vectors is
$$
 W(f,f)=\sum_\rho m_\rho F(z)\overline{F(\bar z)},\qquad
 F(z)=\frac{1-e^{-iLz}}{i\sqrt L}R_u(z),\quad
 R_y(z)=\sum_k\frac{y_k}{z-k\omega}. \tag{2}
$$
The same notation $R$ applies to $u$. This is the physical normalization of the [canonical source](https://github.com/HMarcusWH/zeta-23-lean/blob/f6471f0e2027e2aaaca1315e0768826ee01e5840/Zeta23/CCM/CanonicalSourceChannels.lean). Write $b=L^2/(16\pi^2)$. In the [directional model](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/discovery/analysis/WEIL.md) we impose $\sum k^j y_k=0$ for $0\le j\le7$ and $u_k=(b+k^2)y_k$. Then
$$
 R_u(z)=(b+z^2/\omega^2)R_y(z).
$$
Indeed the correction terms from polynomial division are the first two moments. The pole values vanish, and the six vanishing physical moments ensure regularity and absolute convergence. The resulting dimensions are $K-3$ in even parity and $K-4$ in odd parity by the Vandermonde determinant. In a fixed parity $p=\pm1$, $F(-z)=p e^{iLz}F(z)$. A single complex linear condition $F(z)=0$ at one member of a quartet off the line kills the terms of the whole quartet. Each site on the line contributes nonnegatively. We use complex dimensions throughout. The real symmetric matrices have the same eigenvalue counts by complexification.

A convenient parametrization places a polynomial in the inverse square of $z$. Set $e=1$ for even seeds, $e=0$ for odd seeds. For $S>0$ define
$$
 D(z)=\prod_{k=1}^K(1-k^2\omega^2/z^2),\qquad
 R_y(z)=z^{-e}\frac{P(S^2/z^2)}{D(z)}. \tag{3}
$$
Any $P$ of degree at most $K$ divisible by $x^M$ with $M\ge5$ gives a legal seed. The rational function has at most simple poles at the Fourier nodes, including a possible simple pole at zero for $e=1$. It decays as $O(|z|^{-2M-e})$. Taking residues recovers $y$, and its expansion at infinity proves all eight cancellations. This linear map is injective. The numerator degree budget $K$ is what limits the construction below.

## 2. A local compression with two trace bounds

We prove the separation statement needed for polynomial interpolation. Fix $0<A<B$ and let $T\to\infty$. Write $I=[AT,BT]$ and $N=(B-A)T\log T/(2\pi)$, so there are $N+o(N)$ zeros with ordinates in $I$, counting multiplicities. We show that at least
$$
 (2/3-o(1))N \tag{4}
$$
distinct line sites in $I$ can be selected at mutual distances at least $T^{-3}$, each at complex distance at least $T^{-3}$ from every off-line site. In particular there are at most $(1/6+o(1))N$ off-line pairs with positive ordinate there. A pair means $z,\bar z$ in the coordinates of (2).

Fix $0<\theta<1$. Set $h=\theta\log T$, $X=e^h$, $\alpha_k=AT+2\pi k/h$ for $0\le k<d=\lfloor (B-A)Th/(2\pi)\rfloor$. Use an even real smooth cutoff $0\le\chi\le1$, equal to one for $|x|\le h/2-2$ and supported on $|x|\le h/2-1$, with fixed translated transitions. Put $f_k(x)=h^{-1/2}\chi(x)e^{i\alpha_k x}$ and $a=h^{-1}\int\chi^2=1+O(1/h)$. This is a separate auxiliary Fourier system. Let $G$ be its Weil matrix divided by $ah$. On the zero side
$$
 v(z)_k=\frac{\widehat\chi(z-\alpha_k)}{h\sqrt a},\qquad
 G=\sum_\rho m_\rho v(z)v(z)^{\mathsf T}. \tag{5}
$$
The hat uses the same sign as in (2). The transpose occurs because the cutoff is real and even. For real $z$, $v(z)$ is real and $\|v(z)\|^2\le1$ by Bessel's inequality on the interval of length $h$. The full matrix is Hermitian by pairing $z$ with $\bar z$. We establish
$$
 \operatorname{tr}G=N+o(N),\qquad
 \|G\|_{\rm HS}^2\le (1/\theta+\theta/3+o(1))N . \tag{6}
$$

**Archimedean part.** In the physical explicit formula the combined gamma and logarithmic multiplier is
$g(t)=\Re\psi(1/4+it/2)-\log\pi$, with $\psi=\Gamma'/\Gamma$ and Fourier measure $dt/(2\pi)$. On the positive band $[AT/2,2BT]$ it differs from $\log T$ by $O(1)$. Uniformly for each $k$,
$$
 \int |g(t)-\log T|^2|\widehat f_k(t)|^2\frac{dt}{2\pi}=O(1).
$$
On the band this follows by Plancherel. Outside it, $|t-\alpha_k|\gg T+|t|$ and repeated integration by parts gives $|\widehat f_k(t)|\ll_j h^{-1/2}|t-\alpha_k|^{-j}$ for $j\ge1$, since each derivative of the taper has bounded integral. Stirling gives $|g(t)|\ll\log(2+|t|)$. The synthesis operator for $f_k$ is a contraction by orthogonality before tapering. Thus the remainder multiplier gives Hilbert–Schmidt norm $O(\sqrt d/h)$ after scaling. The Gram matrix $B_0$ of $f_k$ has $0\le B_0\le I$ and trace $ad$. Hence $\|I-B_0\|_{\rm HS}^2\le(1-a)d=o(d)$. The complete Archimedean part is $\theta^{-1}I+o_{\rm HS}(\sqrt N)$, where the subscript means the error norm is $o(\sqrt N)$.

**Poles.** The two pole evaluations use Fourier arguments $\pm i/2$. Integrating the tapered exponential by parts twice gives $|\widehat f_k(\pm i/2)|\ll h^{-1/2}T^{-2}e^{h/4}$. Their scaled rank-two contribution is $o(1)$ in trace norm.

**Prime part.** Up to the overall minus sign the prime operator before compression is
$$
 B_1=\sum_{2\le m\le X} c_m\big(\tau_{\log m}+\tau_{-\log m}\big),
 \qquad c_m=\Lambda(m)/\sqrt m,\quad (\tau_s f)(x)=f(x-s).
$$
Terms past $X$ have zero overlap. Write $B_2$ for the matrix of this operator on $f_k$, divided by $ah$. In its trace, a fixed signed shift $s=\pm\log m$ gives the geometric sum $\sum_k e^{-i\alpha_k s}$ times an overlap of magnitude at most one. Nonzero overlap forces $|s|\le h-2$, and the geometric sum is $O(h)$ since $|s|\ge\log2$. This gives $\operatorname{tr}B_2=O(\sqrt X\log X)=o(N)$.

For the second moment, Bessel on the untapered exponentials gives
$$
 \|B_2\|_{\rm HS}^2\le (ah)^{-2}\sum_k\|\chi B_1 f_k\|_2^2 .
$$
Each diagonal shift contributes at most $1-|s|/h$ to the squared norm before its coefficient is included. The total diagonal bound is
$$
 \frac{2d}{a^2h^2}\sum_{m\le X}\frac{\Lambda(m)^2}{m}
 \left(1-\frac{\log m}{h}\right)=(1/3+o(1))d .
$$
Indeed partial summation from the prime number theorem gives $\sum_{m\le y}\Lambda(m)^2/m\sim(\log y)^2/2$, and averaging this over $\log y$ up to $h$ gives $h^2/6$.

For distinct shifts $s,t$ the overlap is bounded by one and vanishes unless $|s-t|\le h-2$. Its phase sum is $O(h/\min(|s-t|,h-|s-t|))$. For opposite signs or $|s-t|\ge1/2$ this gives $O(h)$, with total absolute cost $O(hX\log^2 X)$ before scaling. For equal signs and $0<|s-t|<1/2$, the indices $m,l$ are comparable and the phase sum is $O(hm/|m-l|)$. Multiplication by $c_m c_l$ and harmonic summation cost $O(hX\log^3 X)$ before scaling. After division by $(ah)^2$ both costs are $o(N)$ because $\theta<1$ is fixed. This proves $\|B_2\|_{\rm HS}^2\le d/3+o(N)$. The cross term with $\theta^{-1}I$ is $o(N)$ by the trace estimate. Using $d\sim\theta N$ gives (6).

## 3. Separating selected ordinates from collisions

In (5) restrict to $I'=[AT-\sqrt T,BT+\sqrt T]$. For sites outside it, repeated integration by parts gives
$|\widehat\chi(z-\alpha_k)|\ll_j e^{h/4}|z-\alpha_k|^{-j}$ for $j\ge1$. With $O(\log(2+t))$ zeros per unit interval at height $t$ by Riemann–von Mangoldt, the sum of omitted trace norms is
$$
 \ll_j d h^{-2} e^{h/2} T^{(1-2j)/2}\log T=o(1)
$$
for $j=4$. The collar adds only $o(N)$ sites. Denote the number of off-line pairs in $I'$ counting multiplicity by $b$.

Mark each line site in $I$ within $T^{-3}$ of any off-line site. For each marked site choose one such pair in $I'$. Replace its vector by the real part of that pair's vector. Among unmarked sites take a maximal $T^{-3}$-separated subset, of size $r$, and replace all other unmarked vectors by those at their closest representatives. Keep the $o(N)$ line sites in the collar unchanged in the positive matrix below. For both replacements the vector error is $O(hT^{-3})$. To see this, Bessel applied to the differentiated Fourier integral bounds the vector derivative by $O(h)$ in the strip $|\Im z|\le T^{-3}$. Thus the total trace norm of the changes is $O(NhT^{-3})=o(1)$, preserving (6).

Write the resulting matrix as $P+Q$. The unmarked terms and collar line terms give $P\succeq0$ with rank at most $r+o(N)$ and trace at most $N-2b+o(N)$. Each off-line pair with vector $x+iy$ contributes $2m(xx^{\mathsf T}-yy^{\mathsf T})$, and all its assigned marked terms just increase the coefficient of $xx^{\mathsf T}$. Therefore the positive index of $Q$ is at most $b$.

For any such decomposition,
$$
 \operatorname{rank}P\ge 4\operatorname{tr}(P+Q)-2\operatorname{tr}P
 -4b-\|P+Q\|_{\rm HS}^2 .
$$
In fact, write $Q=Q_+-Q_-$ with orthogonal nonnegative parts. The cross term between $P-Q_-$ and $Q_+$ is nonnegative. The first summand has positive index at most $\operatorname{rank}P$, so its squared Hilbert–Schmidt norm is at least $2\operatorname{tr}(P-Q_-)-\operatorname{rank}P$ by the scalar square inequality on the positive eigenvalues. The second summand costs at least $4\operatorname{tr}Q_+-4b$. Adding gives the displayed inequality, even after discarding $2\operatorname{tr}Q_-$. Substitution gives $r\ge(2-1/\theta-\theta/3-o(1))N$. Letting $\theta$ increase to one proves (4). This deduction avoids assuming a uniform separation theorem for arbitrary zeros.

## 4. Choosing samples and controlling products

Fix an integer $n$ and use the same heights for every $L\in[n,n+1]$. Set
$$
 r=391/2000,\qquad C=9/5,\qquad a_0=1/1000,\qquad
 H=2\pi r n/\log n,\qquad S=CH .
$$
Here $r$ is a fixed real constant distinct from the rank in Section 3. Choose a set $\mathcal A$ of line ordinates $a\in[a_0 H,H]$, separated from each other and from every off-line site by at least $H^{-3}$, such that the measures
$$
 \frac1n\sum_{a\in\mathcal A}\delta_{a/H}\ \longrightarrow \frac{2r}{3}\mathbf 1_{[a_0,1]}(v)\,dv \tag{7}
$$
converge weakly. Here $\delta_x$ denotes a unit mass. For a fixed finite partition, (4) at $T=H$ supplies the required counts up to $o(n)$ in each cell. Remove sites within one unit of each division point at cost $O(\log H)$ per division, and thin down to the target counts with any fixed small relative loss. Let the partition mesh and relative loss decrease to zero sufficiently slowly by a diagonal choice. In particular
$$
 d=|\mathcal A|=(0.130203+o(1))n .
$$

Let $\mathcal B$ contain one site from every distinct off-line pair with positive ordinate through $S$. Write $b_0=|\mathcal B|$. The measures $n^{-1}\sum_{z\in\mathcal B}\delta_{\Re z/H}$ have all weak limits dominated by $r\,dv/6$ on $[0,C]$. Indeed (4) leaves at most this many pairs locally away from zero in scaled coordinates, and the total zero count gives $O(\varepsilon n)+o(n)$ sites below $\varepsilon H$. In particular $b_0\le (Cr/6+o(1))n$.

The interpolation cost satisfies the following bound uniformly for $a\in\mathcal A$.
$$
 \sum_{y\in(\mathcal A\setminus\{a\})\cup\mathcal B}
 \log\frac1{|1-y^2/a^2|}
 \le n r\left(\frac23\cdot0.83+\frac16\cdot1.07+o(1)\right). \tag{8}
$$
To justify the singular limit, set $u=a/H$, $v=\Re y/H$. For off-line sites replace the summand by the positive part of $g_u(v)=-\log|1-v^2/u^2|$ away from $v=u$. This is an upper bound because $|a\pm y|\ge|a\pm\Re y|$. Close to $u$ the original summands are bounded above by $4\log H$ using $|a-y|\ge H^{-3}$, $|a+y|\ge a$ and $a\le H$. Riemann–von Mangoldt bounds the count with $|v-u|\le s$ by $O(sn+\log n)$ for $0<s<a_0/2$. Integrating this count against $ds/s$ down to $H^{-4}$, and paying the cap for the innermost sites, bounds the positive cost for $|v-u|<s$ by
$$
 O\big(ns(1+|\log s|)+\log^2 n\big).
$$
Hence we may truncate the singularity and pass to (7) and the weak upper bound for $\mathcal B$. The estimates are uniform by taking a subsequence of any proposed violating $u$ converging in $[a_0,1]$. For real line sites keep the signed integrand. Extending its integral from $[a_0,1]$ to $[0,1]$ can only increase it, since $v\le a_0\le u$ on the added part.

For $0<u\le1$ the required elementary bounds are
$$
 \int_0^1 g_u(v)\,dv<0.83,\qquad
 \int_0^C [g_u(v)]_+\,dv\le 2\sqrt2-2\log(1+\sqrt2)<1.07.
$$
For the first, the integral is $2-\log(u^{-2}-1)-u\log((1+u)/(1-u))$ for $u<1$, with continuous endpoint value. Its derivative is $2/u-\log((1+u)/(1-u))$, strictly decreasing with unique root $u_*<0.834$. At the root the value is $\log(u_*^2/(1-u_*^2))<0.83$. For the second, substitute $v=ut$ and integrate up to $\sqrt2$ where the positive part ends. This proves (8).

## 5. Chebyshev interpolation and the high tail

Write $T_j$ for the Chebyshev polynomial $T_j(\cos t)=\cos jt$. Let
$$
 M=\left\lceil n/\sqrt{\log\log n}\right\rceil,\qquad J=K-M-b_0-d+1 .
$$
For sufficiently large $n$, $M\ge5$ and $J>0$. Use (3) with the polynomial
$$
 P(x)=x^M T_J(2x-1)
 \prod_{y\in\mathcal B}(1-y^2 x/S^2)
 \sum_{a\in\mathcal A}\lambda_a
 \prod_{y\in\mathcal A\setminus\{a\}}(1-y^2 x/S^2). \tag{9}
$$
The degree is at most $K$. Evaluation at $x=S^2/a^2$ leaves just the coefficient $\lambda_a$ times nonzero factors, so this gives $d$ independent directions in either parity. It kills every off-line pair through $S$, including the terms of their negative-ordinate partners by parity.

Set $v_a=R_u(a)$ and $t=|\Re z|\ge S$ with $|\Im z|\le1/2$. We claim
$$
 |R_u(z)|\le e^{-0.002 n}\left(\frac{S}{t}\right)^{2M-2}
 \sum_{a\in\mathcal A}|v_a| . \tag{10}
$$
Indeed, compare separately the term for $\lambda_a$ to its value at $a$.

* The physical factor $(b+z^2/\omega^2)z^{-e}/D(z)$ costs at most $O((t/S)^2)e^{o(n)}$ in the ratio. Here $a\ge a_0H$, $K\omega=O(1)$ and $\log|D(z)|=O(n/S^2)$, with the analogous bound at $a$.
* The ratio from $x^M$ is at most $(S/t)^{2M}$. Each numerator $|1-y^2/z^2|\le1+O(1/S)$ because $0\le\Re y\le S$ and the imaginary parts are bounded. The products of these factors cost $e^{o(n)}$. The denominator products cost at most the exponential of (8).
* At a sample, $T_J(2S^2/a^2-1)\ge\tfrac12\exp(2J\operatorname{arcosh} C)$. At $z$, $w=2S^2/z^2-1$ is within $O(1/S)$ of $[-1,1]$. Thus $|T_J(w)|\le\exp(O(J/\sqrt S))=e^{o(n)}$. To see this write $w=(\zeta+\zeta^{-1})/2$ with $|\zeta|\ge1$. Then $(|w-1|+|w+1|)/2=\cosh(\log|\zeta|)$ and $T_J(w)=(\zeta^J+\zeta^{-J})/2$.

The lower bound $2\operatorname{arcosh} C>2.385$ leaves the following margin before $o(n)$ losses.
$$
 2.385\left(\frac14-r\left(\frac23+\frac C6\right)\right)
 - r\left(\frac{2\cdot0.83}{3}+\frac{1.07}{6}\right)
 =\frac{29807}{12000000}>0.0024 .
$$
This proves (10).

Impose one further equation $F(z)=0$ per off-line quartet with $S<t\le Y=S\sqrt{\log n}$ and $|\delta|>0.001$. This costs $o(n)$ dimensions, since for fixed $\sigma>1/2$ the classical estimate $N(\sigma,Y)\ll_\sigma Y$ suffices and $Y=o(n)$. The choices may depend on the zeros. For all surviving sites above $S$,
$$
 e^{|\delta|L}(S/t)^{4M-4}
 \le e^{0.001(n+1)}(S/t)^4
$$
for large $n$. Below $Y$ this is immediate. Above $Y$ the extra exponent $(4M-8)\log(t/S)$ is at least $(2+o(1))n\sqrt{\log\log n}$, more than the entire $L/2$ cost.

Write $V^2=\sum_a|v_a|^2$. The modulus of the exponential numerator product in (2) is at most $4e^{|\delta|L}$. By (10), Cauchy–Schwarz and $\sum_{t>S}m_\rho(S/t)^4=O(n)$ from zero counting, the absolute contribution of all surviving sites above $S$ is bounded by
$$
 \frac{O(nd)}{L}e^{-0.004n+0.001(n+1)}V^2 . \tag{11}
$$
The remaining line contributions below $S$ are nonnegative. The selected sites alone give
$$
 \frac4L\sum_{a\in\mathcal A}\sin^2(aL/2)|v_a|^2 .
$$
Whenever every $|\sin(aL/2)|\ge e^{-0.001 n}$, this exceeds (11) for all $V>0$. Equations (3) and (9) ensure $V>0$ on every nonzero vector in this subspace.

## 6. Aperture exceptions and conclusion

For one selected $a$, failure of the sine condition on $[n,n+1]$ is covered by $O(1+a)$ intervals of length $O(e^{-0.001n}/a)$. This follows from the linear lower bound for $|\sin x|$ by distance to $\pi\mathbb Z$. The union over $d=O(n)$ samples costs $O(ne^{-0.001 n})=O(e^{-n/2000})$ in measure and uses $O(n^2)$ intervals of exponentially small length. The sample set is independent of the aperture within this unit interval. The same exceptional set works for both parities and either rounding of $K$. Translating the covers by $-n$, their lengths to any positive power are summable over $n$. This proves the Hausdorff dimension assertion for the limsup.

The space remaining in (9) has dimension $(0.130203+o(1))n$ after the additional equations, hence at least $0.13L$ for large $n$. Strict positivity and the spectral theorem give the first assertion. The construction certifies the existence of positive subspaces without computing the unknown zero locations or giving a lower bound uniform in $L$ for their physical Rayleigh quotients.

## 7. A graded height cutoff for every aperture

Here we prove (1) separately, with no phase selection and no separation lemma. Use
$$
 p(d)=\frac{30}{13}(1/2-d),\qquad
 \max_{0\le d\le1/2} d\,p(d)=\frac{15}{104}.
$$
The Guth–Maynard estimate gives $N(1/2+d,Y)\le Y^{p(d)+o(1)}$ for each fixed $0<d<1/2$. For $d=0$ the usual zero count is stronger than this bound.

Fix $c>15/416$. Partition $[0,1/2]$ into finitely many bins $[d_i,d_{i+1}]$ so fine that $d_{i+1}p(d_i)<4c$ for each bin. Choose $\alpha_i>0$ with
$$
 d_{i+1}<4c\alpha_i,\qquad \alpha_i p(d_i)<1 .
$$
This uses only finitely many fixed exponents. In a parity space require the first $2J$ physical moments, starting at order zero, to vanish, where $J=\lceil cL/\log L\rceil$. By parity this costs at most $J$ independent equations. For each off-line quartet with $|\delta|$ in bin $i$ and $|\gamma|\le L^{\alpha_i}$ require $F(z)=0$ at one site. By the density bound the total cost of these conditions is $o(L/\log L)$. A boundary can be placed in either bin. Every site on the line contributes nonnegatively.

For a physical unit vector, let $A=K\omega=O(1)$. At $t=|\Re z|>L^{\alpha_i}$ the geometric expansions of $R_u(z)$ and $R_u(\bar z)$ start only at order $2J$. Each is bounded by
$$
 \frac{\sqrt{2K+1}}{t}\frac{(A/t)^{2J}}{1-A/t}.
$$
Using (2) and the finite inverse-square mass of the nontrivial zeros, the absolute contribution in bin $i$ is at most
$$
 O(1)e^{d_{i+1}L}(A/L^{\alpha_i})^{4J}
 =O(1)\exp\big((d_{i+1}-4c\alpha_i+o(1))L\big).
$$
There are finitely many strict margins. For this fixed $c$ the total adverse contribution is therefore smaller than $e^{-L/\log L}$ for all sufficiently large $L$. By min–max the index below that threshold is at most $(c+o(1))L/\log L$. Letting $c$ decrease to $15/416$ proves (1). Larger parity spaces contain the legal seed space with codimension at most four, so the same count changes by at most four. The price $o(L/\log L)$ uses constraints depending on unknown off-line sites. One remaining negative direction could still disprove the sought whole-matrix bound.

## 8. Arithmetic checks

Run `python3 -IB check_index.py` for the rational estimates. The logarithm checks use $\log x=2\operatorname{atanh}((x-1)/(x+1))$ for $x\ge1$ with a geometric tail after 160 terms. The check of $2\operatorname{arcosh}(9/5)$ uses a lower rational bound for the square root.

For an additional finite check run `python3 -IB check_index.py --repo /path/to/Riemann-Encabulator-2` at revision `e4eb516643ceeae2cd2cce9cced053bfd22baafe`. The program checks all 17 coordinate basis elements at $L=48$, $K=12$. In frequency units with poles at integers, the even basis on $|j|\le r$ is $(-1)^j\binom{2r}{r+j}$ for $4\le r\le12$. The odd basis multiplies it by $j$ for $5\le r\le12$. The supports prove independence. Common denominators and the vanishing moments give the rational transforms
$$
 \frac{(-1)^r (2r)! z^{\nu-1}}{\prod_{j=1}^r(z^2-j^2)},
 \qquad \nu=0\text{ for even},\quad \nu=1\text{ for odd}.
$$
The script checks them at 26 rational points per vector along with the physical multiplier identity. It replays every basis vector through the unmodified Encabulator directional checker with synthetic zero channels and shift $-1$, so the returned interval must equal the physical squared norm. These checks cover coefficient conventions and arithmetic. They give no numerical evidence about prime or Archimedean signs at 48. The asymptotic statements are paper proofs.
