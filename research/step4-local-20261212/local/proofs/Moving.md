# One growing scale and one fixed offset

The scale can grow with the displacement. For the actual pair in [Scale §§1–2](Scale.md), the result below removes the nested choice of arbitrarily large **fixed** widths for a new test. It also permits supports whose radii tend to zero. This is a detection theorem. The needed upper estimate in the growing range remains open.

## 1. Statement

Write $w=\rho-1/2=\delta+i\gamma$ for a distinct centered nontrivial zeta zero, $m_w$ for its multiplicity and $\Delta=\sup_w\delta$. Use $n\ge20000$ integer, $p=n+\lfloor\sqrt n\rfloor$ and the **exact** center frequencies $a,b$ of Scale. Define
$$
 \mathcal Q_n=[n,n\lceil\log_2 n\rceil]\cap\mathbb Z,\qquad
 r_n=\exp(-(\log n)^2),\qquad t_n(\theta)=n+\theta r_n,\quad 0\le\theta\le1 .
$$
Here and below $\log$ without a subscript is natural. Let $\nu_h$ be uniform probability on $[-h,h]$ and set
$$
 f=\nu_{1/q}^{*p}*\mathop{*}_{l\ge1}\nu_{2^{-l}/q},\quad
 g_c=(\partial_u^2-1/4)(e^{icu}f),\quad K=g_a*g_b .
$$
With $W$ the physical Hermitian Weil form linear in the first entry, let $A_{q,n}(t)$ be the Gram matrix of $\tau_{-t}g_a,g_b$ with $\tau_v g(u)=g(u-v)$. Its mixed entry is $Z_{q,n}(t)$. Write $D_{q,n}(t)=\det A_{q,n}(t)$. Then outside **one** subset of $[0,1]$ of Hausdorff dimension zero, simultaneously and uniformly for $q\in\mathcal Q_n$,
$$
 \boxed{
 \frac{\log(1+|Z_{q,n}(t_n(\theta))|)}{n}\longrightarrow\Delta,\qquad
 \frac{\log(1+[-D_{q,n}(t_n(\theta))]_+)}{2n}\longrightarrow\Delta.} \tag{1}
$$
This is an ordinary limit. There is also a prescribed computable offset $\theta_0$ with both properties, given in §4. The construction is expensive. No assertion about $\theta=0$ follows from the dimension statement.

In particular RH is equivalent to the following single sequence condition, with $q=n$ if desired,
$$
 \forall N\ \exists n\ge N\quad D_{n,n}(t_n(\theta_0))\ge-1. \tag{2}
$$
Alternatively take the median of $D_{q,n}(t_n(j/n))$ over $0\le j\le n$ using ordinary order. For this median the second limit holds without $\theta_0$, uniformly in $q$ (either central order statistic works). If RH fails, the fraction of grid points with exponentially negative determinants tends to one uniformly in $q$. The good indices may vary with $q$. The median condition with allowance $-1$ on any unbounded subsequence is also equivalent to RH.

## 2. Truncation on the actual compact pair

Use the bilateral transform $\widehat K(w)=\int e^{-wu}K(u)\,du$. With the notation $T_c$ of Scale,
$$
 Z_{q,n}(t)=\sum_w m_w (w^2-1/4)^2 T_a(w)T_b(w)e^{wt},\qquad
 \widehat K(w)=(w^2-1/4)^2 T_a(w)T_b(w).
$$
Indeed $T_c$ is the product over all uniform radii $h$ in $f$ of $\sinh(h(w-ic))/(h(w-ic))$, with the removable values filled. Conjugation at $-\bar w$ gives back the same factor. For the two diagonal entries replace $T_aT_b$ by $T_c^2$ and set $t=0$.

For $H=4q$ and $|\gamma|>H$, each main factor is bounded by $1.1q/|\gamma|$ by its exponential formula. The dyadic products are bounded by $e^{1/(2q)}$. The two-sided count $O(H\log H)$ from Riemann–von Mangoldt, summed in dyadic bands as in [Shell §3](Shell.md), gives tail
$$
 \ll e^{(n+1)/2}q^5\log q\,(1.1/4)^{2p}=O(e^{-n})
$$
uniformly on the indicated interval. Below $H$ the sum of absolute coefficients before translation is $O(q^5\log q)$ by the uniform probability bound $e^{(p+1)/q}$ for the two transforms together. Thus the diagonals are polynomially bounded and the mixed upper rate is at most $\Delta$. At each fixed site $\widehat K(w)\to(w^2-1/4)^2\ne0$ uniformly by the power series and $(p+1)/q^2\to0$.

Suppose $\Delta>0$ and choose $0<\sigma<\beta<\delta_*=\Re w_*$ for a fixed site $w_*$. Keep only sites with $\delta>\sigma$ and $|\gamma|\le H$. Their number $d$ counts **distinct** sites and includes $w_*$ for all large $n$. The classical [Ingham estimate, stated here on page 1](https://arxiv.org/pdf/2507.15184#page=1) gives
$$
 d\ll_{\sigma} H^{3(1/2-\sigma)/(3/2-\sigma)}\log^5 H=O_{\sigma}(n^{1-\eta})
$$
for some $\eta>0$. In particular $d\log^2 n=o(n)$ uniformly. The discarded terms cost $e^{\sigma n+o(n)}$. The retained expression as a function of $\theta$ is
$$
 P(\theta)=\sum_{i=1}^d C_i e^{z_i\theta},\qquad
 z_i=r_n w_i,\qquad C_i=m_{w_i}\widehat K(w_i)e^{n w_i}.
$$
The target has modulus $|C_*|=\exp(\delta_* n+O_*(1))$. Nothing requires $\Delta$ to be attained.

## 3. Cancellation at many nearby points is impossible

Here is the determinant estimate used for the short interval. Put $V(x)=\prod_{i<j}(x_j-x_i)$. For distinct nodes $x_j$ in $[0,1]$ and distinct complex $z_i$ of modulus at most $Y$, let $B_{ji}=e^{x_j z_i}$. For $8d^2Y<1$,
$$
 \left|\frac{\det B\prod_{k=0}^{d-1} k!}{V(x)V(z)}-1\right|
 \le\frac{8d^2Y}{1-8d^2Y}. \tag{3}
$$
To prove it, truncate the exponential series, apply Cauchy–Binet and pass to the limit. The terms are products of two alternants with increasing powers $k_0<\cdots<k_{d-1}$, divided by $\prod k_i!$. The leading powers are $k_i=i$. For a general alternant on nodes bounded by $X$, divide by its Vandermonde by replacing successive node columns by divided differences on the initial segments of nodes. Entry $(i,j)$, starting at zero, becomes the complete homogeneous polynomial of degree $k_i-j$ on the first $j+1$ nodes, or zero for negative degree. This identity follows by taking divided differences of $(1-xt)^{-1}$ and comparing powers of $t$. An entry of degree $m$ is bounded by $(dX)^m$, since its monomials can be indexed by nondecreasing words of length $m$.

Write $\ell=\sum_i(k_i-i)$. Every surviving permutation has degree $\ell$. Assigning rows in order gives at most $\prod_i(1+k_i-i)\le2^\ell$ permutations, since all earlier assigned columns are at most $k_i$. The normalized alternant is bounded by $(2dX)^\ell$. The nondecreasing sequence $k_i-i$ is a partition after reversal and removal of zeros, so there are at most $2^\ell$ choices. The relative factorial factor is at most one. The two alternants with $X=1,Y$ give the geometric series in (3). The proof also applies to every minor.

Take $Y=(4q+1)r_n$. The right side in (3) tends to zero uniformly. If $d$ points are separated by at least $s$ in the $\theta$ variable, Cramer's rule with the target column omitted in the cofactors gives
$$
 |C_*|\le
 2d(d-1)!\,(s r_n \kappa_*)^{-(d-1)}
 \max_j |P(x_j)|,\qquad
 \kappa_*=\min(1,\inf_{w\ne w_*}|w-w_*|)>0.
$$
Only separation from the one fixed target was used. This includes $d=1$ by the empty product. Set $\nu=(\delta_*-\beta)/3$ and $s=e^{-\nu n/d}$. If all these points satisfy $|Z|\le e^{\beta n}$ then the last display gives $|C_*|\le e^{(\beta+\nu)n+o(n)}$, a contradiction. Indeed the factorial, $r_n$ and fixed gap cost $O_*(d\log^2 n)=o(n)$ in the logarithm.

Thus the bad set for one $(n,q)$ lies in at most $d-1$ intervals of length $2s$, by taking a maximal separated subset. For every $v>0$ the sum over $n$ and $q\in\mathcal Q_n$ of their $v$-powers of length converges, since the counts are polynomial and $s\le e^{-C n^\eta}$. Taking tails proves zero Hausdorff dimension for the limsup. Take a countable union over positive rational $\beta<\Delta$, choosing one target and $\sigma$ for each. This proves the first limit in (1). For every fixed $\beta$ as above the mesh $1/n$ exceeds $2s$ eventually, so at most $d-1=o(n)$ grid values are bad for each $q$. The diagonal product is polynomially bounded. Since $D=Q(g_a)Q(g_b)-|Z|^2$, this proves the second limit and the median assertion when $\Delta>0$. When $\Delta=0$, symmetry puts all sites on the line. The mixed upper is polynomial and the actual matrices are positive semidefinite. This proves (2) once the offset is constructed.

## 4. A single computable offset with no unknown threshold

The following algorithm needs no right site, density constants or decision about an exact equality. Its use of the observable itself makes it an existence algorithm, with no speed claim.

At each $n$ put $k_n=6\lceil\log_2 n\rceil$. For every $q\in\mathcal Q_n$ and each closed binary cell of length $2^{-k_n}$ in $[0,1]$, compute a rational approximation within one to the minimum of $|Z_{q,n}(t_n(\theta))|$ on that cell. Use a fixed deterministic approximation procedure and ties in increasing cell order. Mark the $n$ cells with smallest approximations for each $q$, and forbid their **binary prefixes**. These choices do not use $\beta$. For any fixed $0<\beta<\beta'<\Delta$, at most $2(d-1)<n$ closed cells meet $\{|Z|\le e^{\beta'n}\}$ for all sufficiently large $n$, by §3 at $\beta'$ since $2s<2^{-k_n}$. Every cell meeting $\{|Z|\le e^{\beta n}\}$ must then be marked, since the two thresholds differ by more than two. This includes either representation of a binary endpoint.

There are at most $n^3$ marked prefixes counted with repetition at index $n$, with total binary probability at most $n^{-3}$. Construct an infinite binary word avoiding them all. For each prefix $v$ let $J(v)$ be the sum of conditional probabilities of the forbidden prefixes given $v$ in fair binary measure. Compute $J(v)$ to any tolerance by finite summation, since the remainder past $M$ is at most $2^{|v|}/(2M^2)$. At depth $j$ choose the child with smaller rational approximation to $J$ at absolute accuracy $2^{-j-6}$, resolving ties to the left. The two exact child values average to the parent. Since $J(\varnothing)<1/4$, every chosen prefix has $J<1/4+\sum_{j\ge0}2^{-j-5}<1$. No chosen prefix can include an already forbidden prefix. The corresponding real number $\theta_0$ has (1) by the marking argument for every pair of rational thresholds.

For precision about computability, the two exact centers can be isolated to arbitrary precision by counting zeros in their [certified brackets](Pair.md). Use the [verified height](https://arxiv.org/pdf/2004.09765#page=2) and rectangular contours with vertical sides $\Re w=\pm1$ and horizontal sides at the bracket endpoints. Subdivide at a rational height in the middle third certified free of zeros by searching in parallel. Keep the lowest nonempty part. The endpoint nonvanishing and local finiteness guarantee termination. Multiplicity needs no decision.

For the mixed sum the same contour at a sufficiently large height $T>4q$ integrates
$$
 (2\pi i)^{-1}\,(\Xi_0'/\Xi_0)(w)\widehat K(w)e^{wt},
 \qquad\Xi_0(w)=\xi(1/2+w).
$$
The integrals give the enclosed sum with multiplicities. Search for horizontal edges away from zeros. The functions are computable with uniform bounds on compact sets by [Theta §1](Theta.md), its double-exponential tail and the summable squared radii of the multiplier products. Interval subdivision on the compact contour verifies a positive minimum modulus for the denominator. The omitted tail is at most $100q^8 e^{(n+1)/2}/T^2$ by saving eight factors and using $\sum m_w/\gamma^2<0.11$ from [Sphere §2](Sphere.md). The bound follows since $2(1.1)^8 e^{1/q}|\gamma|^{-4}\le 100|\gamma|^{-2}$ for these sites, before summing against $m_w$. This gives an effective uniform approximation on the cell. A finite mesh with an explicit derivative bound for the contour integral then suffices for its minimum, with the tail charged separately. Thus all the prefix decisions can be implemented with finite rational interval operations. The choice of integration routine can change $\theta_0$ without changing the theorem.

## 5. What the upper would have to control

For $t=t_n(\theta)$ the local formula from [Shell §2](Shell.md) gives
$$
 Z_{q,n}(t)=
 -\sum_{|\log m-t|\le 2(p+1)/q}\frac{\Lambda(m)}{\sqrt m}K(t-\log m)
 -\sum_{l\ge1}\int K(u)e^{-(2l+1/2)(t-u)}du .
$$
The pole term vanishes exactly. The second term is $O(e^{-2n})$ in this range by the support and polynomial derivative norms. At $q=n\lceil\log_2 n\rceil$ the log support radius tends to zero. No initial segment of the prime sum is needed. A subexponential upper for the absolute value of this one signed prime sum at the constructed offset on an unbounded subsequence implies RH. Under RH it is polynomially bounded.

The proof of (1) supplies the detection half. It supplies **no** such upper. [The large-width estimate](LargeWidth.md) proves positivity when the multiplier scale grows much faster. [A comparison construction](Insufficiency.md) explains why positive theta data and a weakened Euler condition leave room for exponential growth.

### Local implementation of the marking rule

After fixing the centers one can use only prime data for the marking. For example, sum over all $2\le m\le3^{n+4}$, evaluating the compact kernel throughout and avoiding decisions at its support endpoints. Truncate the dyadic convolution at $l=J$. For each of the full density and the resulting rational-knot spline, the first three derivatives satisfy $\|f^{(j)}\|_1\le q^j$ and $\|f^{(j)}\|_\infty\le q^{j+1}/2$ for $0\le j\le3$. Assign derivatives to different uniforms and leave one for the sup bound. The omitted random shift has magnitude at most $2^{-J}/q$. Apply the shift bound to the density and its derivatives before multiplication by the fixed modulation. This yields
$$
 \|g_c-g_{c,J}\|_\infty\le q^3 2^{-J},\qquad
 \|K-K_J\|_\infty\le4 q^5 2^{-J},\qquad
 \|K_J'\|_\infty\le 4q^6
$$
by $|c|\le22$, $q\ge20000$ and the product rule. The crude weight sum is at most $2(n+4)3^{n+4}$. It gives a finite choice of $J$ and mesh size with errors below $1/8$ each. Integrals of modulated splines are computable to absolute error below $1/8$ for the whole sum. Finally the trivial term is at most $8q^4 e^{-5(n-3)/2}<1/8$. Thus rational approximations within one are available without computing any high zeta zeros.
