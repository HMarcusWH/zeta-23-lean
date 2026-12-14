# The boundary residual and what a scalar recurrence must resolve

**Result for the independent spectral path.** A dual of polynomial norm has an explicit spectral remainder localized at the far endpoint. Its residual norm is at most $\exp(-2K\log\log L+O(K))$. If a zero lies to the right of the line, its signed pairing with the actual solution takes both signs at exponential scale. Theorem 2 gives the resulting constraint on any constant-coefficient recurrence in derivative order, even after discarding $\lfloor L^{1/4}\rfloor$ indices. A low-order recurrence with unrestricted roots always exists, regardless of RH. Roots confined to the closed unit disk or the real axis cannot achieve the same upper unless RH holds.

These are paper deductions. They do not prove the required independent upper or supply the off-axis sites to a numerical solver.

## 1. The endpoint state

Use $L\to\infty$, $K=\lfloor L/\log L\rfloor$, $J=\lceil\sqrt L\rceil$, and the real zero-extended probes
$$
 f_j=D^j(D^2-1/4)\sin^{2K}(\pi t/L)\quad(0\le t\le L,\ 0\le j\le K).
$$
Use the Laplace transform $\widehat f(w)=\int e^{-wt}f(t)\,dt$. Let $U$ on $[0,L]$ be causal convolution with transfer
$$
 F(w)=\frac{w-1/2}{w+1/2}\zeta(1/2+w),\qquad B=[X,U],\quad Xf(t)=tf(t).
$$
Write $h_j=U^{-1}f_j$, $C=BU^{-1}$ and $a_j=\langle f_j,Bh_j\rangle$. These operators are well defined on every finite interval by causal convolution, initially using a Laplace line to the right of $1/2$. For example there $U$ factors as convolution by $\delta_0-e^{-t/2}\mathbf1_{t\ge0}$ followed by the absolutely Laplace-summable shifts with weights $m^{-1/2}$ at $\log m$. The first factor has inverse $\delta_0+e^{t/2}\mathbf1_{t\ge0}$ and the second has the Möbius inverse. No estimate on this inverse is used below. The commutator multiplies its input kernel by $t$, so $C$ has transfer $-F'/F$.

Let $p$ run over distinct centered nontrivial zeta zeros with multiplicity $m_p$, put $\Delta=\sup\Re p$ and write $\mathcal R=\{p:\Re p>0\}$. Conjugate pairs are included in $\mathcal R$. Use the facts $|\Im p|>4$, the zero count $O(Y\log(2Y))$ through height $Y$, and the transform from [Orders §2](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/jet/Orders.md)
$$
 \widehat f_j(p)=p^j(1-e^{-pL})A(p),\qquad
 A(p)=\frac{(p^2-1/4)(2K)!(\pi/L)^{2K}}
 {p\prod_{\ell=1}^K(p^2+(2\pi\ell/L)^2)} .                    \tag{1}
$$
In particular for all large $L$,
$$
 |A(p)|\le 2|p|^{1-2K}(8\pi^2 K^2/L^2)^K,
 \qquad \log|A(p)|=o(L)\quad\text{for each fixed }p .
$$
The first follows by bounding the denominator factors below by $|p|^2/2$, the second by Stirling's formula. All endpoint derivatives needed below vanish, since $f_0$ vanishes to order $2K-2$.

**Theorem 1.** There is an explicit real dual $y_j$ with $\|y_j\|_2=O(L^{3/2})$, uniform through $j=K$. Define
$$
 H(a)=e^{-a/2}\{e^a\}\quad(a\ge0),\qquad
 R_p(a)=-H(a)+(p-1/2)\int_0^\infty e^{-p v}H(a+v)\,dv .
$$
For $r_j=B^*f_j-U^*y_j$ one has almost everywhere
$$
 \begin{split}
 r_j(L-a)&=(-1)^{j+1}\sum_{p\in\mathcal R}m_p\widehat f_j(p) R_p(a),\\
 |r_j(L-a)|&\le e^{-a/2}\exp(-2K\log\log L+O(K)),\\
 \int_0^L R_p(L-x)h_j(x)\,dx&=e^{pL}\widehat f_j(p).
 \end{split}                                                     \tag{2}
$$
The signed scalar left over after this polynomial dual is therefore
$$
 b_j=\langle r_j,h_j\rangle
  =-\sum_{p\in\mathcal R}m_p e^{pL}\widehat f_0(p)^2 z_p^j,\qquad
 z_p=-p^2,\qquad a_j=b_j+O(L^2).                                  \tag{3}
$$
The square has no complex conjugation. This distinction controls both the sign and the recurrence roots.

### A stable replacement on the Laplace boundary

Put $s=1/2+w$. The logarithmic derivative of the completed xi function gives
$$
 -F'/F(w)=A_0(w)-\sum_p^{\pm}\frac{m_p}{w-p},\qquad
 A_0(w)=2/s-\tfrac12\log\pi+\tfrac12\psi(s/2),
$$
where $\psi$ is the digamma function and the sum pairs $p,-p$. The constant in the centered logarithmic derivative vanishes by evenness. The multiplier $A_0(i\tau)$ is $O(\log(2+|\tau|))$ and acts causally. Indeed the digamma expansion
$\psi(u)=-\gamma_E+\sum_{k\ge0}((k+1)^{-1}-(k+u)^{-1})$
has the same bound on its partial sums for $\Re u\ge1/4$, by splitting at $2|u|+2$ and using $O((1+|u|)/k^2)$ above the split. Every partial sum is a constant plus causal exponentials. Plancherel and dominated convergence on zero-extended $H^1$ inputs give the assertion, including the $O(\|f\|_{H^1})$ bound for this multiplier and for its adjoint.

The inverse of $(w-p)^{-1}$ on the original right Laplace line acts by $T_p f(t)=\int_0^t e^{p(t-u)}f(u)\,du$. Replace it by $T_p^0=T_p$ for $\Re p\le0$, and for $\Re p>0$ by
$$
 T_p^0 f(t)=-\int_t^L e^{p(t-u)}f(u)\,du=T_p f(t)-e^{pt}\widehat f(p).
$$
Every replacement has operator norm at most $L$ on the finite interval. Two integrations by parts give
$$
 T_p^0 f=-f/p-f'/p^2+T_p^0 f''/p^2
$$
when $f,f'$ vanish at both ends. Pairing $p$ with $-p$ cancels the first term. The same norm bounds apply to the paired adjoints by reflection and conjugation. Since $\sum m_p/|p|^2<\infty$, the operator $C_0$ obtained by using these replacements in the preceding formula and its adjoint satisfy
$$
 \|C_0 f\|_2+\|C_0^*f\|_2\ll \|f\|_{H^1}+L\|f''\|_2.
$$
Here the adjoint expression can equivalently be defined termwise against smooth inputs. The original causal partial sums converge on such inputs by the same integration by parts with $L e^{L/2}$ in place of $L$. On the half-line, exponential weighting by $e^{-\sigma t}$ for fixed $\sigma>1/2$ bounds each original resolvent by $1/(\sigma-1/2)$ and justifies identification by Laplace transform. Restriction then gives the finite-interval identity.

Take $y_j=C_0^*f_j$. The absolute Fourier coefficient sum of $\sin^{2K}(\pi t/L)$ is one and its frequencies have modulus at most $2\pi K/L\le1$ eventually. Thus $\|D^l f_j\|_2\ll\sqrt L$ for $l=0,1,2$ and the claimed polynomial bounds follow. The exact difference is
$$
 (C-C_0)f(t)=-\sum_{p\in\mathcal R}m_p e^{pt}\widehat f(p).
$$
On taking the adjoint against $f_j$ and summing conjugates, this becomes $-\sum m_p e^{-px}\widehat f_j(-p)$. Midpoint symmetry gives $\widehat f_j(-p)=(-1)^j e^{pL}\widehat f_j(p)$. All these series converge in the norms used here by (1).

### The boundary identity and a recurrence

Extend $H$ to be zero for negative arguments. The fractional-part integral for zeta gives $F(w)=1-(w-1/2)\widehat H(w)$, so the kernel of $U$ is $\delta_0-(D-1/2)H$. At each $p\in\mathcal R$ the equation $F(p)=0$ yields, for $a>0$ away from jumps,
$$
 e^{pa}\int_{[0,a]}e^{-pu}U(du)=R_p(a).
$$
Indeed integration by parts gives $1-e^{-pa}H(a)-(p-1/2)\int_0^a e^{-pu}H(u)\,du$ before multiplication by $e^{pa}$. Consequently $U^*(e^{-p\cdot})(x)=e^{-pL}R_p(L-x)$, using the real kernel and complex linear extension. Pairing without conjugation against $h_j$ proves the third identity of (2). The first follows by applying $U^*$ to the preceding adjoint difference. The bound $|R_p(a)|\le (1+2|p-1/2|)e^{-a/2}$, (1) and $\sum m_p/|p|^2<\infty$ give the second. This proves (2) and (3).

There is an exact recurrence entirely at this boundary. Extend $R_p$ by zero to the left. With $U$ now denoting its causal kernel, set
$$
 S_j=\sum_{p\in\mathcal R}m_p\widehat f_j(p)R_p,\qquad
 q_j=\sum_{p\in\mathcal R}m_p\widehat f_j(p).
$$
Since $(D-p)R_p=U$ distributionally, including the initial atom,
$$
 S_{j+1}=D S_j-q_j U,\qquad
 b_j=(-1)^{j+1}(S_0*h_0)^{(2j)}(L).                              \tag{4}
$$
For the last identity use $h_j=D^j h_0$ on the causal half-line, defining $h_0$ there by convolution with the zero-extended probe. In expanding $S_j*h_j$, all correction terms have the form $q_l D^{2j-1-l}f_0(L)$ with $0\le l<j$. They vanish for $2j-1<2K-2$, in particular throughout $j<J$. The derivative identity in (4) is asserted in this range. The causal solutions are locally convolutions of finite measures with smooth-enough probes, which also supplies the endpoint values. The recurrence for $S_j$ holds for $j<K$.

## 2. A necessary accuracy at every right zero

Use the forward shift $E$ in derivative order. Let $v_j$ be either $a_j$ or $b_j$ in (3). For any real polynomial $P(Z)=\sum_{\ell=0}^d c_\ell Z^\ell$ of degree $d\le K-J$, normalize $\sum |c_\ell|=1$. Define
$$
 \kappa=\frac34(5/2-\sqrt6)=0.03788269\ldots .
$$
Both $P$ and an exceptional set $\mathcal E\subset\{0,\ldots,J-1\}$ may depend on $L$. Allow $|\mathcal E|\le L^\eta$ for any fixed $0\le\eta<1/2-2\kappa=0.4242346\ldots$. This includes the proposed $\lfloor L^{1/4}\rfloor$ exceptions. Put
$$
 M_L(P,\mathcal E)=\max_{0\le j<J,\ j\notin\mathcal E}
                [(P(E)v)_j]_+ .
$$

**Theorem 2.** For every fixed $p_*\in\mathcal R$, uniformly over these choices,
$$
 |P(z_{p_*})|\le \exp(-(\Re p_*)L+4K\log\log L+O_{p_*}(K))\,(1+M_L(P,\mathcal E)).      \tag{5}
$$
The same assertion holds with $-v$ in place of $v$. In particular a subexponential one-sided recurrence error forces a root within
$$
 C_{p_*}\exp\left(\frac{-(\Re p_*)L+o(L)}{d}\right)
$$
of each fixed $z_{p_*}$ for $d>0$. A constant polynomial cannot have that error if a right site exists.

Consider the family in which **every** root belongs to
$\mathbb R\cup\{z:\Re z\le1\}$. This includes real-rooted recurrences, and recurrences with poles of the forward evolution inside the closed unit disk. Even allowing optimization at every length,
$$
 \boxed{\quad \lim_{L\to\infty}\frac1L
 \log\left(1+\inf_{P,\mathcal E} M_L(P,\mathcal E)\right)=\Delta .\quad}        \tag{6}
$$
Formula (6) holds also for the negative part. These statements concern constant coefficients across a block. They impose no restriction on arbitrary index-dependent schemes.

### Proof of (5)

For $a=2,4$ retain right sites in the set
$$
 \mathcal D_a=\{p\in\mathcal R:|p|\le 2L^{(\Re p)/a}\}.
$$
Every fixed right site belongs to each set eventually. The [classical Ingham density bound, stated on page 1](https://arxiv.org/pdf/2507.15184#page=1) gives
$$
 \#\{p:\Re p\ge d_0,\ 0<\Im p\le Y\}
 \ll_{d_0}Y^{\alpha(d_0)}\log^5(2Y),\qquad
 \alpha(d_0)=3(1/2-d_0)/(3/2-d_0)
$$
for $0<d_0<1/2$. For $d_0=0$ use the ordinary count with $\alpha(0)=1$. On a fixed displacement bin $[d_0,d_1]$ use $Y=2L^{d_1/a}$. Taking first the upper limit of the logarithmic count exponent and then refining the fixed finite partition gives
$$
 |\mathcal D_a|\le L^{4\kappa/a+o(1)},\qquad
 \max_{0\le d_0\le1/2}d_0\alpha(d_0)=3(5/2-\sqrt6)=4\kappa.
$$
Indeed in $u=3/2-d_0$ the product is $3(5/2-u-3/(2u))$ with maximum at $u=\sqrt{3/2}$. No uniformity of the density constant in a moving bin is required.

Take $\mathcal D=\mathcal D_2$, $N=|\mathcal D|$, $Y=2L^{1/4}$. With $t_p=-m_p e^{pL}\widehat f_0(p)^2$, (1) and (3) give uniformly for $0\le j<J$
$$
 (P(E)v)_j=\sum_{p\in\mathcal D}t_p P(z_p)z_p^j+O(L^2).            \tag{7}
$$
In fact the omitted part of (3) through every order $j+\ell\le K$ is $O(e^{-cK})$ for some absolute $c>0$. Factor out the summable weights $m_p/|p|^2$. The remaining bound for each omitted site, writing $\delta=\Re p$, is a constant times
$$
 e^{\delta L}|p|^{4-2K}\le
 e^{\delta L}(2L^{\delta/2})^{4-2K}
 \le\exp(-2K\log2+O(\log L)).
$$
The normalized coefficient sum and polynomial difference between $a_j,b_j$ give (7). By Stirling's formula in (1), at the fixed target
$$
 \log|t_{p_*}|=(\Re p_*)L-4K\log\log L+O_{p_*}(K).
$$

**Positive interpolation.** For each conjugate pair $z,\bar z$ in the list write $z=R e^{i\theta}$ with $0<\theta<\pi/6$ after choosing the upper member. Then $R>1$ and $\theta\gg1/(Y\log L)$ since membership and $|p|>4$ imply $\Re p\ge 2\log 2/\log L$. Take integers $m,n$ nearest to $2\pi/(3\theta),4\pi/(3\theta)$ respectively. The corresponding unit powers have coordinates $(-a,b),(-c,-d_0)$ with $a,c\ge1/4$ and $b,d_0\ge1/2$ by the rounding error at most $\pi/12$. The polynomial
$$
 1+\frac{d_0}{(ad_0+bc)R^m}Z^m+\frac{b}{(ad_0+bc)R^n}Z^n
$$
vanishes on the pair, has nonnegative coefficients and coefficient sum at most five. Their product $Q$ satisfies $Q(0)=1$, $\deg Q=O(NY\log L)$, $\|Q\|_1\le5^N$, where the norm denotes the absolute coefficient sum.

Form the Lagrange polynomial
$$
 A_*(Z)=\prod_{p\in\mathcal D,\ p\ne p_*}
           \frac{Z-z_p}{z_{p_*}-z_p}.
$$
The nodes are distinct because all $p$ lie in the open right half-plane. The distances from the **fixed** target to other nodes are bounded below independently of $L$ by local finiteness. Thus $\log\|A_*\|_1\le O_*(N\log(2Y))$. For $\lambda=1,-1,i,-i$ form the real polynomial
$$
 B_\lambda=\lambda A_*+\bar\lambda\,\overline{A_*(\bar Z)}
              =\sum_l b_l Z^l,\qquad
 T_\lambda=B_\lambda+Q\sum_l |b_l| Z^l .
$$
Its coefficients are nonnegative, since $Q(0)=1$. On the nodes it has values $\lambda,\bar\lambda$ at the target and conjugate, zero elsewhere. Its coefficient sum is at most $\exp(O_*(N\log(2Y)))=e^{o(K)}$, and the degree is bounded by $D=O(NY\log L)=o(J)$ since $2\kappa+1/4<1/2$.

**Compression and omitted indices.** Each $T_\lambda$ can be replaced by a polynomial with the same values and coefficient sum, still nonnegative and of degree at most $D$, using at most $N+1$ nonzero coefficients. Divide by the sum and take the convex combination of the vectors of real and imaginary parts of $z_p^l$ at one member of each conjugate pair in $\mathbb R^N$. Any more than $N+1$ vectors are affinely dependent, so a change of weights keeping their sum and barycenter fixed can remove one vector while retaining nonnegativity. Iterate. The union of the four new supports has size at most $4(N+1)$. Some common integer translate $0\le j<J-D$ avoids every exceptional index on this union, since at most
$$
 4(N+1)|\mathcal E|\le L^{2\kappa+\eta+o(1)}=o(J)
$$
translates are forbidden.

Apply each compressed polynomial to the values in (7) at that translate. Positivity bounds the sum from above by the coefficient sum times $M_L$. On the spectral side it is
$$
 2\Re(\lambda t_{p_*}P(z_{p_*})z_{p_*}^j)+O(e^{o(K)}).
$$
The four choices control both signs of both components. Since $|z_{p_*}|>1$, division by the target amplitude gives (5).

### Consequences for roots

Factor $P=c_d\prod_l(Z-\alpha_l)$. The normalization gives $1\le|c_d|\prod_l(1+|\alpha_l|)$, so
$$
 |P(z_*)|\ge\prod_l\frac{|z_*-\alpha_l|}{1+|\alpha_l|}.
$$
If the left side is exponentially small, some factor is at most the $d$th root of that bound. Since $d=o(L)$ this tends to zero, forcing $|\alpha_l|\le 2|z_*|+1$ eventually and proving the distance assertion. For roots in the family of (6), each factor at a fixed target has a strictly positive uniform lower bound since $z_*$ is nonreal with real part greater than one. Thus $|P(z_*)|\ge e^{-o(L)}$. Formula (5), followed by the supremum over fixed right sites, proves the lower limit in (6). The upper follows directly from (1) and (3), including the case $\Delta=0$.

## 3. An unrestricted approximate recurrence can conceal every growing term

In contrast, there is always a real polynomial of degree at most $L^{\kappa+o(1)}$ with coefficient sum in absolute value one and constant term bounded below by a positive constant, such that
$$
 \max_{j<J}|(P(E)b)_j|\le e^{-cK},\qquad
 \max_{j<J}|(P(E)a)_j|=O(L^2)
$$
for some absolute $c>0$ and all sufficiently large $L$. Take the product
$$
 \prod_{p\in\mathcal D_4}(1+Z/p^2).
$$
It is real by conjugation and its absolute coefficient sum lies between one and $\exp(\sum m_p/|p|^2)$. Normalize by that sum. The degree bound follows from the count of $\mathcal D_4$. All included terms in (3) are annihilated. For the others factor out $m_p/|p|^2$ as before. The remaining factors are bounded up to a constant by
$$
 e^{\delta L}|p|^{4-4K+2(d+J)}
 \le e^{\delta L}(2L^{\delta/4})^{4-4K+2(d+J)}
 \le \exp(-4K\log2+o(K)),
$$
since $K\log L=L+O(\log L)$ and $(d+J)\log L=o(K)$. Normalization preserves the polynomial error from (3).

One can even allow rational coefficients for this existence result. Round each normalized coefficient to within $2^{-\lceil 2L\rceil}$ and normalize the absolute sum again. Formula (3) bounds every affected input by $O(e^{L/2}+L^2)$, so the change is exponentially small. This is an existence argument using the unknown spectral set. It gives no algorithm for supplying the roots without resolving the corresponding sites. A successful fit with large or nonreal characteristic roots therefore does not control the original signed scalar. The missing step remains a bound on that scalar, or on a recurrence in a class such as (6), along an unbounded sequence.
