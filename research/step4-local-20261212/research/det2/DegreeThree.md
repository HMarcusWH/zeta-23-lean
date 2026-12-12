# A signed determinant from a single degree-three vector

**Paper result.** This uses one real, even, pole-neutral trigonometric vector and three real averages over the same bounded interval of apertures. For each fixed integer $j\ge10$ the determinant eventually has a strict sign. That sign decides whether any centered zeta zero is in the closed disk of center and radius $j$. The interval moves out to infinity as the moment order grows. A bound for arbitrarily large fixed disks remains open.

The source is the [two-vector note](../../sources/spectral/Determinant.tex), especially its transform (2), and the [physical Weil identity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/CanonicalPhysicalTrialRealization.lean#L350-L417). This argument uses the basic pole-neutral space. It does not impose the extra strict-slice moments.

## 1. The observation and its sign

With $D=d/dt$, take the actual unnormalized physical vector
$$
 g_L(t)=(D^2-1/4)\sin^6(\pi t/L),\qquad 0\le t\le L.
$$
It is even about the midpoint and has degree three. Its endpoint vanishing order is four. The two pole conditions follow by integration by parts. Let $Q_L$ be the canonical physical quadratic form and set
$$
 H(L)=\frac{L^{12}Q_L(g_L)}{2(720\pi^6)^2}.
$$
For each positive integer $n$ put $s=j+n^{-1/2}$ and, for $\ell=0,1,2$, define
$$
 J_\ell=\frac{s^{n+1}}{n!}\int_{n/(2s)}^{2n/s}
       L^n e^{-sL}(sL/n)^\ell H(L)\,dL,\qquad
 \mathcal D_j(n)=J_0J_2-J_1^2. \tag{1}
$$
In particular the cutoff of the physical vector stays fixed. All three weights are nonnegative, but $H$ can have either sign.

Write $w=\rho-1/2$ for the distinct centered nontrivial zeros with multiplicity $m_w$. Define $d_j=\min_w|j-w|$ and $\Theta=\sup_w|\Re w|$. Local finiteness ensures the minimum exists. Then for each fixed $j\ge10$,
$$
 \begin{array}{ll}
 d_j>j &\Longrightarrow\ \mathcal D_j(n)>0\quad\text{eventually},\\
 d_j\le j &\Longrightarrow\ \mathcal D_j(n)\longrightarrow-\infty.
 \end{array} \tag{2}
$$
Moreover,
$$
 \lim_{n\to\infty}\frac{\log(1+[-\mathcal D_j(n)]_+)}{2n}
       =[\log(j/d_j)]_+,\qquad
 \lim_{j\to\infty} j[\log(j/d_j)]_+=\Theta . \tag{3}
$$
At a tangency the first limit is zero despite eventual strict negativity. RH is equivalent to having unbounded integers $j$, each fixed before requiring arbitrarily large $n$ with $\mathcal D_j(n)\ge-1$. Indeed the imaginary axis misses every such closed disk, and a single right-half site lies in every disk with $j\ge |w|^2/(2\Re w)$. Equivalently one can use the threshold zero.

## 2. A nonzero background

For later estimates we record $|\Im w|>4$ without a zero table. The usual logarithmic derivative of the genus-one product and reflection give
$$
 \sum_\rho\frac{m_\rho(1-\Re\rho)}{|1-\rho|^2}
 =\frac{\xi'(1)}{\xi(1)}=1+\gamma_{\mathrm{E}}/2-\tfrac12\log(4\pi)<1/20 .
$$
Here $\gamma_{\mathrm{E}}\le\sum_{k\le30}1/k-\log30<0.6$ and $\log(4\pi)>2.5$. There is no real nontrivial zero by the alternating eta series. A symmetry orbit at height $t$ contributes at least $1/(1+t^2)$ including multiplicity, so $t^2>19$.

The transform identity of the two-vector note at $k=3$ gives, for $L\ge B=16$,
$$
 H(L)=\sum_w c_w R(wL)(\cosh(wL)-1)
     =\sum_w c_w R(wL)(e^{wL}-1),
$$
$$
 c_w=m_w\frac{(w^2-1/4)^2}{w^{14}},\qquad
 R(z)=\prod_{\ell=1}^3(1+(2\pi\ell/z)^2)^{-2}. \tag{4}
$$
The second equality uses $w\mapsto-w$. The coefficients are absolutely summable by inverse-square summability. The argument of $c_w=m_w w^{-10}(1-1/(4w^2))^2$ is within $10/8+2/63$ of $\pi$ modulo $2\pi$. Thus $-\Re c_w\ge|c_w|/6$, by $\cos x\ge1-x^2/2$. Consequently
$$
 C=-\sum_w c_w>0,\qquad \sum_w|c_w|\le6C.
$$

## 3. Rotation and a uniform remainder

Set $N=n+1+\ell$, $q_\ell=(n+\ell)!/(n!\,n^\ell)$ and $z_w=s/(s-w)$. For $n\ge128j$ we prove
$$
 J_\ell/q_\ell=C+\sum_w c_w z_w^N+E_\ell ,
$$
$$
 |E_\ell|\le \sum_w |c_w|\left[
 \frac{10^4(1+s/4)^2}{n^2}(1+|z_w|^N)+40e^{-0.15n}\right]. \tag{5}
$$
The normalization after division by $q_\ell$ is $s^N/(N-1)!$ on $L^{N-1}$. On $|L|\ge B$ all poles are inside the disk of radius $B/2$. Indeed $6\pi/|w|<5$. For $|z|\ge64$,
$$
 |R(z)|<2,\qquad |R(z)-1|\le 5000/|z|^2 .
$$
The power series in the three inverse squares is bounded absolutely by $(1-x)^{-6}$ with $x=(6\pi/|z|)^2<0.1$, and $(1-x)^{-6}-1\le 13x$.

For the contribution of either $\alpha=s-w$ or $\alpha=s$, first extend the window to $[B,\infty)$. In the variable $x=sL$ the absolute integrand is bounded by the shape-$N$, rate-one gamma density times $2e^{x/(2s)}$. On $x\le n/2$ insert the majorant $e^{n/2-x}$ for the indicator and use $e^{x/(2s)}\le e^{n/40}$. On $x\ge2n$ use $e^{0.45(x-2n)}$ and $e^{x/(2s)}\le e^{0.05x}$. The resulting bounds are $2e^{0.525n}2^{-N}$ and $2e^{-0.9n}2^N$.

Rotate the extended integral to $L=r e^{-i\arg\alpha}$ for $r\ge B$. The sector avoids all poles, and $\Re(\alpha L)\ge r\Re\alpha>0$ throughout it. The outer arc tends to zero for each fixed $w$. The inner arc costs at most $\pi(sB)^N/(N-1)!$. On the ray replace $R$ by 1. Completing the resulting elementary gamma integral down to 0 costs at most $(sB)^N/N!$. Since $sB\le n/6$ and $e/6<1/2$, the two arc and completion bounds plus the two window tails cost less than $20e^{-0.15n}$ in total. The completed integral is $(s/\alpha)^N$.

For the replacement error, the rotated absolute integral is bounded by
$$
 \frac{5000}{(N-1)(N-2)}\frac{|\alpha|^2}{|w|^2}
                  \left(\frac{s}{|\alpha|}\right)^N.
$$
The factor $|w|^{-2}$ is essential for uniformity. Since $|\alpha|/|w|\le 1+s/4$, this proves (5) after taking the difference of the two contributions. Interchange on the original finite window is justified by absolute summability and bounded $R$. The rotated estimates are summable for each fixed $j,n$.

## 4. A single winning conjugate pair

If $d_j>j$, then $\sup_w |z_w|\le r_j<1$ for large $n$. Indeed the distance to the discrete set is Lipschitz in $s$. Formula (5) gives $J_\ell=q_\ell(C+O_j(n^{-2}))$. Since $q_2-q_1^2=(n+1)/n^2$,
$$
 \mathcal D_j(n)=C^2(n+1)/n^2+O_j(n^{-2}).
$$

If $d_j\le j$, choose a nearest site $p$ in the upper half-plane with largest real part among those tied. Equal real parts and equal distances would give the same ordinate. Its displacement $\delta=\Re p$ is positive. For any tied site $w$ other than $p,\bar p$,
$$
 |s-w|^2-|s-p|^2=2(\delta-\Re w)n^{-1/2}>0 .
$$
Local finiteness supplies a fixed gap for all other distances at $j$. Thus all other amplitudes in (5) are smaller by at least a factor $e^{-b_j\sqrt n}$ for some $b_j>0$. Also $|z_p|^n$ grows exponentially when $d_j<j$. At $d_j=j$ one has $\log|z_p|=\delta/(j^2\sqrt n)+O_j(1/n)$, which still forces growth faster than any power.

Write $U=c_p z_p^{n+1}$. Formula (5) gives $J_\ell=2\Re(U z_p^\ell)+O_j(|U|/n)$. The exact identity
$$
 \Re U\,\Re(U z_p^2)-(\Re(U z_p))^2=-|U|^2(\Im z_p)^2
$$
yields
$$
 \mathcal D_j(n)=-4|c_p|^2 |z_p|^{2n+2}(\Im z_p)^2(1+O_j(1/n)).
$$
The limiting imaginary part is nonzero. This proves (2) and the first assertion of (3). For the second use $d_j\ge j-\Theta$ for an upper bound and $d_j\le|j-w|$ for each fixed right-half site for a lower bound. Then $j\log(j/|j-w|)\to\Re w$. Taking a supremum requires no rightmost zero.

## 5. An explicit range of positive determinants

Use the full verified height $H_*=3\,000\,175\,332\,800$ of [Platt–Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) and the local estimate (2) of [Edge272](Edge272.md) with $H=3\cdot10^{12}$. Then
$$
 10\le j\le J_*=\lfloor H_*^2/0.9851\rfloor
       =9\,137\,196\,251\,691\,798\,554\,299\,055
 \quad\Longrightarrow\quad d_j>j.
$$
Indeed $|j-w|^2-j^2=t^2+\delta^2-2j\delta$ with $t=|\Im w|$, $\delta=\Re w$. Through $H_*$ the displacement is zero. Above $H_*$ and through $1.1H$, one has $\delta<0.49255$. Beyond $1.1H$ the bound $\delta<1/2$ suffices. This proves eventual strict positivity for every fixed index in the displayed range.

Here is a deliberately conservative effective version. Take $n\ge10^{106}$. For $t>H_*$ the height $H_*+1$ could be too large to use in place of $H_*$. Instead keep $\delta^2$ in the gap. If $0.4\le\delta<0.49255$ then $\delta^2\ge0.16$, whereas for $\delta<0.4$ the crude estimate $H_*^2-0.8(J_*+1)>1$ suffices. Together with the line and high cases this gives $|s-w|^2-s^2\ge 0.1$ for the whole range. Hence $s\le10^{25}$ implies
$$
 |z_w|^N\le (1+10^{-51})^{-N/2}
 \le e^{-n/(4\cdot10^{51})}\le 32\cdot10^{102}/n^2 .
$$
Using (5) and $\sum|c_w|\le6C$ gives $|J_\ell/(q_\ell C)-1|\le10^{105}/n^2$. Expanding both products with $q_2,q_1^2\le2$ bounds the error in $\mathcal D_j(n)/C^2$ by $12\cdot10^{105}/n^2$. Thus **$n\ge10^{107}$** suffices for positivity uniformly over this whole finite set of $j$. This threshold estimates the onset of the sign and is not a proposed computation. The required unbounded set of indices remains open.
