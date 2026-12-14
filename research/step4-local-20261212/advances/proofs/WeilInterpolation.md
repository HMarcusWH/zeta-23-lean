# Exact finite interpolation with arbitrarily small leakage on the strict slices

The Step 4 continuation's Schur §2 uses a growing polynomial filter for spectral counts on the pole-neutral spaces. The gamma argument of *WeilIndex* §6 gives a different conclusion. It can prescribe **any** finite set of transform values, including those at critical-line sites, with vanishing physical norm and arbitrarily fast suppression of every other zero. The geometric support and the cutoff are the actual strict parity slices.

## 1. Statement

Use the notation of *WeilIndex*. Sites $w=\rho-1/2$ are distinct and have weights $m_w$. Choose one representative of each pair $\{w,-w\}$, using $\Re w>0$ whenever possible and otherwise $\Im w>0$. Fix any finite set $S$ of these representatives and either parity $p$. For all sufficiently large real $L$, there are centered trigonometric tests $f_{a,L}$ in the strict $p$ slice at cutoff $\lceil L^4\rceil$, one for each $a\in S$, with
$$
 A_{f_{a,L}}(b)=\mathbf1_{a=b}\quad(b\in S),\qquad
 A_{f_{a,L}}(-b)=p\,\mathbf1_{a=b}.
$$
The same choice of tests satisfies, for **every** fixed $B>0$,
$$
 \sum_{w\notin S\cup(-S)}m_w |A_{f_{a,L}}(w)|^2=O_B(e^{-BL}). \tag{1}
$$
In physical norm,
$$
 \begin{array}{ll}
 \log\|f_{a,L}\|_2=-(\Re a)L/2+o(L),&\Re a>0,\\[2mm]
 \|f_{a,L}\|_2=(1+o(1))\sqrt{2/L},&\Re a=0 .
 \end{array} \tag{2}
$$
Both estimates are optimal at the displayed precision. For a right site apply Cauchy–Schwarz to $e^{\bar a x}$ on the centered interval. For $a=i\gamma$, project $e^{-i\gamma x}$ onto parity $p$ before using Cauchy–Schwarz. Its projected squared norm is $L/2+p\sin(\gamma L)/(2\gamma)$. There is no zero site at the origin.

These functions are allowed to depend on the sites. No estimate of the required starting aperture from the finite list alone is asserted.

## 2. A nearly uniform mixture of gamma densities

First fix a desired decay rate $D>0$ for the **amplitudes** in the variable $T=L/2-1$. Fix numbers $0<\eta<\theta<1$ and choose $R>1$ with
$$
 R(1-\theta+\theta\log\theta)>D+1 .
$$
For each integer $N$ between $\lceil R\eta T\rceil$ and $\lfloor R\theta T\rfloor$ take the density
$R^N s^{N-1}e^{-Rs}/(N-1)!$ on $s\ge0$. There are $M\sim R(\theta-\eta)T$ such integers. Average the densities with equal weights and truncate to $[0,T]$, obtaining $v_T$. Let $I_T(z)=\int v_T(s)e^{zs}ds$. Its mass is $1+O(e^{-DT})$. The gamma tail bound proved in *WeilIndex* §6 holds uniformly over these integers with error $O(e^{-DT})$, since only their upper bound was used. Thus on $|\Re z|\le1/2$
$$
 I_T(z)=M^{-1}\sum_N (R/(R-z))^N+O(e^{-DT}).
$$
Choose $\Omega=R\exp((D+1)/(R\eta))$. At $|\Im z|\ge\Omega$ every summand has modulus at most $e^{-(D+1)T}$ by the lower bound on $N$. For fixed $0<d<1/2$, the last summand yields $I_T(d)\ge (2M)^{-1}\exp(d\theta T-d/R)$ eventually.

We also need the physical profile. Put $J_T=[\eta T,\theta T]$ and $v_T^0=\mathbf1_{J_T}/|J_T|$. Then
$$
 \|v_T-v_T^0\|_2=o(T^{-1/2}).
$$
Indeed $T v_T(Tu)$ on $0\le u\le1$ equals $TR/M$ times the probability that a Poisson variable of mean $RTu$ is between the least and greatest selected $N-1$. Its variance is $RTu$, so at every $u$ except the two endpoints $\eta,\theta$ this probability tends to $\mathbf1_{[\eta,\theta]}(u)$ by Chebyshev's inequality. Bounded convergence of the squared difference gives the claim.

## 3. Fixed interpolation before modulation

Let $Y=\max_{a\in S}|\Im a|+\Omega$ for a nonempty list. Form the finite set of **all** sites with $|\Im w|\le Y$. Choose a real even density $q$ as in *WeilIndex* §3, shrinking its support by a fixed factor if necessary so that its transform is nonzero at every point of this finite set. This works by convergence to 1 under dilation toward zero. Put $k=(\partial^2-1/4)q$. For every $a\in S\cup(-S)$ a fixed polynomial in $-\partial$ applied to $k$ gives a function $h_a$ whose transform on the finite set is the Kronecker delta at $a$. The polynomial is obtained by ordinary interpolation after division by $A_k(a)$. Every function has support in $[-1/4096,1/4096]$.

With $a=d+i\gamma$ let
$$
 u_a(x)=\int_0^T v_T(s)e^{-i\gamma s}
 [h_a(x-s)+p h_a(-x-s)]ds.
$$
The transform at $w$ is
$$
 A_{h_a}(w)I_T(w-i\gamma)+p A_{h_a}(-w)I_T(-w-i\gamma).
$$
This has value $I_T(d)$ at $a$, the parity multiple at $-a$, and zero at all other listed sites. Every site outside the list contributes an amplitude bounded by $C e^{-DT}/(1+|w|^2)$, from the high-frequency estimate and two integrations by parts on the fixed $h_a$. The inverse-square mass gives the same exponential bound in the weighted sequence norm.

For a right representative use $u_a/I_T(d)$. Young's convolution inequality gives $\|u_a\|_2\le C/\sqrt T$, hence the normalized norm is at most $C\sqrt T\, e^{-d\theta T}$. For a critical-line representative use
$$
 (u_a+p u_{-a})/(2I_T(0)).
$$
The values at the selected sites are again exact. To calculate the norm, the non-reflected part of $u_a$ differs in $L^2$ by $o(T^{-1/2})$ from $v_T^0(x)e^{-i\gamma x}$. First replace $v_T$ by $v_T^0$ using the profile estimate and Young's inequality. In the convolution with $h_a$, replacing $v_T^0(x-y)$ by $v_T^0(x)$ costs $O(T^{-1})$ in norm uniformly for $y$ on the fixed support. The remaining integral is $A_{h_a}(i\gamma)=1$. Apply this also at $-a$. The positive half-line profile of the normalized combination is thus
$$
 \frac{\mathbf1_{J_T}(x)}{2|J_T|}(e^{-i\gamma x}+p e^{i\gamma x})
$$
up to $o(T^{-1/2})$ in norm. The reflected profile has disjoint support and equal norm. The integral of the mixed exponential on $J_T$ is bounded independently of $T$, since $\gamma\ne0$. Thus the full squared norm is $(1+o(1))/((\theta-\eta)T)$.

## 4. Exact correction and simultaneous limits

Use the finite approximation in *WeilIndex* §§4 and 6 on these normalized combinations. Its hypotheses hold verbatim because the absolute mass of $v_T$ is at most 1, the divisors $I_T(d)$ for $d\ge0$ stay bounded away from zero, and all the polynomials are fixed. The resulting vectors have strict parity, degree at most $\lceil L^4\rceil$, exact boundary jets through order five and exact pole cancellations. For the physical approximation error $e$ the estimate
$$
 |A_e(w)|\le C e^{L/4}(\|e\|_1+\|e''\|_1)/(1+|w|^2)
$$
shows that the full weighted sequence error is still $O(e^{-c L^{3/2}})$ after decreasing $c>0$. This estimate is for the absolute square norm of ordinary evaluations, without cancellation between sites.

The finite matrix of selected evaluations differs from the identity by $O(e^{-c L^{3/2}})$. Multiply the test family by its inverse. This corrects the finitely many selected values exactly and changes norms and leakage by superexponentially small absolute amounts, since the finite list is fixed and its test norms and weighted sequence norms were bounded.

Finally take stages $l\ge3$ with $D=4l$, $\eta=1/l$ and $\theta=1-1/l$. At each stage use the just-proved estimates for all sufficiently large real $L$. Increase the thresholds strictly to infinity so the squared leakage is at most $e^{-lL}$, each critical-line squared norm times $(\theta-\eta)T$ is within $1/l$ of 1, and every right-site log norm divided by $L$ is at most $-d\theta/2+1/l$. Use the highest available stage at each aperture. Together with the lower bounds of Section 1 this proves (1) and (2) for the same family.

In particular, at zero physical norm the limits of these finite-slice transforms in $\ell^2(m_w)$ fill the entire closed subspace satisfying $a(-w)=p a(w)$. Finite-support data with that symmetry are obtained by finite combinations and general data by a further diagonal limit. Conversely every such transform satisfies the symmetry. This is a statement about limits with growing apertures. It does not supply a lower bound for the whole Weil form on an unbounded sequence.
