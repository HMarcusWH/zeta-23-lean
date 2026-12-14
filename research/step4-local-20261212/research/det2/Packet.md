# One compact packet and one mixed Weil pairing

**A spectral criterion with no input from the geometric construction.** The test below uses a fixed smooth function and an explicit compactly supported average of its translates. The two labels are an integer $j\ge10$ and an integer $n\ge1$. There is one complex number to control. A genuine two-dimensional Gram determinant gives the same criterion. The absence of a general bound on this number is the obstruction. The numerical range in §6 uses additional zero information, separate from the criterion.

## 1. Physical objects

Write $F_f(w)=\int f(t)e^{-wt}\,dt$. Use the physical canonical Weil pairing from the [two-vector note](../../sources/spectral/Determinant.tex), linear in its first argument,

$$
 W(f,h)=\sum_w m_w F_f(w)\overline{F_h(-\bar w)},\qquad Q(f)=W(f,f).
$$

The distinct centered sites $w=\rho-1/2$ have multiplicity $m_w$, are closed under negation and conjugation, and have $|\Re w|\le1/2$. Let $\Theta=\sup_w\Re w$. To remove any domain issues we give a smooth compact test. Let $\mu$ be the law of $\sum_{\ell\ge1}U_\ell$ where the $U_\ell$ are independent uniforms on $[0,2^{-\ell}]$. It has a smooth density $p$ supported on $[0,1]$. Indeed its Fourier transform decays faster than any power, using any fixed number of initial uniform factors. Fourier inversion and differentiation give this assertion. Put

$$
 h_0=(e^{-10t}\mathbf 1_{[0,1]}(t))^{*6},\qquad
 g=(D_t^2-1/4)(h_0*p),\qquad
 G(w)=F_g(w)=(w^2-1/4)
 \left(\frac{1-e^{-(10+w)}}{10+w}\right)^6
 \prod_{\ell\ge1}\frac{1-e^{-2^{-\ell}w}}{2^{-\ell}w}.
$$

The factors have removable values at zero. The infinite product converges locally uniformly, with tails differing from one by a summable sequence on each compact set. Its possible zeros are purely imaginary. Thus $g$ is real, smooth, supported on $[0,7]$, neutral at both poles $w=\pm1/2$, and visible at every off-line zero. Its norm is fixed.

Let $s=j+n^{-1/3}$, $\alpha=n^{-2/3}$ and $N=n+1$. For $\tau_Lg(t)=g(t-L)$ set

$$
 V_{j,n}(t)=\frac{s^N}{n!}\int_0^{2n/s} L^n e^{-sL-i\alpha L}\tau_Lg(t)\,dL.
$$

This is a smooth pole-neutral vector on the single aperture $[0,7+2n/s]$. Its $L^2$ norm is at most $\|g\|_2$ by the integral triangle inequality. Define

$$
 Z_{j,n}=W(V_{j,n},g),\qquad
 D_{j,n}=Q(g)Q(V_{j,n})-|Z_{j,n}|^2.
$$

All physical parameters are chosen without knowing any zero. These are new tests on the canonical form. They do not purport to be vectors in the three-mode space or in a particular finite padded predecessor.

## 2. Result

Let $r_j=\min_w|j-w|$ and $\lambda_j=j\max(0,\log(j/r_j))$. For each **fixed** $j\ge10$ the following alternatives hold.

| Disk $\lvert j-w\rvert\le j$ | Mixed pairing | Gram determinant |
|---|---|---|
| Empty | $Z_{j,n}\to0$ | $D_{j,n}\to0$ |
| Occupied, including tangency | $\lvert Z_{j,n}\rvert\to\infty$ | $D_{j,n}\to-\infty$ |

In both cases $Q(V_{j,n})\to0$, and

$$
 \lim_{n\to\infty}\frac{j}{n}\log(1+|Z_{j,n}|)
 =\lim_{n\to\infty}\frac{j}{2n}\log(1+[-D_{j,n}]_+)
 =\lambda_j,\qquad \lim_{j\to\infty}\lambda_j=\Theta . \tag{1}
$$

In particular each of the following is equivalent to RH.

1. For arbitrarily large integers $j$, arbitrarily large $n$ satisfy $|Z_{j,n}|\le1$.
2. For arbitrarily large integers $j$, arbitrarily large $n$ satisfy $D_{j,n}\ge-1$.

The order of choices is part of the assertion. A sequence of pairs with each $j$ used once does not suffice.

## 3. Absolute bounds

A short analytic estimate is useful for giving an explicit scale to the test. The genus-one product and reflection of the completed xi function give

$$
 \sum_\rho\frac{1-\Re\rho}{|1-\rho|^2}
 =\frac{\xi'(1)}{\xi(1)}
 =1+\frac{\gamma_E}{2}-\frac12\log(4\pi)<\frac1{20}. \tag{2}
$$

The sum counts multiplicity. For the first equality pair $\rho$ and $1-\rho$ in the logarithmic derivative, canceling the constant by reflection. The second follows by expanding the pole at one and using $\psi(1/2)=-\gamma_E-2\log2$. One can use $\gamma_E\le\sum_{k\le30}1/k-\log30<.6$ and $\log(4\pi)>2.5$. There are no real zeros in the open strip by the alternating series. For any zero at height $t>0$, its orbit under reflection and conjugation contributes at least $1/(1+t^2)$ to (2), even on the line. Thus $|t|>\sqrt{19}>4$. By reflection the sum with numerator 1 and denominator $1+t^2$ is at most twice (2). In particular $\sum_w m_w/|w|^2<.11$.

Set $c_w=m_w G(w)G(-w)$. The product of the two uniform-law transforms has modulus at most $e^{1/2}$ by the support length. Also $|10\pm w|\ge|w|$ and $|w^2-1/4|\le(65/64)|w|^2$. Therefore

$$
 |c_w|\le 4m_w |w|^{-8},\qquad
 S_c=\sum_w |c_w|<.001 . \tag{3}
$$

The function is real on the time side, so conjugation gives the Hermitian pairing and $Q(g)=\sum c_w$. The sign of this constant is unneeded.

## 4. Scalarization

Define the truncated transform
$$
 K_n(z)=\frac{s^N}{n!}\int_0^{2n/s} L^n e^{-sL+zL}\,dL .
$$
For $|\Re z|\le1/2$ the omitted tail in modulus is at most
$$
 e^{-n(1-1/s)}2^{n+1}\le2e^{-.20n}.
$$
Indeed, on $L\ge2n/s$ retain $e^{-sL/2}$ and bound $e^{-(s/2-1/2)L}$ at the lower endpoint. Hence $K_n(z)=(s/(s-z))^N+O(2e^{-.20n})$ with the displayed absolute error. Translation and then negation of the zero index give

$$
 Z_{j,n}=\sum_w c_w K_n(w-i\alpha),\qquad
 Q(V_{j,n})=\sum_w c_w K_n(w-i\alpha)K_n(-w+i\alpha). \tag{4}
$$

Here the mixed term was reindexed by $w\mapsto-w$ and the product by the same change of index. The conjugation in the second factor reverses the modulation. For the full moment each individual factor has modulus at most $(20/19)^N$, so replacing both factors in the product changes the sum by $O(S_c e^{-.14n})$. Their product is
$$
 \left(\frac{s^2}{s^2-(w-i\alpha)^2}\right)^N.
$$
Since $|\Im w-\alpha|>3$ and $|\Re w|\le1/2$, the real part of the denominator is greater than $s^2+8$. At fixed $j$ this proves exponential decay of $Q(V_{j,n})$. It says nothing comparable yet about the cross term.

## 5. Selecting a unique nearest site

Set $z_n=s+i\alpha$. The full mixed term is exactly the power sum $\sum_w c_w(s/(z_n-w))^N$. Only finitely many sites lie in any fixed bounded disk by discreteness. If $r_j>j$, then $\sup_w s/|z_n-w|$ stays strictly below one eventually. The mixed pairing tends to zero by (3)–(4).

Suppose $r_j\le j$. All sites at distance $r_j$ from $j$ have positive real part, since $|j-w|^2-j^2=|w|^2-2j\Re w$. In particular all their coefficients are nonzero. Among these sites take the one $w_*$ of largest real part, breaking a tie by largest imaginary part. This choice is unique. The squared distances satisfy
$$
 |z_n-w|^2=|j-w|^2+2n^{-1/3}(j-\Re w)-2n^{-2/3}\Im w+n^{-2/3}+n^{-4/3}.
$$
For all sufficiently large $n$, every competitor has squared distance exceeding the winner's by at least $c_j n^{-2/3}$. For the originally tied sites this is the displayed lexicographic comparison on a finite set. For all other sites use the positive gap to the next distance at $j$ and the reverse triangle inequality. Consequently all other powers in the sum are at most $e^{-c'_j n^{1/3}}$ times the winning modulus. Absolute summability controls their entire sum.

In the tangent case $r_j=j$ the winning squared distance minus $s^2$ is
$$
 -2n^{-1/3}\Re w_* -2 n^{-2/3}\Im w_*+n^{-4/3},
$$
strictly negative of order $n^{-1/3}$. The winning power grows at least as $e^{c''_j n^{2/3}}$. In the interior case it grows exponentially in $n$. Thus in either case

$$
 |Z_{j,n}|=|c_{w_*}|\left(\frac{s}{|z_n-w_*|}\right)^N(1+o_j(1)).
$$

This proves the alternatives and the inner limits. For the last limit, $r_j\ge j-\Theta$ gives the upper estimate. Any fixed site $w$ has $j\log(j/|j-w|)\to\Re w$, giving the lower estimate after taking the supremum. No maximum-displacement zero is required. Each right-half-plane site enters all disks with $j\ge |w|^2/(2\Re w)$, proving both equivalences.

## 6. A finite range from external information

This paragraph **adds arithmetic information** to (1). By [Platt–Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) the verified height is $3\,000\,175\,332\,800$. This alone excludes right sites in each disk $10\le j\le 9\cdot10^{24}$, since $2\Re w\le1$. With the further local paper result of [Edge272](Edge272.md), put

$$
 H=3\cdot10^{12},\qquad
 J=\lfloor H^2/.9851\rfloor=9\,136\,128\,311\,846\,513\,044\,360\,978 .
$$

For every $10\le j\le J$ and **every $n\ge1$**, one has $|Z_{j,n}|<.003$ and $D_{j,n}>-1$. Indeed the full moment factors in (4) have modulus at most one. For a line site this follows immediately. For any other site write $t=|\Im w|$. Between the verified height and $1.1H$, the local estimate gives $2|\Re w|<.9851$. Then $(t-1)^2>H^2+.9851\ge .9851(j+1)$, so $|s\pm(w-i\alpha)|^2>s^2$. At $t>1.1H$ use $(t-1)^2>J+1$. Adding the tail in §4 gives $|K_n|<3$ and therefore $|Z|<3 S_c$, $|Q(V)|<9 S_c$, $|D|\le18 S_c^2$. For the smaller $9\cdot10^{24}$ range even the all-$n$ argument uses only the verified height and $2|\Re w|\le1$.

The integer $j$ here is a **disk parameter**. It is different from the slope index of the sine-power determinant in HighJets and Edge272. Comparing their numerical cutoffs as if they were the same quantity would be misleading.

## 7. What an independent proof must control

On these very packets the two diagonal values are already bounded, one tending to zero. A uniform Cauchy–Schwarz inequality for $W$ would control $Z$, but its use here would assume positivity of a form under investigation. The explicit estimate above requires additional inputs only in §6. The open task is to bound the single cross pairing on a cofinal set for unbounded fixed $j$, using the actual spectral operator. The two coordinates of the Gram matrix depend on the aperture. No conclusion about a preassigned rank-two subspace of a fixed truncation is implied.
