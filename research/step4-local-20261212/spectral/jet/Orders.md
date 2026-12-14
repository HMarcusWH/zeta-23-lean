# Adjacent determinants at one Fourier cutoff

## 1. A sparse sign test for the independent upper

For real $L\ge12$ let $K=\lfloor L/\log L\rfloor$. On $[0,L]$ take
$$
 s(t)=\sin^{2K}(\pi t/L),\quad g=(D^2-1/4)s,\quad D=d/dt,
 \qquad u_j=W_L(D^j g,D^j g)\quad(0\le j\le K).
$$
The functions are extended by zero. Here $W_L$ is the physical Weil pairing in the [canonical normalization](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/linkup/Matrix.md). Define
$$
 B_j=\begin{pmatrix}u_j&-u_{j+1}\\-u_{j+1}&u_{j+2}\end{pmatrix},
 \qquad d_j=\det B_j\quad(0\le j\le K-2).
$$
This is the actual Gram matrix on $D^jg,D^{j+2}g$. The functions have the same midpoint parity and both annihilate the poles. Their values and derivatives through order two vanish at both endpoints when $K\ge5$. No fitted coefficients or unknown zeros enter the choice of tests. All logarithms are natural.

Write $\Delta=\sup_{\rho}|\Re\rho-1/2|$ over nontrivial zeta zeros.

**Theorem.** Under RH all $d_j\ge0$. If $\Delta>0$, then for **every** sufficiently large real $L$, except for at most $L^{o(1)}$ indices $j$,
$$
 \boxed{d_j<0,\qquad \frac{\log(-d_j)}{2L}=\Delta+o(1).}             \tag{1}
$$
The errors are uniform in the retained indices. In particular for every fixed $\eta>0$ the exceptional count is at most $L^\eta$ eventually. We assume neither a rightmost zero nor a lower bound on spacing.

Consequently it is enough to find **one fixed** $\eta>0$ and arbitrarily large $L$ with
$$
 \#\{0\le j\le K-2:d_j\ge-1\}\ \ge\ L^\eta .                     \tag{2}
$$
One can replace $-1$ by $0$ or by $-e^{o(L)}$ with a prescribed subexponential allowance. Equivalently, at every sufficiently large integer $L$ one can prescribe any $\lceil L^\eta\rceil$ distinct indices for $0<\eta<1$ and ask for the inequality on all of them at arbitrarily late integers. The result holds with indices of either single parity if desired. The number of indices demanded can be a vanishing fraction of the available ones.

This sharpens the [fixed-slope two-vector test](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/sources/spectral/Determinant.tex) in a different direction. The degree is sublinear, the aperture does not move within a test, and the two successive limits there are replaced by a single one. The [Schur count](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/advances/study/continuation/Schur.md) treats eigenvalues of whole parity spaces at this order of cutoff. The many negative pairs in (1) can share a single negative direction. They do not imply a comparable number of negative eigenvalues.

## 2. A finite set of exponential terms

Put $w=\rho-1/2$, and write $m_w$ for multiplicity, summing over distinct sites. With $F_f(w)=\int_0^L f(t)e^{-wt}dt$ the explicit formula for real tests gives $W_L(f,h)=\sum_w m_w F_f(w)F_h(-w)$. Repeated integration by parts gives $F_{D^jg}(w)=w^j F_g(w)$, since $g$ vanishes to order $2K-2$. This proves the Gram identity and the assertion under RH. The sine recurrence in the two-vector note gives
$$
 F_g(w)=(1-e^{-wL})A(w),\qquad
 A(w)=\frac{(w^2-1/4)(2K)!(\pi/L)^{2K}}
 {w\prod_{\ell=1}^K(w^2+(2\pi\ell/L)^2)} .
$$
We now assume $\Delta>0$. At an off-line representative $p=\delta+i\gamma$ with $\delta,\gamma>0$, put
$$
 z_p=-p^2,\quad c_p=m_p e^{pL} A(p)^2,\quad
 s_p=\log|z_p|,\quad \theta_p=\arg z_p=-2\arcsin(\delta/|p|).
$$
The four terms for $p,\bar p,-p,-\bar p$ give $4\Re(c_p z_p^j)$ plus the terms replacing $e^{pL}$ by $e^{-pL}-2$. The latter, together with all line sites, are bounded uniformly for large $L$ and $0\le j\le K$. In fact $|\gamma|>4$ on the whole spectrum and $\sum m_w/|w|^2<\infty$ suffice. For $L$ sufficiently large the denominator factors have absolute values at least $|w|^2/2$, so
$$
 |A(w)|\le 2 |w|\,(8\pi^2 K^2/L^2)^K |w|^{-2K}
 \le 2 |w|^{1-2K}.
$$
Thus the portion above $|w|>Y\ge4$ costs $O(e^{\Delta L}Y^{4-2K})$ for all these orders, including multiplicities. At every fixed off-line representative $\log |c_p|=\delta L+o(L)$ by Stirling's formula and $K\log(L/K)=o(L)$.

Let $\beta_0=\max_p\log|c_p|$ over the off-line representatives. The maximum exists by tail decay. The last two estimates give $\beta_0/L\to\Delta$. Put
$$
 h=\sqrt{(\Delta-\beta_0/L)_+ + 1/\log L},\qquad Y=L^h,
 \qquad \mathcal P=\{p:|p|\le Y,\ \delta\ge\Delta/2\}.
$$
Here and below $\mathcal P$ contains only the upper right representatives. Its size $N$ is $L^{o(1)}$ by the ordinary zero count $O(Y\log(2Y))$. The terms with $\delta<\Delta/2$ cost $O(e^{\Delta L/2})$. The other discarded terms cost $O(e^{\Delta L-(2-o(1))hL})$. Since $h\to0$, $hL\ge L/\sqrt{\log L}$ and $\beta_0\ge\Delta L-h^2L$, the maximizer belongs to $\mathcal P$ eventually. Uniformly for $0\le j\le K$,
$$
 \begin{aligned}
 u_j &=4\Re\sum_{p\in\mathcal P} c_p z_p^j+O(e^{\beta_0-hL}),\\
 B(j)&=\max_{p\in\mathcal P}\big(\log|c_p|+js_p\big)
           =\Delta L+o(L),\qquad B(j)\ge \beta_0 .                      \tag{3}
 \end{aligned}
$$
Here $B(j)$ is a scalar envelope, distinct from the matrix $B_j$. It is increasing because $|p|>4$. The uniform upper bound follows from the same absolute sum estimate. The truncation is an argument about the zeros. It is not required in the proposed computation.

## 3. Comparing phases where the real growth rates meet

Each term in (3) gives an affine line $\ell_p(t)=\log|c_p|+ts_p$. Let $\mathcal C$ contain all real intersections of nonparallel pairs. There are at most $N^2$ such points. At an integer $0\le j_0\le K-2$ put
$$
 r=\min\{L,\operatorname{dist}(j_0,\mathcal C)\},
$$
using $r=L$ for an empty set. Choose a maximizing term $p_*$ at $j_0$ and write $d_p=\ell_*(j_0)-\ell_p(j_0)\ge0$. For $r>0$ we have $r|s_p-s_*|\le d_p$. We claim that, with an absolute constant $C$ for all sufficiently large $L$,
$$
 |\lambda_p|\le C(d_p+1+\log Y)/r,\qquad
 \lambda_p=s_p-s_*+i(\theta_p-\theta_*).                            \tag{4}
$$
To see this, use $(s,\delta)$ as coordinates, $p=\delta+i\sqrt{e^s-\delta^2}$. On $s\ge\log16$, $0\le\delta\le1/2$, the derivatives of $p$ in those coordinates are $O(|p|)$, and the derivatives of $\theta$ are bounded. Each nonconstant logarithm of modulus in $\log|A(p)|$ has bounded derivatives there, by the same denominator bounds as before. Thus $2\log|A|$ has Lipschitz constant $O(K+1)$. The logarithms of multiplicities are $O(1+\log Y)$. Subtract the two lines to obtain
$$
 L|\delta_p-\delta_*|\le d_p+O(1+\log Y)
    +O(K+1)\big(|s_p-s_*|+|\delta_p-\delta_*|\big).
$$
Absorb the last displacement term using $K=o(L)$ and use $r\le L$. This proves (4), including parallel lines. The dependence of the modulus of $c_p$ on the horizontal displacement is essential.

Consider the entire function
$$
 H(t)=\sum_{p\in\mathcal P} a_p e^{\lambda_p t},
 \qquad a_p=\frac{c_p z_p^{j_0}}{c_*z_*^{j_0}} .
$$
We have $a_*=1$, $|a_p|=e^{-d_p}$. Fix a sufficiently small absolute $\kappa>0$ with $20\kappa C<1/2$. By (4),
$$
 \log\max_{|t|\le20\kappa r}|H(t)|\le O(1+\log N+\log Y).          \tag{5}
$$
At integer arguments this is the exact sum in (3) divided by $c_*z_*^{j_0+t}$. In particular no fractional complex powers enter the sampled moments.

## 4. A lower sample without separation

There exists an integer $0\le l\le N$ with
$$
 \log |H(l)|\ge -O((N+1)^2\log L).                                  \tag{6}
$$
For the proof put $y_p=z_p/z_*$. Among the $N$ disjoint shells
$$
 L^{-k-1}\le |y_p-1|<L^{-k},\qquad k=2,\ldots,N+1,
$$
at least one is empty, because $p_*$ is at the center. For this $k$ call a point outside if $|y_p-1|\ge L^{-k}$ and inside otherwise. Form
$$
 P(X)=\prod_{\rm outside}\frac{X-y_p}{1-y_p}=\sum b_l X^l .
$$
Its coefficient one-norm is at most $\exp(O((N+1)^2\log L))$, since $|y_p|\le Y^2$. At every inside point $P(y_p)=1+O(N/L)$ by the empty shell. There $|p-p_*|\ll Y L^{-3}$, using $p^2-p_*^2$ and the common quadrant. The factors $e^{(p-p_*)L}$, $(z_p/z_*)^{j_0}$ and $(A(p)/A(p_*))^2$ all equal $1+o(1)$ uniformly, the last by integrating its logarithmic derivative on the short segment. Hence $a_p=(m_p/m_*)(1+o(1))$ inside. The multiplicities are positive. Therefore
$$
 \Re\sum_l b_l H(l)=\Re\sum_{\rm inside}a_pP(y_p)\ge1/2
$$
eventually, proving (6). Even a cluster far below the inverse aperture scale cannot invalidate this estimate.

## 5. From a lower sample to three neighboring orders

Here are details of the analytic estimate. Write $R=\kappa r$ and $M=C_1(N+1)^2\log L$, with a large constant $C_1$. Suppose $R\ge10(N+1)$. The sample $l$ lies in $[0,R/10]$. On the disk of radius $16R$ about $l$, (5) bounds the log modulus by $M$, and (6) bounds it below by $-M$ at $l$. Jensen's formula shows there are $O(M)$ zeros with multiplicity within $9R$. Take a radius $R'\in[7R,8R]$ with no zero on the circle. Divide out the corresponding disk Blaschke factors. The remaining zero-free analytic function $G$ has $\log |G|\le M$ by the maximum principle and $\log|G(l)|\ge-M$ because the factors are contractive. Harnack's inequality for $M-\log|G|$ and the interior gradient bound for harmonic functions give
$$
 \log |G|\ge -O(M),\qquad |G'/G|=O(M/R)\quad (|t-l|\le4R).
$$
For each removed zero $\zeta$, the disk factor has modulus at least $|t-\zeta|/(2R')$ there and its logarithmic derivative has magnitude $\le1/|t-\zeta|+O(1/R)$. These statements follow by writing the factor as
$R'(t-\zeta)/(R'^2-\overline{(\zeta-l)}(t-l))$.

Fix an arbitrarily small $0<\xi<1/10$. For $r\ge L^{2\xi}$ remove the integers $t$ within $2L^\xi$ of any removed zero. This removes $O(ML^\xi)$ integers. At all remaining integers with $|t|\le R$, the interval $[t,t+2]$ stays at distance at least $L^\xi$ from those zeros. Thus
$$
 |H(t)|\ge\exp(-O(M\log L)),\qquad
 H(t+i)/H(t)=1+O(ML^{-\xi})\quad (i=1,2),                           \tag{7}
$$
where $i$ denotes an integer increment. The ratio follows by integrating $H'/H$ over a real segment.

To count blocks, first omit the integers within $L^{2\xi}$ of a crossing. There are $O((N^2+1)L^{2\xi})$ such integers. Divide the remaining integers into dyadic classes $2^a\le r<2^{a+1}$. A class lies in at most $O(N^2+1)$ intervals of length $O(2^a)$ around the crossings, with the entire range also allowed when $2^a\ge L/2$. Subdivide these intervals into lengths at most $\kappa 2^a/2$ and choose a center $j_0$ in the class from each nonempty subinterval. Every member is covered by $|t|\le\kappa r(j_0)$ about one of these centers. Thus $O_\kappa((N^2+1)\log L)$ blocks suffice. The total excluded count is at most $L^{2\xi+o(1)}$.

## 6. The determinant and its exact stability certificate

At a retained $j=j_0+t$ set $Z=c_*z_*^j H(t)$, $z_*=\rho_*(a+ib)$, $\rho_*=|z_*|$, $a^2+b^2=1$. From (3) and (7),
$$
 \log|Z|=\Delta L+o(L),\qquad
 u_{j+i}=4\Re(Z z_*^i)+O(|Z|\rho_*^i L^{-\xi+o(1)})\quad (i=0,1,2).
$$
Indeed the maximizing line at $j_0$ stays maximal throughout this block, and $M\log L=L^{o(1)}=o(hL)$. Also
$|b|=2\delta_*\gamma_*/|p_*|^2\gg_\Delta Y^{-1}=L^{-o(1)}$.
Set $S=4|Z|$. Use $x=u_j/S$ and choose $y$ as the imaginary part of $Z/|Z|$ for the moment. The pair $(x,y)$ has length $1+O(L^{-\xi+o(1)})$. Rescale $S$ by that length and divide both coordinates by it, retaining the notation. We now have $x^2+y^2=1$ exactly and
$$
 \frac{u_j}S=x,\quad
 \frac{u_{j+1}}{S\rho_*}=ax-by+b^2u,\quad
 \frac{u_{j+2}}{S\rho_*^2}=(a^2-b^2)x-2aby+b^2v
$$
with $|u|,|v|\le1/8$ eventually. The last step uses $L^{-\xi+o(1)}=o(b^2)$.

The following real polynomial inequality is the exact component checked by the Encabulator. Write $C=ax-by$, $P=ay+bx$, and $D=d_j/(S^2\rho_*^2)$. On the two unit circles,
$$
 \begin{aligned}
 -D-b^2/2={}& b^2\left[(2u+C/2)^2+(2v-x/4)^2+(bu)^2
                  +P^2/4+y^2/16+1/16\right]\\
 &+4b^2\big[(1/64-u^2)+(1/64-v^2)\big]\ \ge\ 0.                    \tag{8}
 \end{aligned}
$$
The equality multipliers for $x^2+y^2-1$ and $a^2+b^2-1$ are $11b^2/16$ and $-b^2(x^2+y^2)/4$ respectively. Hence $d_j\le-S^2\rho_*^2 b^2/2$. The upper bound on the magnitude follows from (3). Since $\xi$ is arbitrary this proves (1). For a single exceptional set with the stated uniform convergence, take $|\,\log(-d_j)/(2L)-\Delta\,|$ bounded by the uniform envelope error from (3) plus $O((M\log L+\log Y+1)/L)$ with a fixed sufficiently large constant. All retained indices obey that bound for each fixed $\xi$ and sufficiently large $L$.

## 7. Consequences and limits

If $\Delta$ is attained and positive the exceptions disappear. Take a site at displacement $\Delta$ of smallest positive ordinate. For every other site in a fixed bounded range a smaller displacement gives exponential suppression. For an equal displacement the ratio in magnitude is bounded by a constant times $(|p_*|/|p|)^{4K-2j}\exp(o(K))$, uniformly for $j\le K$, by expanding the denominator factors. For $|p|$ above a sufficiently large fixed bound the same estimate with the polynomial prefactor $O(m_p |p|^2)$ sums to $o(1)$ relative to the chosen term, by $\sum m_p/|p|^2<\infty$. The uniform expansion error here is $O(K^3/L^2)=o(K)$. Thus (8) applies at every index for large $L$.

Even without attainment, for any fixed $\alpha>1$ take $L_n=n^\alpha$ and $j_n=\lfloor (K(L_n)-1)t\rfloor$ with $0\le t<1$. Under failure of RH the set of offsets failing (1) at stage $n$ has measure $O(L_n^{-1+o(1)})$, a summable series. Thus for almost every fixed offset, the single determinant has the negative rate (1) eventually. This does not select a particular offset.

For a concrete positive range, the [earlier endpoint derivative bound](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/research/det2/HighJets.md) provides a lower bound on a specified high-moment subspace for every sufficiently large $L$ at a fixed positive degree-to-length ratio. It is important that $K/L$ in this note tends to zero. The same high-moment tail argument then eventually loses its saving. There is no independent proof of (2) here.

## 8. The sparse test holds through a finite log length of $10^{116}$

For every real $12\le L\le 10^{116}$ the following holds for the **same moving cutoff** $K$ used in (1):
$$
 d_j\ge-1\qquad (0\le j\le\min(K-2,\lceil\sqrt L\rceil-1)).          \tag{9}
$$
This is a bound with tolerance. It gives no assertion of strict positivity of those determinants throughout this range. Here $L$ is the support length in the logarithmic variable. The verification height for zeta stays at $H=3\cdot10^{12}$. The start through 40 follows from [Filter §§1–7](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/encabulator/filter/Filter.md) since $K\le10$ there. For $L\ge40$, $K\ge10$ and $I=\lceil\sqrt L\rceil+1\le K$. Indeed $L/\log L-\sqrt L>3$ at 40 and is increasing thereafter, as both $\sqrt L/\log L$ and $1-1/\log L$ increase.

Write $x=\log L$, so $3.68<x<267.11$. The largest physical angular frequency is at most $2\pi/x<2$. The [Platt–Trudgian verification](https://arxiv.org/pdf/2004.09765#page=2) makes the low part of every pair matrix positive semidefinite. There are fewer than $4H^2$ low sites with multiplicity by the inverse-square sum $\sum|\Im\rho|^{-2}<4$ used in Filter §4. The Fourier coefficients of $s$ have absolute sum one in the unnormalized basis by the binomial theorem. Hence each low entry has magnitude at most
$$
 C=100H^2 L^2 4^I
$$
by bounding each transform on the line by $5 L 2^I$.

For $|w|\ge H$, the elementary Stirling upper bound gives $(2K)!\le4\sqrt K(2K/e)^{2K}$. In the denominator each quadratic factor has modulus at least $|w|^2(1-4/H^2)$. Consequently
$$
 |A(w)|\le 8\sqrt K |w|\left(\frac{2.32}{x|w|}\right)^{2K}
$$
since $2\pi/(e\sqrt{1-4/H^2})<2.32$. In the site sum the exponential factor costs at most $4e^{L/2}$. Extracting $|w|^{-2}$ to sum absolutely and using $I\le K$ gives the same upper bound for the absolute high contribution to each entry,
$$
 E=1024 K H^{2I+4}e^{L/2}\left(\frac{2.32}{Hx}\right)^{4K}.
$$
Each matrix therefore has bottom eigenvalue at least $-2E$ and top eigenvalue at most $2(C+E)$. For opposite signs, $8CE<1$ suffices for (9), since $C>1$ and then $E<C$.

Here are the numerical margins, with natural logarithms. We have
$$
 \log(8CE)\le 188+3x+60I+L/2-4K\log(Hx/2.32).
$$
For $x\le30$, use $4\log(Hx/2.32)>116$ and $L/2\le15(K+1)$. The right side is at most $293-41K<0$. For $30\le x\le267.11$, $4\log(Hx/2.32)<136$ and the decreasing function $4\log(Hx/2.32)/x$ exceeds $0.501$ even at the right endpoint. Using $K\ge L/x-1$ and $I\le\sqrt L+2$ gives the upper bound
$$
 444+3x+60\sqrt L-0.001L<0.
$$
This last inequality holds at $x=30$ and improves after division by $L$. This proves (9). The same comparison eventually fails because $4\log(Hx/2.32)/x\to0$. Its failure describes a limit of the absolute tail estimate, not the sign of the actual determinant.

## 9. Reproduction

Run [replay.py](replay.py) with the checkout path of [Encabulator e4eb516](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/e4eb516643ceeae2cd2cce9cced053bfd22baafe) and a fresh output directory outside this tree. Use Python 3.12, SymPy 1.14 and Node 24. It expands (8) independently in SymPy and sends the exact six-variable inequality and multipliers to the Encabulator semialgebraic verifier. All twelve modified witnesses must be rejected.

The program separately reconstructs the canonical nine-mode source at $L=49/4$, $K=4$ and evaluates the three derivative pairs of §1 using the unnormalized physical vectors. With outward rounding the three determinants in order lie in
$$
 (5.66521,5.66522)\,10^{-30},\quad
 (8.57859,8.57860)\,10^{-25},\quad
 (1.48509,1.48510)\,10^{-19}.
$$
For each pair the matrix of midpoints minus the diagonal of radius row sums is a lower bound in quadratic form by $2|xy|\le |x|^2+|y|^2$. Each such lower matrix is checked by portable proof in Node and Python, including optimized Python. The altered goals must fail. These checks cover one actual aperture and the polynomial implication (8). They do not supply the analytic argument in §§2–5 or the unbounded positive signs in (2).
