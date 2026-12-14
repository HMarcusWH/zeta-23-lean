# A sign test between successive tilted coefficients

Let $\xi$ denote the entire completed zeta function and $H=\xi'/\xi$. Write
$$
 h_n(t)=[z^n]H\!\left(\frac12+\frac{1+z}{1-z}+it\right),
 \qquad t_n=1/\lceil\sqrt n\rceil,\qquad a_n=|h_n(t_n)|^2\quad(n\ge1).
$$
The following criterion uses one comparison with the preceding value. Its proof requires no numerical zero verification.
$$
 \boxed{\quad\mathrm{RH}\quad\Longleftrightarrow\quad a_{n+1}\le a_n
 \text{ for arbitrarily large integers }n.\quad}                 \tag{1}
$$
Under RH there are constants $B\in\mathbb N$, $c>0$ such that **every** sufficiently late block of $B$ consecutive indices contains both an increment $a_{n+1}-a_n\ge c$ and a decrement $a_{n+1}-a_n\le-c$. If RH fails, the sequence is eventually strictly increasing and the smaller of the two limiting ratios is strictly larger than one. In particular every sufficiently late increment tends to positive infinity. One may equivalently use the same shift $t_n$ for both coefficients in the comparison. The criterion even tolerates an additive $o(1)$ error in each squared magnitude.

This is a reduction. We do not have an independent proof of the required infinitely many descents for zeta.

## 1. The coefficient expansion

Write $w=\rho-1/2=\delta+i\gamma$ at a nontrivial zero, with multiplicity $m_w$. There is an elementary low-height bound sufficient for all the arguments here. The genus-one logarithmic derivative and reflection give
$$
 \sum_\rho m_\rho\Re\frac1{\rho(1-\rho)}
 =2\xi'(1)/\xi(1)=2+\gamma_E-\log(4\pi)<0.05 .
$$
For example, the constant in the real-part logarithmic derivative vanishes at the symmetry center, and the last equality is the Laurent expansion at one. If $b=\Re\rho$, $A=\gamma^2+b(1-b)>0$, then
$$
 \Re\frac1{\rho(1-\rho)}
 =\left(A+\frac{\gamma^2(1-2b)^2}{A}\right)^{-1}
 \ge\frac1{\gamma^2+5/4}.
$$
Thus $|\gamma|>4$ and $\sum m_w/\gamma^2<\infty$. The classical zero count guarantees infinitely many distinct ordinates.

For $|t|\le1$ define
$$
 v=w-it,\qquad q_w(t)=-\frac{1+v}{1-v},\qquad
 b_w(t)=\frac{2m_w}{1-v^2}.
$$
For all $n\ge1$ we have
$$
 h_n(t)=\sum_w b_w(t)q_w(t)^n .                                      \tag{2}
$$
Indeed, the term $(1-z)/((1-v)+(1+v)z)$ in the logarithmic derivative has that coefficient after multiplication by the multiplicity. The regularizing constants do not affect positive orders. The paired expansion converges normally near zero, and $\sum_w\sup_{|t|\le1}|b_w(t)|<\infty$.

On RH the $q_w$ have modulus one and the $b_w$ are positive. The real-part logarithmic derivative gives $\sum b_w(t)=2\Re h_0(t)$, proving the usual modulus bound. Below, $M$ denotes a common finite upper bound for these sums.

## 2. Failure of RH forces increase even across the square boundaries

At a right site put
$$
 X(t)=\frac{2\delta}{1+\delta^2+(\gamma-t)^2},\qquad
 r_w(t)=\log|q_w(t)|=\operatorname{atanh}X(t).
$$
Suppose there is a right site. The maximum $r>0$ at $t=0$ is attained by finitely many sites, with a strict gap to all others because $r_w(t)\to0$ uniformly at high ordinates. Within this finite tie let $X=X(0)$ be common. The slope
$$
 r'_w(0)=\frac{2X\gamma}{(1-X^2)(1+\delta^2+\gamma^2)}
$$
is positive at positive ordinates and largest at the least positive ordinate in the tie. For fixed $X$, $\gamma/(1+\delta^2+\gamma^2)=X\gamma/(2\delta)$. The relation $2\delta=X(1+\delta^2+\gamma^2)$ has just one branch with $0<\delta<1/2$ and gives
$$
 \frac{d}{d\gamma}(\gamma/\delta)
 =\frac{X-\delta}{(1-X\delta)\delta^2}<0
$$
there at $\gamma>4$. Thus the winning site $w_*$ is unique for small positive $t$, and its gap in log modulus is at least $c_*t$ for some $c_*>0$. Terms at the same site are already merged by multiplicity.

Abbreviate $r_*(t)=r_{w_*}(t)$, $s=r_*'(0)$. By (2) and the uniform summability,
$$
 a_n=|b_{w_*}(t_n)|^2 e^{2n r_*(t_n)}
      (1+O(e^{-c_* n t_n})).
$$
The same estimate applies at $n+1$ with its own shift. For nonsquare $n$ the shift stays fixed. At $n=m^2$ it changes from $1/m$ to $1/(m+1)$, with $n(t_{n+1}-t_n)\to-1$. Smoothness of the winning branch near zero proves
$$
 \log\frac{a_{n+1}}{a_n}=2r-2s\,\mathbf1_{n\ {\rm square}}+o(1).       \tag{3}
$$
Both limiting values are positive, since $X<1/17$, $r\ge X$, and
$$
 0<s/r\le\frac{2}{\gamma_*(1-X^2)}<1 .
$$
For the common-shift comparison the second term in (3) disappears. In either version $\log a_n/n\to2r>0$.

## 3. Uniform recurrence of both signs under RH

For a fixed $|t|\le1$ let $D_j(t)=|h_{j+1}(t)|^2-|h_j(t)|^2$. With $q_\gamma=q_{i\gamma}(t)$, $b_\gamma=b_{i\gamma}(t)$ and $\beta_{\gamma\nu}=q_\gamma\overline{q_\nu}$,
$$
 D_j(t)=\sum_{\gamma,\nu} b_\gamma b_\nu
      (\beta_{\gamma\nu}-1)\beta_{\gamma\nu}^j .
$$
The sum of absolute coefficients is at most $2M^2$. Let $\gamma_1$ be the least positive ordinate. There is a unique largest difference of principal arguments, coming from $(-\gamma_1,\gamma_1)$, since
$$
 \arg q_\gamma=-2\arctan(1/(\gamma-t)).
$$
All differences have absolute value at most $4\arctan(1/3)<\pi$, so no other pair produces the same circular frequency. Let $\beta_*=\beta_{-\gamma_1,\gamma_1}$. Its distance to all the other frequencies has a positive uniform lower bound $g$. Indeed the second distinct positive ordinate bounds the gap at each end, uniformly on the compact shift interval. Also $b_{-\gamma_1}b_{\gamma_1}|\beta_*-1|$ has a positive uniform minimum $m$.

For any $N\ge1$ and length $l$, a geometric sum gives
$$
 \left|\frac1l\sum_{j=N}^{N+l-1}D_j(t)\overline{\beta_*}^j
        - b_{-\gamma_1}b_{\gamma_1}(\beta_*-1)\right|
 \le \frac{4M^2}{lg}.
$$
Choose a fixed $l$ large enough that this error and $M^2/l$ are each at most $m/4$. The mean absolute increment is at least $3m/4$. The signed mean has absolute value at most $M^2/l$ by telescoping. Thus each of the positive and negative parts has mean at least $m/4$. This proves both signed margins on every such constant-shift block, uniformly in its location.

Among any $2l+1$ sufficiently late consecutive indices there are $l$ consecutive nonsquares within one interval of constant shift. Indeed distinct squares eventually have spacing larger than $2l+1$. On those indices $a_{j+1}-a_j=D_j(t_j)$. This proves the claimed bounded gaps for both versions, and completes (1).

## 4. A formulation from the Euler product alone at the evaluation points

The individual steps in (1) can be computed without any zero list. At $s=3/2+it$ and for positive integer $k$ put
$$
 E_k(s)=\frac1{(s-1)^{k+1}}
 -\sum_{\ell\ge1}\frac1{(s+2\ell)^{k+1}}
 -\frac1{k!}\sum_{m\ge2}\frac{\Lambda(m)(\log m)^k}{m^s}.
$$
These series converge absolutely at every evaluation point. Differentiating the gamma factor cancels the $s^{-k-1}$ term from the prefactor of $\xi$, and gives $H^{(k)}(s)/k!=(-1)^k E_k(s)$. Expansion at $s+2z/(1-z)$ now gives
$$
 h_n(t)=\sum_{k=1}^n(-2)^k\binom{n-1}{k-1} E_k(3/2+it).             \tag{4}
$$
The power cancellation in (4) matters. The genus-one formula alone bounds each $E_k$ by $O(3^{-k})$ on $|t|\le1$, using $|\gamma-t|>3$ and summability. Taking absolute values in (4) then gives only $O((5/3)^n)$. This estimate is compatible with (3). The required descent remains a statement about joint cancellation across the orders of this particular arithmetic sequence.

## 5. Finite comparison

In the [64 tilted enclosures](../xi/xi.json) the 63 comparisons give **42 descents** at $1\le n\le27$ and $44\le n\le58$, with increases at all other indices. Every signed margin exceeds $10^{-6}$ in absolute value. For each of the real and imaginary integer intervals $[l,r]$ use the square bounds $[\max(0,l,-r)^2,\max(|l|,|r|)^2]$. Add the two lower bounds and the two upper bounds separately. Subtract the upper sum at the smaller squared magnitude from the lower sum at the larger. The 63 integer differences all exceed $10^{114}$ on the squared grid of denominator $10^{120}$. The comparison includes the changes of shift. [Theta](Theta.md) shows why even exact agreement to any fixed length cannot replace the infinitely many descents in (1).
