# A signed comb on the actual Cayley vectors

**Result.** Inserting the normalized endpoint comb at its original phase suppresses every possible high off-line contribution. A rotation repairs detection. The required upper may then fail at a vanishing fraction of phases along a cofinal set of periods and still imply RH. This is a new application of the polynomial, separate from the periodic Poisson lift. It supplies the location of the unresolved upper, without proving it.

## 1. Physical test

Use the endpoint product from the Encabulator study's Fourier chapter, with $m=2^l$, $l\ge2$, $N=m^2=4h$, $c_r=\cos(\pi r/(2h))$. Mathematically the product works at all these periods. The pinned Encabulator implementation only accepts $m=4,8$. Set

$$
 B_h(z)=z^h\prod_{r=0}^{h-1}\frac{z^2-2c_r z+1}{2+2c_r}
        =\sum_{k=h}^{3h}a_k z^k.
$$

Here $h$ is even. The signs alternate, $B_h(-1)=\sum|a_k|=1$, and $|a_{2h+j}|=|a_{2h-j}|$. There is no assumption of positivity for the Weil form.

Use $g,W,\mu$ in [Cayley](../research/det2/Cayley.md), with $W$ linear in its first argument. Remove the drift for this application. Put
$$
 u_k=\int_{[0,10k]}\tau_s g\,d\mu^{*k}(s),\qquad
 f_{h,\theta}=\sum_{k=h}^{3h}a_k e^{ik\theta}u_k,\qquad
 T_h(\theta)=W(f_{h,\theta},g).
$$
All vectors are smooth and pole-neutral on $[0,30h+7]$. The Sobolev norm of $f_{h,\theta}$ in each fixed order is at most $(1+\epsilon^h)$ times that of $g$, $\epsilon=4e^{-10}$, by Cayley §2. For distinct centered zeta sites $w=\rho-1/2$, put $q(w)=(10+w)/(10-w)$ and $C_w=m_w G(w)G(-w)$ with $G$ the bilateral Laplace transform of $g$. Cayley §§2–3 give
$$
 T_h(\theta)=\sum_w C_w B_h(e^{i\theta}q(w))+E,
 \qquad |E|\le S\epsilon^h,\qquad S=\sum_w|C_w|<.001. \tag{1}
$$
Off-line $C_w$ are nonzero. All $W(u_k,g)$ are real by conjugation symmetry, so $|T_h(-\theta)|=|T_h(\theta)|$. The construction treats the finite weights as coefficients of consecutive powers of a physical operator. It does not identify a finite DFT eigenvector with a nonnegative vector for the Weil form.

## 2. A narrow band of possible amplification

Take principal angles in $(-\pi,\pi]$. Under [Platt–Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) every site through $H=3\cdot10^{12}$ lies on the line. All sites with $\Re w\le0$ have $|q(w)|\le1$ and their polynomial modulus is at most one by the coefficient normalization.

For $w=\delta+i\gamma$ with $0<\delta\le1/2$, $t=|\gamma|\ge100$, the following sharper local statement needs no verified-height assumption.
$$
 |B_h(e^{i\theta}q(w))|>1
 \quad\Longrightarrow\quad
 \theta\gamma>0,\qquad 9<t|\theta|<31. \tag{2}
$$

To see this write $q=-R e^{i\eta}$, $u=\log R$. Directly,
$$
 0<u=\operatorname{arctanh}\frac{20\delta}{100+|w|^2}\le11/t^2,\qquad
 \eta=-\operatorname{sgn}(\gamma)\arctan\frac{20t}{|w|^2-100},
 \qquad 19/t\le|\eta|\le21/t .
$$
Use $\arctan x\ge x-x^3/3$ and $\operatorname{arctanh}x\le x/(1-x^2)$ in these ranges. Let $\alpha$ be the principal representative of $\theta+\eta$. Factoring $R$ out of each quadratic gives
$$
 \frac1h\log|B_h(e^{i\theta}q)|
 = 2u+\frac1h\sum_{r=0}^{h-1}
   \log\frac{|c_r+\cosh(u+i\alpha)|}{1+c_r}. \tag{3}
$$
If $|\alpha|\le1$, then $a=c_r+\cosh u\cos\alpha\ge1/2$. Apply $|a+ib|\le a+b^2/(2a)$ with $b=\sinh u\sin\alpha$, $\cosh u\le1+u^2$ and $\sinh u\le2u$. Each logarithm is at most $-(1-\cos\alpha)/2+5u^2$. If $|\alpha|\ge10/t$ as well, then $1-\cos\alpha\ge11\alpha^2/24$ makes (3) at most
$$
 (22-1100/48)t^{-2}+605t^{-4}<0 .
$$
If $|\alpha|\ge1$, the first half of the quadratics have $c_r\ge1/2$. Thus $|c_r+\cos\alpha|/(1+c_r)\le1-(1-\cos\alpha)/3\le1-11/72$ on that half. Replacing $\cos\alpha$ by $\cosh(u+i\alpha)$ costs at most $u^2+2u\le3u$. On the other half use $1+3u$. The right side of (3) is at most $5u-11/144<0$. These inequalities force $|\alpha|<10/t$ for amplification, hence (2), since $|\eta|\le21/t$ prevents wrapping near zero.

Consequently $|T_h(0)|<.002$ for **every** $h$ in the family, even if a high off-line quartet exists. The same holds for $|\theta|\ge31/H$. An unrotated comb bound therefore supplies no missing Step 4 estimate via this substitution. For a fixed $0<\theta<31/H$, only positive ordinates in $(9/\theta,31/\theta)$ can amplify. At the two supported periods every nonzero grid angle is already outside the band.

The asymptotic shape of (2) is explicit. Put $\theta=x/\gamma$ with $x$ bounded and $t\to\infty$. Uniformly for $0\le\delta\le1/2$,
$$
 \frac1h\log |B_h(e^{i\theta}q)|
 =\frac{40\delta-(x-20)^2/\pi}{t^2}
  +O_x\left(t^{-4}+\frac{1}{ht^2}\right).
$$
Indeed $u=20\delta/t^2+O(t^{-4})$, $\eta=-20/\gamma+O(t^{-3})$, and each logarithm in (3) is $-\alpha^2/(2(1+c_r))+O_x(t^{-4})$. The average of $(1+c_r)^{-1}$ is $2/\pi+O(1/h)$ by integrating $(1+\cos y)^{-1}$ from zero to $\pi/2$ and using monotonicity.

## 3. A cofinal criterion robust to deleted phases

Let $\theta_j=2\pi j/N$ in the principal convention for $0\le j<N$. Under the verified-height input just for the restricted angular range, RH is equivalent to
$$
 \boxed{\displaystyle
 \liminf_{l\to\infty}\frac1N
 \#\{j:0<\theta_j<31/H,\quad |T_h(\theta_j)|>1\}=0 .} \tag{4}
$$
With the full circle in place of the narrow band this equivalence needs no verified height. The denominator in (4) can equivalently count only grid points strictly inside the band once the band has points, since that count divided by $N$ tends to $31/(2\pi H)>0$.

Under RH (1) bounds all samples by $.002$. If there is a right site choose $p$ with maximal $R=|q(p)|>1$. Such a maximum exists because $|q|$ tends uniformly to one as $|\gamma|\to\infty$, and any bounded height interval has only finitely many sites. There are finitely many tied maxima and all nontied radii are at most some $1<R'<R$. In the restricted-band argument choose $\Im p>0$ by symmetry. Align $e^{i\theta_*}q(p)=-R$ so $\theta_*=-\eta_p$, in the open band by §2. Then
$$
 M_h=B_h(-R)=\sum_k |a_k|R^k\ge R^{2h}
$$
by symmetry and the arithmetic-geometric mean inequality. The nontied sites have modulus at most $(R'/R)^h M_h$ by $k\ge h$. Each other tied site has a different angle since $q$ is injective. For $c\in[1/2,1]$ and angle $\alpha$ bounded away from zero modulo $2\pi$,
$$
 \frac{|1+2cRe^{i\alpha}+R^2e^{2i\alpha}|}{1+2cR+R^2}<1
$$
uniformly by compactness and strict triangle inequality. Hence on a sufficiently small fixed arc about $\theta_*$ every tied competitor is suppressed by an exponential factor using the first half of the quadratics and the trivial bound on the others. Thus all competitors cost at most $S e^{-bh}M_h$ for some $b>0$. Shrinking the arc if needed, continuity of the same ratio uniformly over $c\in[0,1]$ at angle zero ensures the winning polynomial has modulus at least $e^{-dh}M_h$, with $0<d<\min(b,\log R)$. Equation (1) and $C_p\ne0$ give $|T_h(\theta)|>1$ throughout that fixed open arc at every sufficiently large period. The arc contains a positive limiting fraction of the grid. This disproves (4) if RH fails, even after deleting $o(N)$ arbitrary samples at each period. No uniform arc width independent of a hypothetical quartet is asserted.

## 4. A limitation of the aggregate control

Exact finite Parseval gives
$$
 \frac1N\sum_{j=0}^{N-1}|T_h(\theta_j)|^2
  =\sum_{k=h}^{3h}|a_k|^2 |W(u_k,g)|^2,
$$
since the support length is less than $N$. The angular average has removed cross terms but still contains the unknown unmodulated mixed pairings. Bounding the average subexponentially along any cofinal family of periods would suffice by the exponential version of §3. No such bound follows from the gap or from finite DFT self-duality. This calculation concerns the literal Cayley construction, not a proof of impossibility for every use of signed combs.

## 5. One supported seed suffices

The criterion does not require the verifier to accept larger Fourier periods. Fix **only $m=4$**. For integers $L\ge1$ use the ordinary polynomial power
$$
 A_L(z)=B_4(z)^L=\sum_{k=4L}^{12L} b_{L,k} z^k,\qquad
 V_L(\theta)=\sum_k b_{L,k} e^{ik\theta} W(u_k,g).
$$
Read the 116-byte unnormalized witness and divide its weights by its polynomial value at $-1$. Generate $b_{L,k}$ by repeated linear convolution of those normalized weights, with no cyclic reduction. The powers and rotations are used in a new spectral test. There is no claim of a DFT eigenrelation for the new coefficient lists.

For $\vartheta_j=2\pi j/(16L)$ on the principal branch, (4) becomes
$$
 \boxed{\displaystyle
 \mathrm{RH}\iff\liminf_{L\to\infty}
 \frac1{16L}\#\{0\le j<16L:0<\vartheta_j<31/H,\ |V_L(\vartheta_j)|>1\}=0.}
$$
Indeed $A_L$ has the form of §1 with effective $h=4L$ and the four cosine parameters repeated $L$ times. Half or more of these parameters are at least $1/2$. This is all that §§2–4 use except for the asymptotic expansion following (2). For that expansion replace $1/\pi$ by $\tfrac18\sum_{r=0}^3(1+\cos(\pi r/8))^{-1}$. The Riemann-sum error then vanishes. The grid grows solely to resolve the rotating phase. The missing assertion concerns unbounded convolution powers.

For finite checks run `python3 check_comb.py comb_results.json` with the accompanying JSON, Python 3.12 and mpmath 1.3. The 449 checks include cyclotomic verification of both seed polynomials and every DFT row, the degree and support cases, rational guards in §2 and synthetic tests of the transfer and Parseval identity. The unbounded conclusion has no finite replay.
