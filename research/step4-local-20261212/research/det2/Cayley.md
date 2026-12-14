# A single sequence of two-dimensional Weil tests

**Main spectral result.** At each positive integer $n$ we take one fixed function and one explicitly computed companion on a single aperture. We prove that the two diagonal values differ by exponentially little regardless of RH. The mixed pairing stays bounded under RH and diverges in modulus at **every sufficiently late index** if RH fails. Thus one cofinal bound on one sequence suffices. The construction uses a modulated power of a fixed Cayley transform. It does not involve the selected prime, geometric comparison, a growing list of trial vectors, a shift search or a second index.

The missing independent estimate is displayed in §1. A conditional equivalence does not supply that estimate.

## 1. Statement

Use the physical pairing $W$ and fixed real smooth pole-neutral $g$ of [Packet §§1–3](Packet.md), supported on $[0,7]$. For clarity, $g=(D^2-1/4)((e^{-10t}\mathbf 1_{[0,1]})^{*6}*p)$, where $p$ is the smooth density of the sum of independent uniforms on $[0,2^{-l}]$, $l\ge1$. Write $\tau_tg(u)=g(u-t)$, $Q(f)=W(f,f)$. Define a signed measure, a modulation, and a compact vector

$$
 \mu=-\delta_0+20 e^{-10t}\mathbf 1_{t\ge0}\,dt,\qquad
 b_n=n^{-1/4},\qquad
 v_n=\int_{[0,10n]}e^{-ib_nt}\tau_tg\,d\mu^{*n}(t).
$$

The two vectors are on $[0,7+10n]$. Only the **final** power is cut off. Put

$$
 Z_n=W(v_n,g),\qquad D_n=Q(g)Q(v_n)-|Z_n|^2,\qquad
 \rho_*= \sup_w \log\left|\frac{10+w}{10-w}\right| ,
$$

where $w$ ranges over the distinct nontrivial zeta zeros centered by subtracting $1/2$. Negation symmetry gives $\rho_*\ge0$. The following conclusions hold on the canonical form.

$$
 \begin{aligned}
 Q(v_n)&=Q(g)+O((16e^{-10})^n),\\
 \lim_{n\to\infty}\frac{\log(1+|Z_n|)}n
 &=\lim_{n\to\infty}\frac{\log(1+[-D_n]_+)}{2n}=\rho_* .
 \end{aligned} \tag{1}
$$

If $\rho_*>0$ then $|Z_n|\to\infty$ and $D_n\to-\infty$. If $\rho_*=0$ every $D_n$ is nonnegative. Hence either one of the following estimates would settle RH.

$$
 \boxed{ \forall N\ \exists n\ge N\quad |Z_n|\le 1 }
 \qquad\text{or}\qquad
 \boxed{ \forall N\ \exists n\ge N\quad D_n\ge -1 . } \tag{2}
$$

Equivalently it suffices to prove $\liminf n^{-1}\log(1+|Z_n|)=0$. This route is independent of the slope index of the sine-power determinant. The result is a statement on the canonical compact-test form. A transfer to a specific finite matrix family would require its own realization and error proof.

## 2. Physical realization

Let $q(z)=(10+z)/(10-z)$. Direct integration gives $\int e^{zt}d\mu(t)=q(z)$ for $\Re z<10$. For $n\ge1$ there is an explicit single polynomial formula

$$
 d\mu^{*n}=(-1)^n\delta_0+
   (-1)^{n-1}20 e^{-10t}
     \left[\sum_{k=0}^{n-1}\binom n{k+1}\frac{(-20t)^k}{k!}\right]\mathbf1_{t\ge0}\,dt .
$$

Indeed select $k+1$ density factors and use the convolution power of an exponential. The bracket is the associated Laguerre polynomial $L_{n-1}^{(1)}(20t)$. This specifies the vector by one integral, with no zeros in its definition. A direct floating-point expansion at large $n$ can be ill-conditioned.

Each vector is smooth by differentiation on $g$ and is neutral at both poles because translation preserves each zero of its transform. Before cutoff the Fourier multiplier acting on $g$ is $q(-i(\xi+b_n))^n$, of modulus one. Thus by Plancherel it preserves every Sobolev norm. The omitted variation, even with exponential weight, satisfies

$$
 \int_{(10n,\infty)}e^{t/2}|d\mu^{*n}(t)|
 \le e^{-10n}\left(1+\frac{20}{10-3/2}\right)^n
 \le (4e^{-10})^n . \tag{3}
$$

Here variation of a convolution is dominated by convolution of the variations. The integral triangle inequality bounds the cut error by (3) times the norm of $g$, also for each fixed derivative. No infinite-support vector needs to be admitted to the canonical form.

## 3. Exact reciprocal cancellation on the diagonal

Write $K_n(z)=\int_{[0,10n]} e^{zt}d\mu^{*n}(t)$. Uniformly for $|\Re z|\le1/2$,

$$
 |K_n(z)-q(z)^n|\le(4e^{-10})^n,\qquad
 \max(|K_n(z)|,|q(z)|^n)\le 4^n .
$$

Use $G=F_g$, $c_w=m_w G(w)G(-w)$, $S_c=\sum_w |c_w|<.001$ from Packet (3). Every off-line $c_w$ is nonzero. The sign of the modulation follows from the real measure and the convention that $W$ is linear in its first argument. In detail $F_{v_n}(w)=G(w)K_n(-w-ib_n)$. Reindexing by $w\mapsto-w$ gives

$$
 Z_n=\sum_w c_w K_n(w-ib_n),\qquad
 Q(v_n)=\sum_w c_w K_n(w-ib_n)K_n(-w+ib_n).
$$

Since $q(z)q(-z)=1$ exactly,

$$
 |Q(v_n)-Q(g)|\le 2 S_c(16e^{-10})^n,\qquad
 \left|Z_n-\sum_w c_w q(w-ib_n)^n\right|\le S_c(4e^{-10})^n. \tag{4}
$$

Under RH the full terms in the second sum have modulus $|c_w|$, so $|Z_n|<.002$. Also $W$ is then a positive Gram sum on every finite family. This last assertion is used only for the forward implication from RH.

## 4. Why the mixed term has an ordinary limit in exponential rate

Write $w=\delta+i\gamma$. Then

$$
 \log|q(w-ib)|=
 \operatorname{arctanh}\left(\frac{20\delta}{100+\delta^2+(\gamma-b)^2}\right).
$$

The quantity is positive exactly when $\delta>0$. It tends to zero as $|\gamma|\to\infty$, uniformly in $0\le b\le1$. If there is a right site, the strictly positive maximum at $b=0$ is therefore attained by a nonempty **finite** set of sites. This remains true when the largest real part of the original spectrum is unattained. There is a uniform positive gap to the other sites for all sufficiently small $b$, by finiteness on bounded height intervals and uniform tail decay.

On the finite tied set compare sites $p$ and $w$ by crossing the positive denominators inside the increasing function $\operatorname{arctanh}$. Up to a common factor their difference in order is the sign of

$$
 \delta_p(100+\delta_w^2+(\gamma_w-b)^2)
 -\delta_w(100+\delta_p^2+(\gamma_p-b)^2). \tag{5}
$$

This polynomial is not identically zero for distinct tied sites. Its quadratic coefficient would force $\delta_p=\delta_w>0$ and its linear coefficient would then force equal ordinates. Each pair thus has a fixed order for all sufficiently small positive $b$, and each gap in log modulus is at least a constant times $b^2$ there. This uses bounded denominators on the finite set and derivative of $\operatorname{arctanh}$ at least one. Let $p$ be the resulting unique winner. Including the untied sites only changes the positive constant. When there is one maximizing site the fixed gap alone suffices.

With $b=b_n$ and $nb_n^2=\sqrt n$, the sum of the moduli of all competing terms is at most

$$
 S_c |q(p-ib_n)|^n e^{-c\sqrt n}
$$

for some $c>0$ and every sufficiently large $n$. As $c_p\ne0$, (4) now gives

$$
 Z_n=c_p q(p-ib_n)^n (1+o(1)),\qquad
 D_n=-|c_p|^2 |q(p-ib_n)|^{2n}(1+o(1)).
$$

This proves (1)–(2) without assuming a zero gap for the original real parts, ordinate independence, or simplicity. If the modulation were omitted, tied conjugate terms could cancel. The drift is used only to order their moduli.

## 5. A finite initial range and the actual gap

As an additional calculation **with a verified height input**, let $H=3\cdot10^{12}$. [Platt–Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) puts every site up to this height on the line. For higher sites and $0\le b\le1$,

$$
 \log|q(w-ib)| \le\operatorname{arctanh}(10/(H-1)^2)<1.12\cdot10^{-24}.
$$

Equation (3) of Packet bounds their total coefficient mass by $4\cdot.11/H^6$. Consequently throughout $1\le n\le 10^{26}$ the full high part is bounded by $.44e^{112}/H^6<10^{-20}$. The low part costs less than $.001$ and the truncation less than $.001(4e^{-10})^n$. Thus $|Z_n|<.002$ and $D_n>-1$ throughout that finite range. This is a uniform inequality, not an enumeration of indices. It uses no new local zero-free estimate.

We can take the same conclusion through $n=10^{27}$ by keeping only the first 40 dyadic factors of $G$. For the $l$-th factor use
$$
 \left|\frac{1-e^{-2^{-l}w}}{2^{-l}w}\right|
 \le 2^{l+1}|w|^{-1}e^{2^{-l}\max(0,-\Re w)} .
$$
For the remaining factors bound the transforms by their support lengths in the exponent, as before. In the product for $c_w$ the extra power of two is $2^{2\sum_{l=1}^{40}(l+1)}=2^{1720}$. Hence the high part costs at most
$$
 \frac{.44\,2^{1720}e^{1120}}{H^{86}}<10^{-60}.
$$
The mixed pairing is still below $.002$ in modulus and the determinant exceeds $-1$. Neither finite range uses the auxiliary Edge272 region. The integer checks use $e<2.72$.

The proof of (1) is spectral and needs no verified height. The last finite bound by itself is insufficient for (2). The ordinary norm control in §2 and the diagonal control in §3 cannot justify Cauchy–Schwarz for an indefinite pairing. For instance the Hermitian matrix with diagonal $(1,1)$ and off-diagonal $R>1$ has determinant $1-R^2$. More specifically, a comparison spectrum consisting of line sites and a single off-line quartet has the same reciprocal cancellation but exponentially growing mixed pairing by §4. Any proof of (2) requires a further property of the actual form. Nothing in this argument gives the unbounded-index bound.
