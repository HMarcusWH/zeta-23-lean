# Mass and degree on the selected CM tower

**S3 · B045.02 and B031.05–06 · arithmetic calculation**

The two estimates required in the [row calculation](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/Setup.lean#L309-L326) have different precision requirements. An exponential margin is available for the band and energy inequalities. The packet comparison needs a relative error smaller than $b^{-9}$. I give an exact formula for the latter ratio and prove the mass input directly via special unitary groups. In particular there is no need to assume that the real subfield is unramified over $\mathbb Q$ at 2.

Throughout, the actual definitions of the compact source at PR 333 are those adapted from Alpöge / Claude / Anthropic. The new argument uses the classical Tamagawa number theorem and explicitly stated representation data. No arithmetic upper, occupancy assertion, family of selected rows, or RH statement is used.

## 1. Consecutive masses without an absolute normalization of the torus

Let $E/F$ be a CM extension, $[F:\mathbb Q]=f$, unramified at every finite prime **relatively**, and let $\chi$ be the corresponding quadratic character of $F$. Put $d_E=\mathrm{rd}(E)=|\mathrm{disc}(F)|^{1/f}$. For the genus of the positive definite standard lattice $\mathcal O_E^j$ use
$$
 M_j=\sum_{[L]}|\mathrm{Aut}(L)|^{-1}.
$$
This is exactly [mass in SpaceDefs](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Lib/Adelic/Unitary/SpaceDefs.lean#L315-L322). For $j\ge1$ I obtain
$$
 \frac{M_{j+1}}{M_j}
 =\left(d_E^{j+1/2}\frac{j!}{(2\pi)^{j+1}}\right)^f L_F(j+1,\chi^{j+1}).
 \tag{1}
$$
The $L$-function includes all finite places, with $\chi^{2a}=1$.

**Applicability.** The field of the datum contains a primitive third and a primitive fourth root of unity. At a finite prime of residue characteristic different from 3, conjugation acts nontrivially on the reduction of the third root. At 3 use the fourth root. Thus conjugation is never in relative inertia. The relative discriminant is the unit ideal, proving the root discriminant identity above. This argument also applies under the source's primitive-root hypothesis in StablyUnram.

**Proof of (1).** Work over $\mathbb Q$ by restriction of scalars. At rank $j$ the unitary group splits as a semidirect product of $S_j=\mathrm{Res}_{F/\mathbb Q}\mathrm{SU}_j$ with the norm-one torus $T$, by the section $z\mapsto\mathrm{diag}(z,1,\ldots,1)$. This splitting respects the rational groups and the compact subgroups stabilizing the standard lattice. Conjugation by the section preserves Haar measure on $S_j$. Indeed its determinant on the Lie algebra is one, as seen after splitting on the traceless matrices. Choose a Haar measure on $T(\mathbb A)$ once, including at the infinite places. Integrating over the rational quotient first in the special unitary fiber gives the product of the two quotient volumes. Explicitly one first moves the torus coordinate to a measurable fundamental domain, then reduces the fiber by $S_j(\mathbb Q)$. The action on a change of representatives preserves that fiber measure. At each double coset, quotient volume divided by the measure of the full compact subgroup contributes the reciprocal of the rational stabilizer order. Consequently $M_j/M_1$ is the quotient volume for $S_j$ divided by the measure of its compact subgroup at all places.

For $j\ge2$ the [Weil conjecture on Tamagawa numbers, Theorem 1](https://toanqpham.github.io/Tamagawa.pdf#page=5) gives quotient volume 1 for the Tamagawa measure. The group is connected semisimple simply connected, as can be checked over an algebraic closure, where it is a product of special linear groups. The rank-one special group is trivial. On the restriction to $\mathbb Q$ choose the rational invariant differential form normalized at the identity by an integral $\mathbb Z$-basis of the trace-zero skew-Hermitian lattice. This gives the Tamagawa measure with the ordinary real and $\mathbb Z_p$-normalized coordinate measures. There is no convergence factor for characters of this semisimple group.

**Finite factors.** Write $q_v$ for the residue field size. The group is smooth over $\mathcal O_{F_v}$, since after the finite étale splitting of the quadratic algebra it becomes $\mathrm{SL}_j$. This also works above 2. Modulo a uniformizer, the group is special linear or special unitary. Its order divided by $q_v^{j^2-1}$ is
$$
 \prod_{i=2}^{j}(1-\chi(v)^i q_v^{-i}).
$$
For the split case count ordered independent vectors and divide by $q_v-1$. In the inert case the number of norm-one vectors in dimension $h$ is $q_v^{h-1}(q_v^h-(-1)^h)$. Indeed averaging additive characters of the norm equation gives a term $q_v^{2h}$ from the trivial character and $-(-q_v)^h$ from the others before division by $q_v$, using the size $q_v+1$ of each nonzero norm fiber. Choose orthonormal vectors successively and divide by $q_v+1$ for the determinant. Smooth reduction gives $q_v^{j^2-1}$ lifts at each extra digit. In particular reducing modulo $p$ instead of a uniformizer contributes precisely the extra digits of the absolute ramification degree. Dividing by the coordinate factor $p^{f(j^2-1)}$ leaves the displayed product over $v\mid p$. Globally the finite volume is $\prod_{i=2}^{j}L_F(i,\chi^i)^{-1}$.

**Real factor.** On the full skew-Hermitian Lie algebra use the positive trace metric $-\mathrm{tr}(XY)$ at real places. Use the quotient of its volume density by the corresponding rank-one density along the trace map to measure the trace-zero algebra. This quotient convention avoids an erroneous $\sqrt j$ factor. The full integral skew-Hermitian lattice is self-dual for the relative bilinear form at all finite places. On diagonal entries the trace-zero line of the quadratic algebra has a unit generator, obtained as $z-\bar z$ for a residue generator in the inert case and $(1,-1)$ in the split case. On each off-diagonal pair the pairing is the unimodular étale trace pairing with conjugation. This proves self-duality even at dyadic primes. The trace map onto the diagonal line is split integrally. Taking $\mathbb Q$-traces multiplies the full lattice determinant by $|\mathrm{disc}(F)|^{j^2}$ and the rank-one determinant by $|\mathrm{disc}(F)|$, by the inverse different formula for the trace dual. The trace-zero lattice has covolume $|\mathrm{disc}(F)|^{(j^2-1)/2}$ for the quotient density. Thus the rational differential contributes its reciprocal.

For one real place the full compact group's metric volume is
$$
 V_j=\prod_{i=1}^{j}\frac{(2\pi)^i}{(i-1)!}.
$$
Indeed, the projection to the first column has fiber $U(j-1)$. In the horizontal tangent space the diagonal imaginary direction keeps its length and each of the $2(j-1)$ off-diagonal real directions has length $\sqrt2$ times the sphere length. Hence the volume ratio is $2^{j-1}$ times the area $2\pi^j/(j-1)!$. The quotient density gives the special group volume $V_j/V_1$. Combining the places,
$$
 M_j/M_1=|\mathrm{disc}(F)|^{(j^2-1)/2}(V_1/V_j)^f
              \prod_{i=2}^j L_F(i,\chi^i).
$$
Taking ratios proves (1). In particular this argument never needs a formula for the class number of $T$.

**Source error budget.** For $s\ge2$ absolute Euler products give $|\log L_F(s,\chi^s)|\le f\log\zeta(s)\le f2^{-s}(1+2/(s-1))$ for integral $s$. Thus $8f\le 2^u$ and $j\ge4u+12$ give error $\le2/2^u$ in the logarithm in [MassRatio](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Lib/SiegelWeil/Mass/MassRatio.lean). This proves the numerical mass statement with a different classical input. The formula in [Terakado–Yu §2.3](https://arxiv.org/pdf/2210.04054#page=9) has an absolute dyadic hypothesis in §2.3.1. I have not invoked it for this tower.

## 2. The exact packet ratio

Use $n=\varrho+1=m/2$, $h=m-1=2\varrho+1$, $r=k+h$, $u=\varrho(2k+2\varrho+1)$, $d=\varrho(k+\varrho)$ and $V=(2/d_E)^f$. Here $d$ is a dimension exponent, separate from the conductor. Write $H_0$ for the size of the reduced middle group, $H$ for the number of Bessel coordinates, $B$ for the image of the Bessel subgroup, $A$ for the number of column classes and $C=AH$.

Under the actual level identifications in [FillingAdmissible](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/FillingAdmissible.lean#L19-L46), one gets
$$
 |B|=H_0 g^{fu},\qquad A=H_0(N^k-1)^f M_k.
$$
For the first identity split off the middle group. Above each of the two completely split primes the unipotent radical is upper block unitriangular with $2\varrho$ singletons and a middle block of size $k+1$. The number of free coordinates is $(r^2-(k+1)^2-2\varrho)/2=u$. Reduction is onto in the lattice basis. For the second, the middle level at each selected place above $N$ stabilizes a nonzero covector, so the index is $N^k-1$ by transitivity. At the two other primes the extra index is the order $H_0$ of the image. Away from the indicated places the full integral level remains. Refining a level multiplies mass by the index by orbit-stabilizer. At principal level every class stabilizer is trivial since it is finite by definiteness and belongs locally to a first congruence kernel at an odd completely split prime. That kernel is torsion-free by binomial expansion or the matrix logarithm. This converts mass to the actual count. The local identifications of the asserted level subgroups are part of the input here.

Let $\nu$ be the unipotent covolume, $F_*$ the frame scale product, $o$ the open cell constant, $d_\infty$ the Bessel degree and $\mathcal P$ the packet constant in Setup. Substitution of those definitions gives
$$
 \nu F_*=(g^u/N^k)^f V^{-d}|\mathrm{disc}(E)|^{\varrho/4},\quad
 \mathcal P=H_0 g^{2uf} A
       \left(\frac{\pi^k}{(k-1)!N^k}\right)^f |\mathrm{disc}(E)|^{1/4}V^k .
$$
Set $D_0=C^2/(d_\infty M_r)$ and $D_1=|B|C$. Then
$$
 \boxed{\quad\frac{\mathcal P V^n}
  {D_0 d_\infty o^f(\nu F_*/H)^2}
  = (1-N^{-k})^{-f}\prod_{i=k+1}^{r}L_F(i,\chi^i).\quad}
 \tag{2}
$$
To verify this, cancel $H_0,g,H$ and use $\pi^k/((k-1)!o)=\mathrm{volU}(r)/(2\,\mathrm{volU}(k))$, where the **source** volume is $\mathrm{volU}(j)=\prod_{i=1}^j 2\pi^i/(i-1)!$. It differs from $V_j$ in §1. With $P=h(k+n)=\sum_{i=k+1}^r i$ one has $k+n+2d=P-2\varrho$. The remaining powers per infinite place outside $M_r/M_k$ are $(2\pi)^P d_E^{-P+h/2}/\prod_{i=k+1}^r(i-1)!$. Now apply (1).

The absolute logarithm of the right side is at most $2fN^{-k}+3f2^{-k}$. On the rebase $\log b=(10^6\log x)^{12}$ this is $o(b^{-A_0})$ for **every** fixed $A_0>0$, since $k\asymp x^5$, $f=x^{11+o(1)}$. This proves the required packet inequality on those data with ample room and also gives its reverse to the same precision. The argument applies whenever $\log b=o(k)$ and $\log f=o(k)$.

## 3. Band and energy margins on the actual rebase

Let $\ell=\log b$, $W$ the mean nominal logarithm, $L_g=\log(g d_E/(2\pi))$. Write the chosen level as
$$
 \log N=mW+hL_g-\tfrac{15}{2}\ell+\lambda,\qquad 0\le\lambda\le\sqrt\ell.
$$
The source weights at index $j$ are the nominal weight rounded upward to a multiple of $N_1$, plus $(2j+1)r^8$. On this rebase $W=(1+o(1))\ell$ uniformly, since $\log x_1\le(10^6\log x)^2=o(\ell)$, $N_1=x^{11+o(1)}$ and $a=xb+O(N_1)$. In the Weyl product the first $k-1$ coordinates are consecutive. For $k-1\le l<r$ the lower coordinates are $r^8-w_{l+2-k}$. Each difference from the first $k-1$ coordinates is at least the nominal weight, because the index $l+2-k$ is at least one and $2r^8>k$. The remaining differences are positive integers. All differences in the $l$-th column are at most the nominal weight times $\exp(1/x)$ eventually, since the total additive perturbation is $O(N_1+mr^8+k)$, a polynomial against $b^{1-o(1)}$. Thus for the degree given by the source Weyl product,
$$
 \frac{\log d_\infty}{f}=mkW-\sum_{j=k-1}^{r-1}\log(j!)+\delta,\qquad
 -mW\le\delta\le m h W+mr/x .
 \tag{3}
$$
This derives the size inequality from the exact representation formula. It does not derive that representation formula for the automorphic realization.

Since $\prod_v|\kappa_v|=(g d_E/(2\pi))^f$, the logarithm per place of
$$
 d_\infty \prod_v \mathrm{bandConst}\,
       \left(\frac{|\kappa_v|^h}{gN}\right)^{k-n^7}
$$
is at most
$$
 -k(\log g-7.5\ell+\lambda)+\delta+n^7(mW+\log g-7.5\ell+\lambda).
$$
Indeed $\log\mathrm{bandConst}\le\sum_{j=k}^{r-1}\log j!$ by the source sphere volumes. The last two error terms are $o(k\ell)$, since $m=O(\sqrt x)$, $n^7m=O(x^4)$ and $k\asymp x^5$. Thus the source coefficient $7$ can be replaced by **12** eventually, using $g\ge b^{20}$.

Finally (1)–(3) give the identity
$$
\begin{aligned}
 f^{-1}\log(D_0/D_1)={}& k(\log g-7.5\ell+\lambda)-\varrho h\log g\\
 &+(h/2-hn)\log d_E+hn\log(2\pi)\\
 &+f^{-1}\log H+\log((k-1)!)-\delta\\
 &+\log(1-N^{-k})-f^{-1}\sum_{i=k+1}^{r}\log L_F(i,\chi^i).
\end{aligned}
$$
Under the one-row identification at the tops, $H=\binom{k+a-1}{k-1}^{f/\varphi(N_0)}$, because the other symmetric powers are of order zero. The elementary bounds $(a/(k-1))^{k-1}\le\binom{k+a-1}{k-1}\le(k+a)^{k-1}$ give
$$
 \frac{\log(D_0/D_1)}{kf\ell}=
 \frac{\log g}{\ell}-\frac{15}2+\frac1{\varphi(N_0)}+o(1).
 \tag{4}
$$
Here $\log d_E=O(\log x)$ follows from the cyclotomic conductor and $\log k=o(\ell)$. For the two inequalities only $1\le H\le(k+a)^{kf}$ is needed. Even with that coarse bound the normalized exponent lies between $\log g/\ell-7.5-o(1)$ and $\log g/\ell-6.5+o(1)$. Therefore with $\tau=b^{kf/4}$, $\Delta=2\tau^2(b/g)^{kf}$, one has $\tau^{44}D_1\le D_0$ and $\tau^{18}\Delta D_0\le D_1$ eventually.

**Scope.** The mass statement is a paper proof using a standard theorem. The packet identity and remaining estimates identify precisely which local level and degree normalizations they need. The mass argument does not imply the attachment, unfolding or theta-kernel identities and is not a new Lean replay.
