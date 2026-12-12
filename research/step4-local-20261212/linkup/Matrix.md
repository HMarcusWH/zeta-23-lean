# Two exact corners and the bridge from the ramp to the middle entry

## 1. Removing the sign search on the actual input

Use the symmetric interval box from the Encabulator study, with midpoint $M$ and nonnegative radius matrix $R$. Write $S=\operatorname{diag}(1,-1,1,-1,\ldots,1)$, $A=SMS$, $N=A^{-1}$. Switching signs preserves both the spectrum and the set of allowable perturbations. Here is a sufficient certificate in any dimension. The symbol $>_{e}$ means strict entrywise comparison.

$$
 A\succ0,\qquad N>_e0,\qquad A-R\succ0,
 \qquad 2N>_e(A-R)^{-1}. \tag{1}
$$

Then the **exact** minimum and maximum of the smallest eigenvalue over the independent symmetric box are $\lambda_{\min}(A-R)$ and $\lambda_{\min}(A+R)$. Only these two corners need a spectral bracket.

Indeed $NR$ is nonnegative, so its spectral radius is an eigenvalue. It is similar to $A^{-1/2}RA^{-1/2}$, whose largest eigenvalue is below one by (1). Thus for every symmetric $|E|\le R$ the inverse series converges and
$$
 |(A+E)^{-1}-N|\le\sum_{k\ge1}(NR)^kN=(A-R)^{-1}-N<_e N.
$$
The path $A+tE$ stays nonsingular for $0\le t\le1$, hence positive definite. The inverse is strictly positive entrywise. Its largest eigenvalue has a positive eigenvector, giving a positive least eigenvector for $A+E$. Comparing the Rayleigh quotients on the positive least eigenvectors of $A+E$ and $A+R$ gives the lower and upper assertions respectively. Both endpoints are legal.

In the supplied $9\times9$ box at $L=49/4$, exact rational elimination verifies that every entry of $N$ is positive and
$$
 \max_{ij}\frac{((A-R)^{-1}-N)_{ij}}{N_{ij}}\le 2.594908\cdot10^{-18}.
$$
The independent two-corner calculation recovers both study brackets at spacing $10^{-70}$. The table gives the integer $m$ such that the endpoint is strictly between $m10^{-70}$ and $(m+1)10^{-70}$.

| Endpoint | $m$ |
|---|---|
| Minimum | 27742965823188060854166070061506580405850218 |
| Maximum | 27742965823188060997886161620235913677409733 |

Run `python3 -B check_matrix.py` with the supplied `box.json` in the same folder. It checks the input digest, sign assumptions and positive pivots at the lower endpoints, then eight positive pivots and a negative final pivot at each upper endpoint. The script uses neither the original eigenvector proposal nor the 256-corner verifier. It takes the source enclosures as supplied.

**Why the diagonal weights work.** For a proposed threshold $t$ let $B=A-tI\succ0$ and assume $B^{-1}\ge_e0$. Then robust strict positivity above $t$ is equivalent to $B-R\succ0$ and to the existence of positive weights $d$ with $B-\operatorname{diag}(Rd/d)\succ0$, using componentwise division. Necessity of the corner is immediate. If that corner passes, the same inverse series gives $d=(B-R)^{-1}\mathbf1>0$. Put $D=\operatorname{diag}(Rd/d)$. Then $B^{-1}Dd=d-B^{-1}\mathbf1<_e d$. The weighted maximum norm bounds the spectral radius of $B^{-1}D$ below one, giving $B-D\succ0$ by symmetric similarity. Finally $|x^TEx|\le|x|^TR|x|\le x^TDx$ by completing squares. This proves completeness under the sign assumption. For (1), $0\le t<\lambda_{\min}(A)$ gives $B^{-1}=\sum_{k\ge0}t^kN^{k+1}\ge_e0$. The construction gives rational weights for rational input and threshold. No fixed bit limit follows.

## 2. Which canonical family predicts these signs

The next statements concern the full physical Fourier compression $H(L,K)$ of the canonical Weil form with basis $L^{-1/2}e^{2\pi i k t/L}$ on $[0,L]$, $-K\le k\le K$. Use the canonical explicit formula including the pole channel. See the [fixed source profile](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/17da209ab139cbec3857474d0581d849d62e5606/companions/discovery/analysis/WEIL-SOURCE.md), [canonical decomposition](https://github.com/HMarcusWH/zeta-23-lean/blob/f6471f0e2027e2aaaca1315e0768826ee01e5840/Zeta23/CCM/CanonicalSourceChannels.lean) and [truncated-character kernels](https://github.com/HMarcusWH/zeta-23-lean/blob/f6471f0e2027e2aaaca1315e0768826ee01e5840/Zeta23/CCM/Kernel.lean). The finite profile accepts only one aperture and degree. Applying this argument in Lean requires the full source-to-zero identity for each chosen aperture. The kernel identity on paper follows by integrating the character correlations. The transforms decay as $O_L(1/|\Im w|)$ at fixed degree, so products sum absolutely. In the explicit formula one may smooth the compact correlations by an even approximate identity and pass to the limit by this bound, continuity at the prime events and the uniform Lipschitz bound in the regularized archimedean integral.

Under RH, writing $\omega_k=2\pi k/L$, the spectral identity gives
$$
 H_{kl}(L,K)=\sum_\gamma
 \frac{4m_\gamma\sin^2(\gamma L/2)}{L(\gamma-\omega_k)(\gamma-\omega_l)}. \tag{2}
$$
Take $\omega_K<4$, so all sites lie strictly outside the band by the elementary xi bound in the earlier Packet §3. Every ordered square minor is strictly positive. To see this, choose any ordered set of columns of the Cauchy kernel $1/(\gamma-\omega_k)$, indexed by distinct ordinates. Each same-size row minor has the same nonzero sign by the Cauchy determinant formula, since the sign of each denominator depends on its ordinate alone. Cauchy–Binet makes each minor of (2) a sum of nonnegative terms. There are arbitrarily many distinct nonzero-weight sites. Under RH the distinct ordinates have gaps tending to zero, as derived from Guinand–Weil in the earlier Aperture §2, while $\sin(\gamma L/2)=0$ only on a fixed lattice. Truncation then passage to the limit proves strictness. Cofactors give exactly the checkerboard sign for $H^{-1}$. This derivation assumes RH. It explains a sign pattern to test independently on a finite input.

For example, take $K=\lfloor L/4\rfloor$. On the canonical dictionary, **positive definiteness at arbitrarily late apertures of this single family is equivalent to RH**. The forward direction towards positive definiteness is (2). For the converse use the earlier two-vector sine-power theorem. If a right zero exists then at some sufficiently large fixed $j>4$ the Gram determinant on $g,D^2g$ is strictly negative for all sufficiently late $L$. Both vectors are in the band, since $\lceil L/j+L^{3/4}\rceil\le K$ eventually. Thus (1) on an enclosing rational box for arbitrarily late $L$ would suffice. Proving this remains open.

**Resolution cost.** Even before assuming RH the smallest eigenvalue is at most
$$
 0.11 L (\pi/2)^2 e^{L/2}(\pi/8)^{4K-2}\qquad(K=\lfloor L/4\rfloor\ge1). \tag{3}
$$
Take the unit vector proportional to $\sin^{2K}(\pi t/L)$. Its derivatives through order $2K-1$ vanish at the endpoints. Integrating its Laplace transform $2K$ times by parts and bounding the derivative norm by $(\pi/2)^{2K}$ gives a product bound $L e^{L/2}((\pi/2)/|w|)^{4K}$ for the two factors at each centered zero $w$. Use $|w|>4$ and $\sum m_w/|w|^2<0.11$ from Packet. The exponential rate in (3) is $1/2+\log(\pi/8)<-0.43$. Any box containing $H-\epsilon I$ must have $\epsilon$ smaller than (3) to prove strict positivity. This is a restriction on such uncertainty models. A fixed source accuracy cannot be extrapolated merely by optimizing weights.

## 3. Exact relation to the signed unweighted ramp

Let $G$ denote the **signed** ramp of the Encabulator zeta chapter, before the positive part. For $L\ge0$ define
$$
 U(L)=e^{-L/2}\left(G(e^L)-\log(2\pi)+
 \sum_{m\ge1}\frac{e^{-2mL}}{2m(2m+1)}\right).
$$
Writing $w=\rho-1/2$, the study's explicit formula gives $U(L)=\sum_w m_w e^{wL}/(1/4-w^2)$. The central entry is independent of the degree. Put $B(L)=L H_{00}(L,K)/2$ for the **frequency** zero and extend by $B(0)=0$. This character is constant and does not kill the poles. Dropping the pole channel would change the identity. Multiplying its two transforms and reindexing $w\mapsto-w$ gives
$$
 B(L)=\sum_w m_w\frac{e^{wL}-1}{w^2}
 =-U(L)+U(0)+\frac14\int_0^L(L-u)U(u)\,du. \tag{4}
$$
Indeed integration produces $(e^{wL}-1-wL)/w^2$ and the odd linear terms cancel by symmetry. All operations are justified on compact intervals by absolute convergence. The negative sign and the integral show why a bound on the positive part cannot be inserted term by term.

One can also test **only this central entry**, using the previous Cayley measure $\mu=-\delta_0+20e^{-10t}\mathbf1_{t\ge0}\,dt$ and $b_n=n^{-1/4}$. Set
$$
 C_n=\int_{[0,10n]}e^{-ib_nt}B(t)\,d\mu^{*n}(t),\qquad q(z)=\frac{10+z}{10-z}.
$$
Inserting (4) and using the variation tail bound from Cayley §2 gives
$$
 C_n=\sum_w\frac{m_w}{w^2}\left[q(w-ib_n)^n-q(-ib_n)^n\right]+E_n,
 \qquad |E_n|\le0.22(4e^{-10})^n.
$$
Under RH $|C_n|<0.23$. Otherwise the same finite tie separation as in Cayley §4 gives a unique winning power, since every coefficient $m_w/w^2$ is nonzero and the subtracted power has modulus one. Thus
$$
 \lim_{n\to\infty}\frac{\log(1+|C_n|)}n
 =\sup_w\log|q(w)|.
$$
An independent bound $|C_n|\le1$ at arbitrarily large integers would suffice. It requires the signed dependence on the aperture up to $10n$. Neither the exact two-corner certificate at one aperture nor the signed identity proves that bound.

## 4. Independent check of the actual middle entry

Expanding the right side of (4) directly gives
$$
 \begin{aligned}
 B(L)={}&4(e^{L/2}-1)-L\left(\frac{\gamma_E+\log(8\pi)}2+\frac{\pi}{4}\right)\\
 &+\sum_{m\ge1}\frac{1-e^{-(2m+1/2)L}}{(2m+1/2)^2}
 -\sum_{n\le e^L}\frac{\Lambda(n)}{\sqrt n}(L-\log n).
 \end{aligned}
$$
Indeed the operator in (4) takes $e^{sL}$ to $(1/(4s^2)-1)(e^{sL}-1)-L/(4s)$. Differentiation at $s=1/2$ treats $Le^{L/2}$. The shifted prime ramp contributes $2\sinh((L-\log n)/2)/\sqrt n$ from its knot onwards before the operator, and $-(L-\log n)/\sqrt n$ afterwards, times $\Lambda(n)$. The trivial zeros leave the displayed convergent sum and the linear coefficient
$$
 \sum_{m\ge1}\left(\frac1{4m}+\frac1{4m+2}-\frac2{4m+1}\right)
 =\frac32-\log 2-\frac\pi4.
$$
This follows by integrating the geometric expansion of $(x^3+x^5-2x^4)/(1-x^4)$ on $[0,1]$.

At $L=49/4$, `python3 -B check_ramp.py` encloses $H_{00}$ between the following consecutive integers times $10^{-68}$, strictly inside the supplied interval at array position $(4,4)$.
$$
 \begin{gathered}
 892271781675215501975118858507635847072979637347405552731382234617\\
 892271781675215501975118858507635847072979637347405552731382234618 .
 \end{gathered}
$$
The script enumerates all 18,855 prime powers independently. It uses integer square roots and Python Decimal correctly rounded natural logarithms and exponentials on exact terminating inputs, with 88 significant digits and padding by one $10^{-80}$ unit. Machin's formula uses alternating-series remainders. The two Euler–Maclaurin expansions for Euler's constant and the inverse-square sum use $N=512$ and terms through $B_{32}$, with the absolute last term as the remainder allowance in each case by the periodic Bernoulli bound. Exponential terms beyond $m=10$ cost less than $2\cdot2^{-250}$. The checker reads the supplied center bounds only for the final containment comparison. It does not recompute the other 80 entries.
