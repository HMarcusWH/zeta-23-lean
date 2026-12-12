# Limits of an Archimedean replacement in the theta transfer

We examine two possible ways of removing finite places from the rational comparison in [Bridge](../transfer/Bridge.md). The first concerns the tensor axioms themselves. The second concerns the precision of the theta data that feed the comparison. Both obstructions are independent of RH. They leave open a proof using further exact structure of the Riemann kernel.

## 1. A direct Archimedean version of the local rules is inconsistent

Use the placed tensor conventions in §§4 and 11 of the [Dedekind preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex). Write $\lambda>0$ for the scalar parameter. Consider the following three requirements for an Archimedean local value $P$.

* Multiplying a tensor by $a\ne0$ adds $\lambda\log |a|$ to its value.
* At a single point the direct sum of scalars has value the maximum of the summand values. This is the paper's direct sum rule at width zero.
* Orthogonal changes of basis at that point preserve the value.

These requirements are inconsistent even over the rationals. A direct sum of four units gives the vector $(1,1,1,1)$, with the value of a unit. The orthogonal matrix
$$
 \frac12\begin{pmatrix}
 1&1&1&1\\
 1&-1&1&-1\\
 1&1&-1&-1\\
 1&-1&-1&1
 \end{pmatrix}
$$
takes it to $(2,0,0,0)$ with value larger by $\lambda\log2$, since zero has value $-\infty$. Orthogonal invariance alone suffices. It would follow even if monotonicity of local maps were required only for Euclidean contractions. With the stronger rule allowing every matrix whose entries have absolute value at most one, the column $(1,1)^t$ followed by its transpose already contradicts scalar covariance.

### What changing the width would cost

Keep tensor product additivity, the scalar rule, invariance under real orthogonal maps, and the log-sum-exp rule of §4 with a possibly modified nonnegative width $w_\lambda(S)$. The same four-dimensional calculation forces $w_\lambda(\{x\})=\lambda/2$. Suppose also that the usual trivial-leg conventions hold. Write $w=w_\lambda(\{x,y\})$ for two distinct points at distance $d$. For every nonzero real matrix $A$ of rank $r$ the singular value decomposition now forces
$$
 P(A)=w\log\sum_{j=1}^r \sigma_j(A)^{\lambda/w}
$$
for $w>0$, with the limiting value $\lambda\log\max_j\sigma_j(A)$ at $w=0$. Indeed the diagonal matrix is a direct sum of scalar entries and the unit has value zero by additivity. If $A$ is integral, the product of its positive singular values is at least one, since its square equals the sum of squares of all order-$r$ minors. The arithmetic-geometric mean inequality therefore gives
$$
                          P(A)\ge w\log r.                  \tag{1}
$$
The geometric functional of the preprint has $H(A)=d\log r$ by invertible local maps and the direct sum rule. In particular any repair with $w\ge d$ yields no positive saving $H(A)-P(A)$ on **any** integral two-point tensor.

Even a loss $w\ge d-C\lambda$ gives no positive limiting saving for matrix sectors under the scaling of §11. Fix the data and $c>0$, put $\lambda=c/t$, and let $\log r=O(N\log(2+t))$ as for a fixed number of degree legs of total degrees $O(tN)$ over $N$ copies and a fixed finite alphabet. The degree indices are bounded in number by products of $\binom{N+D}{N}$ with $D=O(tN)$. Then
$$
              \frac{H(A)-P(A)}N\le O(c\log(2+t)/t)=o(1).
$$
This takes the limit in $t$ before dividing by $c$, in the order of the preprint. The matrix calculation concerns precisely two-point reductions. It makes no claim that an arbitrary many-point sector reduces to a matrix without loss.

In the actual activation inequality, the gains have the form $\gamma_i=\sum_v n_v n_i(v)(p-1)\log p/p^2$. Deleting the selected finite places leaves zero on that side. The positive stage-one surplus cannot then follow from the inequality. The one-point contradiction rules out simply substituting the usual real norm with the same direct sum rule. Formula (1) gives a quantitative limit on some possible repairs.

## 2. Arbitrarily accurate theta data with the opposite spectral conclusion

Let $X(z)=\xi(1/2+z)=\int e^{zu}\Phi(u)\,du$, where $\Phi$ is the usual positive even theta density before normalization. Let $H_0,K,J$ be any prescribed nonnegative integers, $0<\epsilon<1/2$, and prescribe equality of any finite list of derivatives at any finite list of complex arguments. We can include $0,\pm1/2$ with their values in this list. There exists an even real entire function $\widetilde X$ of order one with the following properties.

1. Its zero multiset differs in finitely many places from that of $X$. All zeros remain in $|\Re z|<1/2$. The full multiset through $|\Im z|\le H_0$ agrees, and the counts with multiplicity agree at every sufficiently large height. It has a zero with $\Re z>0.09$.
2. Every prescribed equality of jets holds. The quotient $\widetilde X/X$ is rational, has limit one at infinity, and differs from one by less than $\epsilon$ uniformly on $|\Re z|\ge1/2$. Its order of agreement at infinity can be made arbitrarily large.
3. Its bilateral density $\widetilde\Phi$ is even, real, strictly positive, and satisfies
$$
 \max_{0\le j\le J}\sup_{u\in\mathbb R}
 e^{K|u|}\frac{|\widetilde\Phi^{(j)}(u)-\Phi^{(j)}(u)|}{\Phi(u)}
 <\epsilon .                                                \tag{2}
$$
4. The upper estimate (4) of Bridge fails for the modified spectrum, for every fixed prime $q$ and each $0<\delta<10^{-3}$. The failure also holds if the distance is measured in the original $L^1(p)$.

Thus a bound valid for the whole family satisfying these finite equalities and tolerances cannot give the required upper. The modified transform changes the exact Jacobi series and the global arithmetic explicit formula. Its quotient is not asserted to arise from an Euler product.

### Choosing zeros and moving a cluster

The classical Riemann–von Mangoldt count and [Ingham's density bound, equation (2)](https://arxiv.org/pdf/2507.15184#page=1) give the following elementary consequence. For every fixed $b>0$, among zeros at height $[U,2U]$ there are $\gg U\log U$ with $|\Re z|<b$ for large $U$. Indeed the exceptions are $o(U\log U)$ by reflection and the density estimate for $1/2+b$ (one may take $b<1/2$). Partition the interval into subintervals of length at most $b$ with $O_b(U)$ pieces. Some piece contains arbitrarily many such zeros as $U$ grows. Taking $b$ to zero in a sequence gives, for any fixed even integer $M$, groups
$$
                      i\lambda_1,\ldots,i\lambda_M,\qquad
              \lambda_j=\Gamma+o(1),\qquad \Gamma\longrightarrow\infty,
$$
counted with multiplicity, for which the $\lambda_j$ are closed under conjugation. This is possible because the centered reflection preserves ordinates, so we can take pairs or real $\lambda_j$ in even numbers. We also take the negatives of these zeros.

Choose a fixed even monic real polynomial $A$ dividing $X$, using finitely many symmetric groups of zeros above $H_0+1$ and away from the prescribed arguments, all in $|\Re z|<1/8$. Take its degree sufficiently large that another even monic real polynomial $B$ of the same degree can vanish to all the prescribed orders (one more than the highest required derivative) at the specified arguments. Include conjugates and negatives, and pad with powers of $z^2$ if needed. Fix these polynomials before taking the high groups. Put $\alpha=1/10$ and
$$
 D_\Gamma=-(2i\Gamma\alpha)^M,\qquad
 C_\Gamma(z)=\prod_{j=1}^M(z^2+\lambda_j^2),\qquad
 \widetilde X=X\left(1+\frac{D_\Gamma B}{A C_\Gamma}\right).    \tag{3}
$$
The factor $X/(A C_\Gamma)$ is entire. The quotient in (3) differs from one by $O_\Gamma(|z|^{-2M})$ at infinity. On $|\Re z|\ge1/2$, each factor $z\pm i\lambda_j$ has modulus at least $0.4$ for large $\Gamma$, and the larger of the two is at least $|\lambda_j|\ge0.99\Gamma$. Thus the difference from one is bounded by
$$
       \sup_{|\Re z|\ge1/2}|B/A|\,(0.2/(0.4\cdot0.99))^M .
$$
Choose $M$ sufficiently large and even for this to be below $\epsilon$, with the further size condition below.

The new polynomial $A C_\Gamma+D_\Gamma B$, divided by $\Gamma^{2M}$, tends on compact sets to $A$. Its bounded roots remain close to the roots of $A$ with their total multiplicities, by Rouché's theorem on fixed disjoint small circles. Near $i\Gamma$ write $z=i\Gamma+w$ and divide instead by $A(z)(2i\Gamma)^M$. On compact sets of $w$ the result tends uniformly to $w^M-\alpha^M$. Thus $M$ roots lie close to that circle's $M$ equally spaced points, including one tending in real part to $\alpha$. Their negatives lie near $-i\Gamma$. These account for the full degree. All changed roots stay strictly inside the centered strip and above the cutoff in absolute ordinate for large $\Gamma$. This proves the zero and interpolation assertions.

### Uniform relative control of the density

For $u\ge0$ the theta formula gives $\Phi(u)\asymp\exp(9u/2-\pi e^{2u})$ and $|\Phi^{(j)}(u)|\ll_j e^{2ju}\Phi(u)$. These follow termwise on $u\ge1$ by dominance of the first term, and by smoothness and positivity on the compact remainder. In particular for fixed real $b,c$ and $l=0,1$,
$$
 \int_0^\infty t^l e^{ct} e^{b(u+t)}\Phi(u+t)\,dt
 \ll_{b,c,l} e^{(b-2l-2)u}\Phi(u).                           \tag{4}
$$
For large $u$ use $e^{2t}-1\ge 2t$ in the ratio of the two tail estimates and integrate the exponential. On bounded $u$ the double-exponential tail suffices.

The transform $XB/A$ has an even real smooth density $r$ with $|r^{(j)}(u)|\ll_j e^{2j|u|}\Phi(u)$. Indeed expand $B/A$ in partial fractions. Division of a transform vanishing at $a$ by $z-a$ acts on its density $f$ by
$$
          f_1(u)=e^{-au}\int_u^\infty e^{av}f(v)\,dv .
$$
The integral also equals minus the integral on the opposite tail. Use (4) and evenness of the envelope on the two tails, then $f_1'=-f-af_1$ for derivatives. Every repeated division is permitted by the corresponding zero multiplicity of $X$. Reality and evenness of the final density follow by uniqueness of the transform.

Now divide successively by the factors $z^2+\lambda^2$ in $C_\Gamma$. At each step the transforming density is even and the current transform vanishes at $\pm i\lambda$. The next density is
$$
       T_\lambda f(u)=\int_0^\infty \frac{\sin(\lambda t)}{\lambda}f(u+t)\,dt .
$$
Indeed $(\partial_u^2+\lambda^2)T_\lambda f=f$, and the two vanishing moments permit the opposite-tail formula with $f(u-t)$ in place of $f(u+t)$, by expanding the sine. This gives rapid decay at both ends and preserves evenness. For $u\ge0$ suppose $|f^{(j)}(u)|\le C_j e^{(2j-L)u}\Phi(u)$ for the derivatives in use. There are two bounds for the next derivative of order $j$.
$$
 \begin{aligned}
 |(T_\lambda f)^{(j)}(u)|
 &\ll \Gamma^{-2} e^{(2j-L)u}\Phi(u),\\
 |(T_\lambda f)^{(j)}(u)|
 &\ll e^{(2j-L-4)u}\Phi(u).
 \end{aligned}                                             \tag{5}
$$
For the first, integrate by parts in $t$. The result before taking modulus is
$$
 \lambda^{-2}\left(f^{(j)}(u)+\int_0^\infty\cos(\lambda t)f^{(j+1)}(u+t)\,dt\right).
$$
Use (4) with $l=0$ and $|\Im\lambda|\le1$. For the second, apply (4) with $l=1$ since $|\sin(\lambda t)/\lambda|\le t e^t$. Both estimates are uniform as $\Gamma$ grows.

Choose $k=\lceil(K+2J)/4\rceil$ and require $M>2k$. Apply the first bound $M-k$ times, using sufficiently many derivatives of $r$, then the second $k$ times. Including $D_\Gamma$ in (3) gives for $j\le J$
$$
    |\widetilde\Phi^{(j)}(u)-\Phi^{(j)}(u)|
    \ll \Gamma^{2k-M}e^{(2j-4k)|u|}\Phi(u).
$$
This proves (2) for sufficiently large $\Gamma$. In particular the density is strictly positive, with the original leading tail constant.

### Failure of the distance bound

The tilted density $\widetilde p(u)=e^{u/2}\widetilde\Phi(u)/X(1/2)$ is a probability because the value at $1/2$ was preserved. It lies between $(1-\epsilon)p$ and $(1+\epsilon)p$. Its transform annihilates the modified shifted spectrum exactly. The projection in Bridge §§1–2 applies verbatim because positivity, the tail estimates, the zero count and the strip have all been preserved.

In detail, for the shifted zero $z_*=-1/2+d+i\gamma$ with $d>0.09$ and multiplicity $b$, divide the tilted transform by $[(z-z_*)(z-\overline{z_*})]^b$. The opposite-tail integral used above bounds the inverse density by a fixed multiple of $\widetilde p$. Testing the modified trace against this density isolates precisely that pair. The trace multiplier $(e^{z\log q}-1)\sinh(z)/z^2$ is nonzero there, so the result at $T-\log s$ has the form
$$
                 C e^{-(1/2-d)(T-\log s)}
                 \cos(\gamma(T-\log s)+\phi),\qquad C>0 .
$$
Take the full components with cosine at least $1/2$ inside $0\le\log s\le \kappa\log m$, with the parameters $a=1/2-\delta$, $\kappa=\delta/1000$, $m=q^u$ and $T=(\log m)/a$. These fixed lengths, fixed gaps and linearly growing count qualify for one fixed $R$. Every probability mixture over the components has $L^1(\widetilde p)$ norm at least a constant times $\exp(-(1/2-d)T)$ by the bounded test. The same holds for $L^1(p)$ by comparability. Since $1/2-d<0.41<a(1-\kappa)$, this exceeds $8m^{-1+\kappa}$ for every sufficiently large $u$. The chosen $R$ can depend on the perturbed function and $\delta$.

In fact the traces themselves can be made uniformly close in the original norm, as expressed by
$$
 \sup_{t\ge0}\|\widetilde S(t+\cdot)-S(t+\cdot)\|_{L^1(p)}
                \ \longrightarrow\ 0 \qquad(\Gamma\to\infty)
$$
for each fixed $q$ and the chosen fixed $M$. The high roots contribute $O_q(M\Gamma^{-2})$ by the trace multiplier bound and the finite moment $\int e^{|v|}p(v)\,dv$. The finitely many auxiliary roots converge with multiplicity to the original ones. Their contributions converge uniformly since their shifted real parts are bounded away from zero, so a change in the exponent costs at most a constant times its size times $(t+|v|)e^{-c t+|v|}$ for some $c>0$.

The original norm in this last comparison is unchanged. The annihilating density for the new trace is $\widetilde p$. Exact annihilation by the original theta law, or a proof using its full integer expansion, would impose additional constraints. The construction isolates why finite checks, strong relative approximation of the theta density and an absolute bound on trace error do not supply the exponential rate.
