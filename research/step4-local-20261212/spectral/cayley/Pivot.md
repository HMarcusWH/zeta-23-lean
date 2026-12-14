# The final pivot of the local Weil matrix

The first loss of local positivity would force a specific pattern in consecutive determinants. One cell short of the singular length the final pivot is asymptotically **half the diagonal**. At the singular length it is negligible compared with the diagonal. These limits are independent of the dimension of the null space. The proof uses a Herglotz function built from the endpoint measure to determine the boundary values of its null vectors.

## 1. Statement

Use the full local Weil form $Q$, with both pole terms. The two inputs from earlier notes are [the domain, jump representation, first endpoint and null vector bounds, §§1–5](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/blocks/literature.md) and [the endpoint sampling theorem, §§1–3](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/origin/endpoint.md). Let
$$
 b_i=h^{-1/2}\mathbf1_{[ih,(i+1)h)},\qquad
 T_j=(Q(b_i,b_k))_{0\le i,k<j},\quad D_j=\det T_j,\quad D_0=1,\quad a=Q(b_0).
$$
All these quantities use the same $h$. The diagonal $a=\ell+O(1)$ for $\ell=\log(1/h)\to\infty$. Write $p_j=D_j/(aD_{j-1})$ when defined.

* If the bottom $\lambda_M$ of the form on $[0,M]$ is positive, $p_j\to1$ uniformly for $1\le j\le M/h$ as $h\downarrow0$.
* If $R$ is the first singular aperture, then, uniformly for $0\le\alpha=(R-jh)/h\le A$ with any fixed $A$,
$$
 \boxed{\quad p_j=\frac{\alpha}{1+\alpha}+o(1).\quad}                  \tag{1}
$$
In this range $D_{j-1}>0$. If $h=R/N$, the successive limiting pivots at $N-2,N-1,N$ are $2/3,1/2,0$.
* Under RH the first assertion remains valid with $M=M(h)$ the natural logarithm iterated five times on $1/h$ for sufficiently small $h$. This slow choice allows a proof using only the gap bound derived in §7.

Here is a single sequence of finite tests. For example take $h=2^{-m}$, with $m$ sufficiently large. At that mesh forbid the simultaneous conditions
$$
 D_{j-1}>0,\qquad 49 aD_{j-1}\le100D_j\le68 aD_{j-1}
 \quad\text{for some }1\le j\le M(h)/h.                              \tag{2}
$$
RH is equivalent to this exclusion for arbitrarily large $m$. In one direction the exclusion is eventually true by uniform convergence. In the other, failure of RH gives a first singular length by the first reference. Taking $j=\lfloor R/h\rfloor-1$ gives $1\le\alpha<2$, so (2) occurs at every sufficiently fine mesh. No assertion about sections after that index is needed.

This reduces the required estimate to exclusion of a fixed band **while the relevant determinants are positive**. One need not assume any lower bound on their absolute sizes. We do not prove the unbounded exclusion. All references to a singular $R$ below are conditional on that endpoint existing.

## 2. A coercive norm at the endpoint

Center the interval $I=[-R/2,R/2]$. Use the transform $F(z)=\int_I f(x)e^{izx}dx$ and the form domain $\mathcal D$ of finite squared norm $\int\log(2+|t|)|F(t)|^2dt/(2\pi)$. Write $\mathcal N$ for the null space, $d=\dim\mathcal N\ge1$. By the endpoint sampling theorem there is a primitive null transform $U$ with simple real zeros $\lambda$, every null transform is a polynomial multiple of $U$, and
$$
 Q(f)=\sum_\lambda q_\lambda |F(\lambda)|^2,\qquad q_\lambda>0.
$$
The polynomial space in question is exactly the polynomials of degree $<d$. Indeed it is invariant under $p\mapsto (p(t)-p(i))/(t-i)$ by the endpoint theorem. Repeated application to an element of highest degree gives a basis of all degrees through that degree. Every null transform vanishes at all $\lambda$. Reflection and conjugation preserve nullity, so reflection of $U$ has exactly the same simple zeros. The quotient is a polynomial without zeros, hence constant. The same applies to the Fourier transform of the conjugate physical vector. We may choose $U$ with real physical vector $u$, even or odd. Then $U(iy)$ is real and has constant sign for $y>0$.

Choose $d$ distinct real numbers $a_k$ outside the zero set. Add $\sum_k|F(a_k)|^2$ to $Q$ to form $Q_+$. This is an equivalent squared norm on $\mathcal D$. Indeed on the physical orthogonal complement of $\mathcal N$ the first positive eigenvalue and the bounded perturbation of the logarithmic norm give the estimate. On $\mathcal N$ the new evaluations are injective by polynomial interpolation. The evaluations are bounded in physical $L^2$, so decomposing into these two subspaces proves equivalence. Let $A_+$ be the associated operator.

Write $V(z)=U(z)\prod_k(z-a_k)$ and let $\mathcal S$ be its zeros, with weights $q_b$ equal to the old weights or one at the new points. Multiplication by a constant phase makes $V$ real entire, which we do from now on. Evaluation identifies the new space isometrically with **all** of weighted $\ell^2(\mathcal S,q)$. For each $b$ the cardinal function $V(t)/((t-b)V'(b))$ belongs to the domain. At a new point this is a null polynomial multiple of $U$. At an old point divide the polynomial by $t-b$ and use $U/(t-b)\in\mathcal D$. Hence all finite sequences are attained and the image is closed.

For the reproducing kernel this gives the Herglotz formula
$$
 \begin{aligned}
 K(z,w)&=V(z)\overline{V(w)}
       \frac{S(z)-\overline{S(w)}}{z-\bar w},\\
 S(z)&=\sum_{b\in\mathcal S}\frac1{q_b|V'(b)|^2}
       \left(\frac1{b-z}-\frac b{1+b^2}\right).
 \end{aligned}                                                       \tag{3}
$$
The diagonal at $i$ in the cardinal expansion shows that the weights in the last sum are summable after division by $1+b^2$. Thus the series is locally normally convergent away from its real poles and $\Im S>0$ in the upper half-plane. Formula (3) follows by subtraction and uses removable values where appropriate.

## 3. Opposite boundaries and a limit on the imaginary axis

We give details because a diagonal estimate alone need not control either factor in (3). On $I$ the operator $A_+$ is compression of the logarithmic jump operator $H$ plus a bounded convolution term $B$. Here
$$
 Hf(x)=\int (f(x)-f(x+s))k(|s|)ds,\qquad
 k(s)=\frac{e^{s/2}}{e^s-e^{-s}}=\frac1{2s}+O(1)\quad(s\downarrow0).
$$
The convolution on the interval consists of a bounded density, a point mass at zero and finitely many translations by distances strictly less than $R$. Atoms at exactly $R$ act by zero. The added evaluation terms are bounded densities too. The Fourier multiplier of $H$ equals $\log(2+|t|)+O(1)$.

Use inward coordinates $x\in[0,R]$ from either endpoint. Let $b^L_y,b^R_y$ be $\sqrt y\,e^{-yx}$ measured from the left and right respectively, restricted to the interval. Put $l_y=\log y$ and $r_y=(A_+-l_y)b_y$ for either choice. We claim
$$
 \|r_y\|_2=O(1),\qquad \|r_y\|_1=O(l_y/\sqrt y),\qquad
 \langle A_+^{-1}r_y,r_y\rangle=O(1/l_y).                              \tag{4}
$$
Indeed $|\widehat b_y(t)|\le 2\sqrt y/|y+it|$ on the real axis. Rescaling $t=yv$ in the multiplier estimate gives the first bound by integrability of $(1+|\log|v||)^2/(1+v^2)$ and proves operator-domain membership. The translation difference in $L^1$ is $O(\min(\sqrt y\,|s|,1/\sqrt y))$ by total variation and mass. Integration against $k$ gives the second bound. The dual of the logarithmic norm controls the last expression by norm equivalence. Below $|t|=\sqrt y$ use the $L^1$ bound on the transform of $r_y$ extended by zero, and above it use Plancherel and the reciprocal logarithmic weight.

For $y\le v\le 2y$, $\langle r_y^L,b_v^R\rangle=O(l_y/y)$ uniformly. To see the separation directly, cut both inputs to fixed small neighborhoods of their respective ends, narrower than one third the gap between $R$ and any occurring translation distance, and narrower than $R/4$. The discarded exponentials have exponentially small operator norm images, by the same transform bound as in (4) with the extra exponential factor. Between the two neighborhoods only bounded kernels act, at cost $O(1/y)$.

Use $A_+^{-1}b_y=(b_y-A_+^{-1}r_y)/l_y$ at both ends. The diagonal is $(1+o(1))/(2l_y)$ since $\|b_y\|^2\to1/2$ and $A_+^{-1}r_y=o(1)$ in $L^2$ by (4). The opposite pairing has the exponentially small direct overlap divided by $l_y$, the separated pairing divided by $l_yl_v$, and the term $\langle A_+^{-1}r_y^L,r_v^R\rangle/(l_yl_v)$ bounded by (4). Thus, with the normalization of the evaluation vectors restored,
$$
 K(iy,iy)\sim\frac{e^{Ry}}{2y l_y},\qquad
 \frac{|K(iy,-iv)|}{\sqrt{K(iy,iy)K(iv,iv)}}=O(l_y^{-2}).              \tag{5}
$$
Here $K(-iv,-iv)=K(iv,iv)$ by (3), since $V$ is real entire and $S$ has Schwarz symmetry, even if the added points are asymmetric. The physical evaluations are represented by $e^{Ry/2}b_y^L/\sqrt y$ and its right counterpart. In particular (5) uses the **opposite** endpoints.

Set $s_y=S(iy)$. Formula (3) turns the last quotient into
$$
 \frac{\sqrt{yv}}{|y-v|}\frac{|s_y-s_v|}{\sqrt{\Im s_y\,\Im s_v}}
 \quad(y\ne v).
$$
Consequently $|\log(\Im s_y/\Im s_v)|=O(l_y^{-2})$ on each doubling interval, since $|\log t|\le|t-1|/\sqrt t$ for $t>0$. Summing over dyadic intervals shows $\Im s_y$ converges to a finite strictly positive constant. The real parts converge by the same summable bound. The diagonal in (3) and (5), followed by division by the degree $d$ factor in $V$, now give
$$
 y^d\sqrt{\log y}\ e^{-Ry/2}U(iy)\longrightarrow c_*\in\mathbb R\setminus\{0\}.     \tag{6}
$$
The sign was fixed in §2.

## 4. A nonzero edge value after logarithmic rescaling

Translate the interval to $[0,R]$ and measure $x$ from the left. The physical vector $u$ has $d-1$ weak derivatives in the form domain after extension by zero, because each $t^j U$ for $j<d$ is null. Write
$$
 u_j=u^{(d-1-j)},\qquad 0\le j<d.
$$
This is a real basis of $\mathcal N$. The lower derivatives have zero boundary traces whenever their next derivative is in $L^2$. Thus $u_j$ for $j>0$ is obtained by integrating $u_{j-1}$ from the endpoint. Formula (6) gives
$$
 y\sqrt{\log y}\int_0^R e^{-yx}u_0(x)dx\longrightarrow c_*.
$$
By the boundary and translation estimates of the first reference, $u_0$ is bounded, $|u_0(x)|\ll_R(\log(M/x))^{-1/2}$ near zero for fixed large $M$, with the reflected bound at $R$, and for $s\downarrow0$
$$
 \|\tau_s u_0-u_0\|_2^2\ll s/\log(1/s),\qquad \tau_s f(x)=f(x-s).
$$
It follows for every fixed $A>0$ that
$$
 \sqrt\ell\,h^{-j}u_j(hx)\ \longrightarrow\ c_*\, x^j/j!
 \quad\text{in }L^2(0,A).                                            \tag{7}
$$
In detail, for $j=0$ the rescalings are locally bounded and the squared translation error over a bounded interval for shifts $|v|\le1$ is $O(\ell|v|/\log(1/(h|v|)))=O(|v|)$. They are precompact in local $L^2$ by the translation criterion, or by approximation by averages on short intervals. The Laplace transform at every fixed $\sigma>0$ tends to $c_*/\sigma$, by putting $y=\sigma/h$. The tails can be passed through this limit because up to $x=h^{-1/2}$ the rescaled vectors are bounded uniformly, and beyond it the exponential absorbs $O(\sqrt\ell)$. Uniqueness of the Laplace transform proves the assertion. Successive integration gives the other cases. By parity of $u_0$ the opposite end has leading coefficient $c=\pm c_*\ne0$, with
$$
 \sqrt\ell\,h^{-j}u_j(R-hx)\longrightarrow c\,(-x)^j/j!.
$$

The next fact removes the cost of projecting onto steps **in the interior**. Write $g=u_0$. Then
$$
 \int_0^{R-s}|g(x+s)-g(x)|^2 dx=o(s/\log(1/s)).                       \tag{8}
$$
For the proof use $Q$ on the enlarged interval. In $Q(g,\tau_sg)$ only the part of the second vector on $[R,R+s]$ contributes by nullity. Cutting a bounded form vector at a point retains finite energy by integrability of the jump kernel across a single cut. The bounded convolution term contributes $O(s/\sqrt{\log(1/s)})$ by boundedness and the edge estimate. The jump term is
$$
 -\int_0^s g(R+t-s)\int_0^R k(x+t)g(R-x)\,dx\,dt .
$$
With $L=\log(1/s)$ the inner integral is $c\sqrt L+o(\sqrt L)$ in normalized $L^2((0,s),dt/s)$. In fact the part $0<x<s$ costs $O(L^{-1/2}\log(1+s/t))$, and on $s<x<R$ replacing $k(x+t)$ by $1/(2x)$ costs $O_R(1)$ by boundedness. On each interval $[2^{-k},2^{1-k}]$ for large $k$, the integral of $g(R-x)/(2x)$ equals $(c+o(1))(\log 2)/(2\sqrt{k\log 2})$ by (7). Summation gives the stated leading term, with a partial last interval bounded by the edge estimate. Applying (7) to the outer factor gives $Q(g,\tau_sg)=-c^2s+o(s)$.

By translation invariance and the $L^2$ translation bound, this implies
$$
 \|\tau_sg-g\|_{\log}^2=2c^2s+o(s).
$$
For any fixed $0<\delta<1$, the unweighted squared error on $|t|\le s^{-1+\delta}$ is $O(s^{1+\delta})$. Indeed compare the Fourier translation multiplier there with the one for step $s^{1-\delta}$, gaining a factor $O(s^\delta)$ before squaring, and use the translation bound. On the other frequencies the weight is at least $(1-\delta)L$. Hence the limsup of $L\|\tau_sg-g\|_2^2/s$ is at most $2c^2$ on letting $\delta\downarrow0$. The two exterior strips already account for $2c^2$ by (7). This proves (8).

## 5. Projection on whole cells

Write $J=[0,jh]$ with $jh\le R$, let $\Pi$ average on its cells, and extend
$e=(g-\Pi g)\mathbf1_J$ by zero. Then, uniformly in $j$,
$$
 \|e\|_2^2=o(h/\ell),\qquad\|e\|_{\log}^2=o(h).                         \tag{9}
$$
The first bound follows from the cell variance identity and (8), using $h^{-1}\int_0^h o(s/\log(1/s))\,ds$. For the jump energy $\int_0^\infty k(s)\|\tau_se-e\|_2^2ds$, the part $s\ge h$ costs $o(h)$ by the first bound. On the common interior of $J$ and its translate the squared translation error for $0<s<h$ is $O(s/\ell)$ by the translation bound on $g$ and the step identity for its averages. Indeed the squared jumps of the averages summed and multiplied by $h$ are at most $\|\tau_h g-g\|_2^2$. On the two exterior strips use $\|e\|_\infty=O(1)$ and the first bound on the norm, giving $O(\min(s,h/\ell))$. Their integrated cost is $O(h(1+\log\ell)/\ell)$. This proves (9).

We also record a local energy estimate. Suppose $w_h$ is supported on one or two consecutive intervals of total length at most $Ah$ and there has magnitude $O(1/\sqrt\ell)$. Suppose on each interval it is a bounded scalar multiple of $g$ plus a constant. Then
$$
 Q(w_h)=\ell\|w_h\|_2^2+o(h).                                         \tag{10}
$$
For jumps longer than $Ah$ the two translates are disjoint, giving $(\ell+O_A(1))\|w_h\|_2^2$. Shorter jumps cost $O_A(h/\ell)$ by the translation bound and the bound on the portions that cross a cut. The bounded perturbation has size $O(h/\ell)$. This also applies to a single constant on a cell and proves $a=\ell+O(1)$ using the same argument before discarding the error.

## 6. The normalized Schur complement

For $jh\le R$ the first $j-1$ cells are strictly positive. Minimization in the last coordinate gives
$$
 \frac{D_j}{D_{j-1}}=\frac{\ell}{h}\inf_f Q(f),                        \tag{11}
$$
where $f$ ranges over real steps supported on $J$ with value $1/\sqrt\ell$ on the last cell. The normalization follows since its coordinate against $b_{j-1}$ is $\sqrt{h/\ell}$. The determinant quotient is the scalar Schur complement, so (11) also holds when the full matrix is singular.

Let $\alpha=(R-jh)/h$ be bounded and nonnegative. For any bounded real $t$ take $v=tg/c$, project it on the cells in $J$ and set the last cell to $1/\sqrt\ell$. Since $v$ is null the energy is that of $f-v$. By (9), up to a vector of squared form norm $o(h)$ this difference consists of $-v$ on the omitted interval and $1/\sqrt\ell-v$ on the last cell. By (7), (10) and Cauchy–Schwarz for the nonnegative form,
$$
 Q(f)/h=\alpha t^2+(1-t)^2+o(1).
$$
All errors are uniform for bounded $\alpha,t$. Choosing $t=1/(1+\alpha)$ proves the upper bound in (1). When $\alpha\to0$, nonnegativity proves the matching limit.

For the lower bound we may pass to any sequence with $\alpha$ tending to a positive limit. Take minimizing steps and write $f=v+w$ with $v\in\mathcal N$, $w$ orthogonal to $\mathcal N$ in physical $L^2$. Then $Q(w)=Q(f)=O(h)$, so $\|w\|_2=O(\sqrt h)$ by the gap on this complement.

For the last cell and the omitted interval use normalized indicators $b_1',b_2'$. For every unit vector $b$ in their span we have
$$
 \langle A^\dagger b,b\rangle\le(1+o(1))/\ell,                        \tag{12}
$$
where $A^\dagger$ is the inverse on the complement, extended by zero. To see this add the orthogonal projection onto $\mathcal N$ to the operator on $[0,R]$, obtaining a coercive operator $C$. Its inverse dominates $A^\dagger$. The residual $r=(C-\ell)b$ is bounded in $L^2$ since on rescaling by $1/h$ the normalized indicators have Fourier decay $O((1+|t|)^{-1})$ in rescaled frequency, uniformly when lengths divided by $h$ stay in compact subsets of $(0,\infty)$. This gives the same multiplier estimate as (4). Since $C^{-1}b=(b-C^{-1}r)/\ell$ and $C^{-1}$ is bounded, $\|C^{-1}b\|=O(1/\ell)$, which on pairing again gives $\langle C^{-1}b,b\rangle=1/\ell+O(1/\ell^2)$. The proof applies without change to any fixed finite number of such subintervals. Consequently
$$
 Q(w)\ge(1-o(1))\ell\sum_i|\langle w,b_i'\rangle|^2                     \tag{13}
$$
by duality on the complement.

Write $v=\sum_{k<d}t_k u_k$. First all $h^k t_k$ are bounded. Subdivide the omitted interval into $d$ equal pieces and apply (13) there, using $w=-v$. By (7) the resulting map from $(h^k t_k)$ to the $\sqrt\ell$-scaled cell averages converges to the average map on a basis of polynomials of degree $<d$. The limit is invertible since a primitive of a polynomial of zero average on all $d$ consecutive pieces takes the same value at $d+1$ points. Thus $t_0$ in particular is bounded.

In fact $h^k t_k\to0$ for $k\ge1$. The step projection error of $v$ on $J$ in $L^2$ is $O(\sqrt h)$ since $f$ is a step. By (9) the same holds after subtracting $t_0g$. On the span of $u_k$ with $k\ge1$ this error is bounded below by a positive constant times $h$ times the Euclidean coefficient norm. Indeed for any $H^1$ function on $[0,R]$ the squared cell error divided by $h^2$ tends to $\int_0^R |u'|^2/12$ when $jh=R-O(h)$. For smooth functions this is Taylor's formula and the variance on one cell, and for $H^1$ it follows by density and the cell Poincaré inequality. The limit is uniform on the finite-dimensional coefficient sphere and positive there because the derivatives $u_{k-1}$ are independent. Hence $t_k=O(h^{-1/2})$ for $k\ge1$.

It follows from (7) that the scaled averages of $v$ on both intervals are $t_0 c+o(1)$. Now apply (13) to the two whole intervals, obtaining
$$
 Q(w)/h\ge (1-t_0c)^2+\alpha(t_0c)^2+o(1)\ge\alpha/(1+\alpha)+o(1).
$$
This proves (1).

At a regular $M$ the same conclusion with limit $1$ follows more simply. For the last normalized indicator $b_{j-1}$, the residual $(A_M-\ell)b_{j-1}$ has norm $O_M(1)$ uniformly, as in (12). The leading block $T_{j-1}$ is bounded below by $\lambda_M I$. The difference between the diagonal and the unnormalized final pivot $D_j/D_{j-1}$ is a nonnegative Schur correction bounded by the squared residual divided by $\lambda_M$. Thus $p_j=1+O_M(1/\ell)$ uniformly.

## 7. A single increasing aperture cutoff

Here RH is used **only for the forward implication** of the criterion. For $M\ge1$ we prove under RH
$$
 \lambda_M\ge\exp(-C M G),\qquad G=\exp(\exp(C_0 M)),                   \tag{14}
$$
with absolute constants. Very poor quantitative dependence suffices.

First each real $t$ with $|t|\ge G$ is within $\epsilon/M$ of a line ordinate, with $\epsilon=10^{-6}$ and sufficiently large $C_0$. To see this take a fixed real even Schwartz function $H$ with compactly supported smooth inverse transform, positive integral and $H(u)\le0$ for $|u|\ge1$. For example take $(1-u^2)F(Bu)^2$ for the transform $F$ of a real even nonzero smooth compact bump and a sufficiently large fixed $B$. Use the [Guinand–Weil formula, Carneiro and Milinovich, Lemma 2.2](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2023/files_CTF-2023/05-Carneiro-Milinovich.pdf#page=7) on $H(b(\cdot-t))$, $b=M/\epsilon$. The inverse transform has magnitude $O(1/b)$ and support in $[-C b,C b]$. Hence pole and finite translation terms cost at most $\exp(C' M)$, using $\Lambda(n)\le\log n$. The gamma integral equals
$$
 \frac{\log|t|}{2\pi b}\int_{\mathbb R} H(u)du+O(1/b).
$$
Indeed the real multiplier is $\log(2+|\xi|)+O(1)$ and after $\xi=t+u/b$ the difference from $\log|t|$ is bounded by $C+\log(2+|u|)$ for $|t|\ge2$. The sum is positive once $C_0$ is large. Reality of all ordinate arguments now forces the claimed node.

Normalize a form vector on $[0,M]$ by $\|f\|_2=1$. Then $\int_{\mathbb R}|F|^2=2\pi$, $\int |F'|^2\le2\pi M^2$, and the sum of $|F(\gamma)|^2$ over distinct ordinates is at most $Q(f)$ by the explicit formula on a core and passage to the limit at any finite list. If the integral of $|F|^2$ on $|t|\ge G$ is at least $\pi$, partition the two tails into intervals of length $l=4\epsilon/M$. Each contains an interior node $\gamma$ by the gap bound. On a given interval the integral is at most $2l|F(\gamma)|^2+2l^2\int_{\rm interval}|F'|^2$ by the fundamental theorem of calculus. Summation gives a stronger bound than (14).

Otherwise $|F(t_0)|\ge\sqrt{\pi/(2G)}$ for some $|t_0|\le G$. Set $n=\lceil100MG\rceil$, divide $[G,2G]$ into $n$ equal intervals and choose nodes $\gamma_i$ within $\epsilon/M$ of their centers. Their separation is at least $1/(300M)$. Interpolate at those nodes and evaluate at $t_0$. The error is at most
$$
 \frac{(3G)^n}{n!}\sqrt M\,M^n\le\sqrt M\,(3e/100)^n,
$$
since $|F^{(n)}|\le\sqrt M\,M^n$. The real remainder estimate applies to the real part after rotating the complex error to the positive axis. The sum of absolute Lagrange coefficients is at most $(900MG)^{n-1}2^{n-1}/(n-1)!\le e^{C M G}$ by separation. Thus some single sample has magnitude at least $e^{-C' M G}$, proving (14).

For the residual in the regular case of §6 the squared norm is at most $C e^{C M}$ for $M\ge1$. The logarithmic multiplier bound is uniform and the total variation of the remaining convolution term on $[-M,M]$ is $O(e^{CM})$ directly from the finite formula. Thus the normalized pivot error is at most
$$
 C\exp(C' M G)/\ell .
$$
For the stated $M(h)$ we have $M G=o(\log\ell)$, which proves the uniform claim. No numerical size of the constants in (14) is needed.

## 8. The continuum inverse detects the whole nullity

A supplementary consequence concerns the fixed evaluation of the first reference,
$$
 E(f)=\int_0^R e^{-x/2}f(x)\,dx,\qquad
 J(R-h)=\sup_{\operatorname{supp}f\subset[0,R-h],\ f\ne0}\frac{|E(f)|^2}{Q(f)} .
$$
At a first singular aperture the full asymptotic is
$$
 \lim_{h\downarrow0} h^{2d-1}J(R-h)=
 \frac{|E(u_{d-1})|^2}{c^2}
 \sup_{t\in\mathbb R^d\setminus\{0\}}
 \frac{|t_{d-1}|^2}{\int_0^1|\sum_{k=0}^{d-1}t_k(-x)^k/k!|^2dx}
 \ \in(0,\infty).                                                     \tag{15}
$$
Indeed $E(u_{d-1})=e^{-R/4}U(i/2)\ne0$, since the primitive has only real zeros. The polynomial norm is positive definite. The supremum equals $(2d-1)((d-1)!)^2\binom{2d-2}{d-1}^2$ since the minimum-norm polynomial with a given leading coefficient is proportional to the shifted Legendre polynomial $P_{d-1}(2x-1)$, of squared norm $1/(2d-1)$ and leading coefficient $\binom{2d-2}{d-1}$.

Use real vectors, sufficient by splitting into real and imaginary parts. For the upper normalize $Q(f)=h$, write $f=v+w$ as in §6, and put $v=\sum_{k<d}h^{-k}t_k u_k$. As in (13) the $t_k$ stay bounded, so take a subsequence on which they converge to $t_k^*$. Applying (13) on the omitted interval subdivided into any fixed number of equal pieces shows
$$
 c^2\int_0^1\left|\sum_k t_k^*(-x)^k/k!\right|^2dx\le1
$$
by (7), first using cell averages and then letting the number of pieces increase. Also $h^{d-1}E(f)\to t_{d-1}^* E(u_{d-1})$ since $\|w\|_2=O(\sqrt h)$. This proves the upper for maximizing sequences.

For the reverse fix $t$ and truncate $v$ to $[0,R-h]$. The energy equals that of its omitted tail and divided by $h$ tends to the polynomial squared norm times $c^2$. To apply (10) here, the terms with $k\ge1$ have magnitude $O(1/\sqrt\ell)$ and derivative $O(1/(h\sqrt\ell))$ on the tail by successive integration. Hence their interior squared translation errors for $0<s<h$ are $O(s^2/(h\ell))$, which contributes $O(h/\ell)$ to the jump energy. The other estimates of (10) apply unchanged. Removing the tail does not affect the limit of $h^{d-1}E(v)$. This proves (15). In particular $J(R-2h)/J(R-h)\to 2^{1-2d}$. In contrast the step pivot (1) sees only the least regular null direction, as quantified by the projection estimate in §6.

## 9. A narrower test and finite checks on the actual matrix

A fixed tolerance for **two consecutive relations** is enough. In (2) look only for $j\ge3$ with $D_{j-1},D_{j-2},D_{j-3}>0$ and also require
$$
 \left|(2-p_k)p_{k-1}-1\right|\le 1/100\qquad(k=j,j-1).                 \tag{16}
$$
Excluding this smaller set of simultaneous conditions for arbitrarily large $m$ is still equivalent to RH. Indeed substituting the limits $\alpha/(1+\alpha)$ and $(1+\alpha)/(2+\alpha)$ makes the expression inside the absolute value zero. At $j=\lfloor R/h\rfloor-1$, (1) controls the three pivots together since the three offsets are bounded. The convergence on the positive side of the criterion is unaffected. Any fixed positive tolerance in (16) works.

For a finite control we used the actual Weil matrices for $h=1/n$, all $3\le n\le24$, with $j\le n$. Aperture one lies within the [proved positive window](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/advances/proofs/WeilWindow.md). At **every** one of these 22 meshes some prefix has $0.49\le p_j\le0.68$, with 82 such prefixes in total. None of the 82 satisfies the additional joint conditions. The finite checks use the fixed aperture one, without the iterated-log cutoff, which only applies for sufficiently fine meshes. A single observed band occurrence does not diagnose a singular length.

### Entry formulas

With $u_r=2r+1/2$ put $S_k=\sum_{r\ge0}e^{-k u_r/n}/u_r^2$, $B(x)=(1-|x|)_+$, and $d_0=-\gamma_{\rm E}-\pi/2-3\log 2-\log\pi$. The Toeplitz coefficients at distance $0\le j<n$ are
$$
 \begin{aligned}
 a_j&=A_j+16n(\cosh(1/(2n))-1)\cosh(j/(2n))
               -\frac{\log 2}{\sqrt2} B(n\log 2-j),\\
 A_0&=d_0+2n(S_0-S_1),\qquad
 A_j=-n(S_{j-1}-2S_j+S_{j+1})\quad(j>0).
 \end{aligned}
$$
Indeed expand $k(s)=\sum_{r\ge0}e^{-u_rs}$ and integrate against the shifted triangle. On the diagonal the jump contribution uses $2\min(ns,1)$, off the diagonal it uses $-B(ns-j)$ for $s>0$. The constant $d_0$ is the multiplier at zero by the digamma reflection and duplication identities. Integrating the pole density $2\cosh(s/2)$ gives the second term. Only the atom at $\log 2$ is in range for nonnegative shifts since $n\ge3$ and $\log 3>1$.

### Rational bounds and replay

Run [checks.mjs](checks.mjs) with Node.js, passing the path of a checkout of [Encabulator at e4eb516](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/e4eb516643ceeae2cd2cce9cced053bfd22baafe) as its sole argument. It invokes [enclosures.py](enclosures.py) with Python 3 and uses the [convex quadratic verifier](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/proof-runtime/domains/certificates.mjs). No additional packages are needed.

For $S_0$ sum through $r=m-1$ with $m=2^{16}$ and bound the tail between $1/(4m+1)$ and that quantity plus $4/(4m+1)^2$ by integral comparison. For $S_k$ with $k>0$ the tail starting at $r=24n$ is at most $S_0 e^{-k u_{24n}/n}$. The powers of $e^{-1/(2n)}$ use outward rounding from its alternating Taylor bounds. The omitted cosh series from degree 24 on is bounded by twice its first term on $[0,1/2]$. For Euler's constant the correction $H_m-\log m-\gamma_{\rm E}$ is between $1/(2(m+1))$ and $1/(2m)$. Indeed sum
$$
 \log(1+1/k)-1/(k+1)=\int_0^1\frac{1-t}{(k+t)(k+1)}\,dt\quad(k\ge m)
$$
using integral comparison below and a telescoping series above. The other scalar enclosures use Machin's formula with alternating arctangent series, integer square roots, and the positive series for $2\operatorname{arctanh}((x-1)/(x+1))$ with geometric tail.

Round each coefficient to a rational center and let $\epsilon_i$ bound its error. Inflate the diagonal both ways by a rational upper bound on $\epsilon_0+2\sum_{i>0}\epsilon_i$. The two resulting matrices bracket the true matrix in quadratic form by the row sum bound. This holds for all principal prefixes. The checker verifies each bounding matrix's rational $LDL^T$ factorization as part of a constrained quadratic certificate. All pivots are strictly positive. Each pivot is the minimum quadratic value of the corresponding prefix with last coordinate one. Thus the two lists of rational pivots bracket all the unnormalized determinant quotients simultaneously. Divide by the diagonal enclosure, then use interval arithmetic for (2) and (16). For the full matrix the verifier also checks the minimizing point $(L^T)^{-1}e_n$ and multiplier $-D_{nn}$ for the objective with a factor $1/2$, where $D$ here denotes the diagonal factor. All 44 certificates passed and changing each multiplier to zero gave 44 rejections.

These rational calculations check finite sections and the effect of the additional relations. The remaining estimate is to exclude the joint pattern at unbounded mesh levels and apertures.
