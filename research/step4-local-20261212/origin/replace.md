# Integer lattices, Haar averaging and the cost of the Frobenius step

The rational comparison in §§9–12 of the [Dedekind preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex) uses both a prime surplus at the first scale and a main term at all sufficiently small scales. Could integer-valued polynomials or averaging over dilations provide those inputs without the finite-place argument?

Three conclusions below are unconditional.

* For every integral polynomial lattice closed under products and formal addition of variables, the greatest modulus annihilating the top mixed coefficients of addition in degree $n$ has logarithm either zero or $\Lambda(n)$. An exact conservation law describes which prime powers survive.
* Haar measure gives the main term exactly. Even a lattice discretization with square-root counting error cannot give the simultaneous surplus required by the first stage, regardless of the complexity of the selected set.
* Preserving the later main term through the top-coefficient moduli forces essentially the full multinomial cost in the real coefficient basis. The real exponential exchange in §9 itself has an unavoidable condition number at the pressure scale.

These conclusions concern specified substitutions. They leave open a different proof of the spectral bound.

## 1. Classification of integral polynomial lattices

Let $\mathcal A$ be a unital subring
$$
 \mathbb Z[X]\subseteq\mathcal A\subseteq
 \operatorname{Int}(\mathbb Z)=\{f\in\mathbb Q[X]:f(\mathbb Z)\subseteq\mathbb Z\}.
$$
Require $\Delta f=f(X+Y)$ to belong to $\mathcal A\otimes_{\mathbb Z}\mathcal A$ for every $f\in\mathcal A$. This formal condition records the addition identity after introducing free variables, as happens in the splitting rules. Testing only on individual integer arguments would be weaker.

In degree at most $n$, the group of coefficients of $X^n$ is $(1/d_n)\mathbb Z$ for a positive divisor $d_n$ of $n!$. Indeed the $n$th forward difference of an integer-valued polynomial of degree at most $n$ is integral and equals $n!$ times that coefficient. Monomials belong to the ring. Choose $u_n$ with leading term $X^n/d_n$, taking $u_0=1$, $u_1=X$. Subtraction of leading terms shows these form a filtered integral basis. In particular $d_0=d_1=1$.

For $i+j=n$ the leading product coefficient and the mixed coefficient at bidegree $(i,j)$ in the coproduct are respectively
$$
 M_{ij}=[u_n](u_i u_j)=\frac{d_n}{d_i d_j},\qquad
 C_{ij}=[u_i\otimes u_j]\Delta u_n
         =\binom ni\frac{d_i d_j}{d_n}.
$$
Both are positive integers and $M_{ij}C_{ij}=\binom ni$. For $n\ge2$ set
$$
 g_n=\gcd_{1\le i<n} C_{i,n-i}.
$$
This is the greatest modulus annihilating all the mixed coefficients of total degree $n$. An additive congruence in the entire polynomial ring has to annihilate these in particular. For $f=a u_n+r$ with $\deg r<n$ and modulus $b$, that congruence requires $b/\gcd(a,b)\mid g_n$. Lower corrections cannot enlarge the effective modulus.

**Theorem.** There are bits $\varepsilon_{p,r}\in\{0,1\}$, indexed by primes $p$ and positive integers $r$, such that
$$
 \begin{aligned}
 v_p(d_N)&=\sum_{r\ge1}\varepsilon_{p,r}\lfloor N/p^r\rfloor,\\
 g_n&=\begin{cases}
 p^{1-\varepsilon_{p,r}}&n=p^r,\\
 1&\text{otherwise}.
 \end{cases}
 \end{aligned}                                                    \tag{1}
$$
Every bit pattern occurs. In particular
$$
 \boxed{\quad \log d_N+\sum_{2\le n\le N}\lfloor N/n\rfloor\log g_n
                  =\log(N!).\quad}                               \tag{2}
$$

**Proof.** Fix $p$ and write $v(n)=v_p(d_n)$. By the product of the two integer coefficients,
$$
 0\le v(i+j)-v(i)-v(j)\le v_p\binom{i+j}{i}.
$$
The upper endpoint counts base-$p$ carries, by subtracting the factorial valuations $\sum_{r\ge1}\lfloor n/p^r\rfloor$. On a carry-free sum $v$ is therefore additive. For $n=\sum a_j p^j$ we get $v(n)=\sum a_j v(p^j)$. The split $p^r=(p-1)p^{r-1}+p^{r-1}$ has exactly one carry, giving
$$
             v(p^r)=p v(p^{r-1})+\varepsilon_{p,r}.
$$
Expansion of this recurrence gives the first identity in (1). For $i+j=n$ put $c_r=\lfloor n/p^r\rfloor-\lfloor i/p^r\rfloor-\lfloor j/p^r\rfloor$. The remaining valuation is
$$
                 v_p(C_{ij})=\sum_{r\ge1}(1-\varepsilon_{p,r})c_r .
$$
If $n$ is not a power of $p$, its base-$p$ digits permit a nontrivial carry-free split. If $n=p^r$, every nontrivial split has $c_r=1$, and the displayed one-carry split attains the minimum. This proves (1), and (2) follows by summing the factorial valuations.

For the converse, choose any bits and define $d_n$ by (1). Use $u_n=(X)_n/d_n$, where $(X)_n=X(X-1)\cdots(X-n+1)$. These are integer-valued since $d_n\mid n!$. Their integral span contains all monomials by the recurrence $X(X)_n=(X)_{n+1}+n(X)_n$. The carry formula gives integrality of $M_{ij}$ and $C_{ij}$. The usual binomial identity for falling factorials gives the exact coproduct with coefficients $C_{ij}$. For multiplication use
$$
 (X)_i(X)_j=\sum_{k=0}^{\min(i,j)}
       \binom ik\binom jk k!\,(X)_{i+j-k}.
$$
This counts pairs of ordered injections by the size of their overlap. In the normalized basis the coefficient is
$$
 C_{k,i-k}C_{k,j-k}\,\frac{k!}{d_k}\,
              \frac{d_{i+j-k}}{d_{i-k}d_{j-k}d_k},
$$
an integer by the product rule twice. Thus the span is a ring with the required coproduct, proving the converse.

At one extreme $\mathbb Z[X]$ gives $\log g_n=\Lambda(n)$ exactly. At the other, the binomial basis of $\operatorname{Int}(\mathbb Z)$ gives $g_n=1$ in every degree. For intermediate choices the allowed logarithmic mass is obtained by deleting prime powers. Equation (1) is exact for the mixed top coefficients. Additional identities, such as a prescribed value of the power map on labels, may impose further restrictions.

## 2. First-stage surplus and a dilation average

Use the rational parameters $a=1/2-\delta$, $\xi=\delta/1000$, $0<\delta<10^{-3}$, $m=X^a\to\infty$ and $\eta=m^{-1+\xi}$. The argument is unchanged for $m\asymp X^a$. Write $L^\circ,\mathcal H\subseteq[m^{-\xi},m^\xi]$, $|L^\circ|_{\log}\le\log q$ for a fixed base $q>1$. Suppose $\mathcal H$ contains a dilation interval $I=[s_0,s_1]$ of logarithmic length $h$ bounded above and bounded away from zero. The first stage needs an excess at least $\eta$ above $\log q$ simultaneously throughout $\mathcal H$.

If the proposed price at integer $n$ is $(n-1)\log g_n/n^2$, even the largest allowed choice leaves the actual prime problem. Put $Y=Xm^{-2\xi}$ and $Z=Xm^{2\xi}$. For each $s\in\mathcal H$, all contributing integers lie in $[Y,Z]$, and (1) gives
$$
 \sum_{sn/X\in L^\circ}\frac{n-1}{n^2}\log g_n
 \le \sum_{sp/X\in L^\circ,\ p\ \mathrm{prime}}\frac{p-1}{p^2}\log p
             +O(Y^{-1/2}\log^2 Y).
$$
Indeed in each dyadic block of size $U$ there are $O(\sqrt U\log U)$ powers of exponent at least two. The error is $o(\eta)$ because $Y^{-1/2}/\eta\asymp X^{-\delta}$. This conclusion uses the same price per unit of logarithmic modulus as the proposed substitution. It does not derive the tensor price from the lattice.

For continuous multiplicative Haar measure, substitution gives
$$
 \int_{sy/X\in L^\circ}\frac{dy}{y}=|L^\circ|_{\log}
$$
at every dilation. A much stronger obstruction applies to fine integer discretizations. Let the real weights $a_n$ have cumulative mass $A(u)=\sum_{n\le u}a_n$, put
$$
 E=\sup_{Y/2\le u\le 2Z}\frac{|A(u)-u|}{\sqrt u},\qquad
 S_a(s)=\sum_{sn/X\in L^\circ}\frac{a_n}{n}.
$$
Then
$$
 \inf_{s\in I} S_a(s)\le
 \frac1h\int_I S_a(s)\frac{ds}s
 \le |L^\circ|_{\log}+O_{q,h}((1+E)Y^{-1/2}).                 \tag{3}
$$
Indeed the middle expression equals
$$
 \frac1h\int_{L^\circ}\ \sum_{Xv/s_1\le n\le Xv/s_0}
                        \frac{a_n}{n}\,\frac{dv}v .
$$
Partial summation on the inner interval gives $h+O((1+E)Y^{-1/2})$, using the left limit at its lower endpoint. This proves (3) for arbitrary measurable sets, independently of their number of components. For the unweighted integer lattice the sharper error is $O_{q,h}(Y^{-1})$ by the same calculation with $|A(u)-u|\le1$.

A simultaneous surplus $\eta$ therefore requires $1+E\gg_{q,h} X^\delta$. Even square-root error times a fixed logarithmic power is too small. The estimate uses the order of quantifiers in the actual comparison, where the set is fixed before the dilation.

## 3. Retaining the later main term forces the multinomial cost

We allow the lattice $\mathcal A_m$ to change at every scale. For fixed $m$ let $b_n=\log g_n$ in that lattice, $e_n=\Lambda(n)-b_n\ge0$. The propagation in §12 uses a main term at every sufficiently small scale before adding the contribution of the previous reads. Suppose its proposed lattice substitute retains
$$
 \sum_{ns\in L^\circ}\frac{n-1}{n^2}b_n
            \ge \log q-C/m \qquad(0<s<s_*(m)),                \tag{4}
$$
where $C$ is independent of $m$ and $L^\circ$ is a fixed finite union of compact intervals at each $m$. No uniform threshold $s_*(m)$ is required.

For every fixed integer $N\ge2$ consider the leading coefficient of $u_t(X_1)\cdots u_t(X_N)$ in the coproduct $u_{Nt}(X_1+\cdots+X_N)$. In the indicated integral basis it is
$$
 C^{(N)}_t=\frac{(Nt)!}{(t!)^N}\frac{d_t^N}{d_{Nt}} .
$$
Then
$$
 \boxed{\quad
 \log N-O_{q,C,N}\big((1+\log m)/m\big)
 \le\liminf_{t\to\infty}\frac{\log C^{(N)}_t}{Nt}
 \le\limsup_{t\to\infty}\frac{\log C^{(N)}_t}{Nt}\le\log N .
 \quad}                                                     \tag{5}
$$
These are successive limits, with the lattice fixed during the inner one.

To prove this, the ordinary prime number theorem and partial summation give
$\sum_{ns\in L^\circ}\Lambda(n)/n\to|L^\circ|_{\log}\le\log q$ as $s\downarrow0$, for each fixed $m$. In view of (4), for all sufficiently large $u$ the positive measure
$$
             \nu=\sum_{n\ge2}\frac{e_n}{n}\,\delta_{\log n}
$$
satisfies $\nu(u+\log L^\circ)\le(C+1)/m$. Also $|L^\circ|_{\log}\ge\log q-C/m$. Put $B=\xi\log m$. For sufficiently large $v$, integrate this inequality over $u\in[v-B,v+1+B]$. Every atom in $[v,v+1]$ is counted for a set of $u$ of length $|L^\circ|_{\log}$, since $\log L^\circ\subseteq[-B,B]$. Thus
$$
 \nu([v,v+1])\ll_{q,C}(1+\log m)/m .
$$
Summing backwards over unit intervals with geometrically decreasing weights and discarding the fixed initial segment after division by $x$ gives
$$
 \limsup_{x\to\infty}x^{-1}\sum_{n\le x}e_n
                \ll_{q,C}(1+\log m)/m .
$$
By (2) we have
$$
 0\le \log(d_{Nt}/d_t^N)
   =\sum_{n\le Nt}e_n\big(\lfloor Nt/n\rfloor-N\lfloor t/n\rfloor\big)
   \le(N-1)\sum_{n\le Nt}e_n .
$$
Stirling's formula gives (5). In particular a lattice which absorbs a fixed positive fraction of the balanced multinomial cost in this normalization cannot retain (4) at arbitrarily large $m$.

## 4. Real exchange and changes of norm

The row and tap exchange in §9 of the preprint has a rigid coefficient identity. If $c_0=1$, all $c_j$ are nonzero and the same diagonal factors implement
$$
 [U^d]\left(\sum_{j\ge0}c_j x^jU^j\right)(-U)^k
     =\frac{c_d}{c_k}[Y^k](x-Y)^d ,
$$
then taking $k=1$ gives $d c_d=c_1 c_{d-1}$, so necessarily $c_d=c_1^d/d!$. On a degree leg over $N$ copies of total degree $Nt$, the diagonal entries of the exchange are products $\prod c_{j_i}$ over weak compositions $\sum j_i=Nt$. The largest and smallest moduli occur at the balanced and concentrated compositions, respectively. Their ratio is
$$
                        \frac{(Nt)!}{(t!)^N}.
$$
This follows by transferring one unit from a larger part to a smaller one whenever the parts differ by at least two. The scalar $c_1$ cancels, even if it depends on $t$ or $N$. With any common norm on the source and target index space the condition number is at least this ratio, by applying the operator and its inverse to coordinate eigenvectors. For the parameter $\lambda=c/t$ of the preprint, the logarithmic cost of the two directions together, multiplied by $\lambda/N$, is therefore at least
$$
                    c\log N-o(1)
$$
as $t\to\infty$ at fixed $N\ge2$ and $c>0$. This term survives division by $c$. The finite-place calculation instead uses $v_p(\pi^j/j!)=s_p(j)/(p-1)$ for $\pi^{p-1}=-p$, where $s_p(j)$ is the base-$p$ digit sum. The two directions there cost $O_p(c\log(2+t)/t)$ on this leg.

There is also a basis-independent limitation on controlling **both** polynomial operations by real norms. Let $\Delta_N f=f(X_1+\cdots+X_N)$ and $\mu_N g=g(X,\ldots,X)$ on ordinary homogeneous polynomials of total degree $d$. For any norms on the two spaces, using the same norm on the starting and ending space,
$$
 \mu_N\Delta_N=N^d I,\qquad
                   \|\mu_N\|\|\Delta_N\|\ge N^d.              \tag{6}
$$
This includes norms defined by Haar integration whenever they are genuine norms. It forbids making both maps subexponential in $d$ by a choice of basis or intermediate norm. A change to a normalized sum or to different endpoint norms would require separate accounting.

The exchange calculation concerns estimates uniform over sectors by operator norms. It gives no lower bound for the cost on a particular optimizing tensor, where cancellations or other structural constraints might matter. The lattice classification, the dilation average and the exchange calculation together identify three distinct requirements for an arithmetic-free replacement. None proves the independent vanishing of the prediction excess $D$.
