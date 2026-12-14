# A fixed-length second-scale window

**Result for the actual prime errors.** Fix an allowed prime $d\equiv9239\bmod18480$. Put $M=18480$ and $R_m(x)=\mathrm{primeError}(d,m,x)$ for $m=M,1$. There are constants $K_d\ge1$ and $W_d<\infty$ such that, for all sufficiently large $T$,

$$
 \forall A\in[-e^T,e^T]\quad\exists u\in[K_dT,K_dT+W_d]\qquad
 |R_M(e^u)-A R_1(e^u)|\le e^{-T}. \tag{1}
$$

The constants are independent of $T,A$. The point $u$ may depend on both. In fact one probability law on a compact interval, fixed before $A,T$, gives the required bound on the **signed average** of each residual separately, allowing this scalar point to be selected by continuity. There is no assertion that both residuals are separately small at that point. The proof replaces a growing search interval in the arithmetic implication. It leaves the first-scale estimate to the geometric argument.

## 1. Which expansion is needed

Use the [original normalization](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/PrimeError.lean) and the [continuation](../../advances/study/continuation/S12.md) S12 §2. For $v\ge1$ we need only

$$
 R_m(e^v)=\sum_{\rho}c_{m,\rho} e^{(\rho-1)v}
           +O_d((1+v)e^{-v}),\qquad \sum_\rho |c_{m,\rho}|<\infty. \tag{2}
$$

The sites are nontrivial zeros in the open strip of a finite set of primitive Dirichlet functions. For $m=M$ the formula is S12 (3), with $c_{M,\rho}=(U(\rho)-V_d(\rho))/(\varphi(M)\rho(1-\rho))$. In particular the imprimitive factors at primes of $M$ cancel.

For $m=1$ the parity counts in the derivation need separate treatment. The Dirichlet series of the weights is $F=L'/L(s,\eta)-\zeta'/\zeta(s)$ with $\eta=(\cdot/d)$. Integrate $F(s)e^{(s-1)v}/(s(s-1))$ on the line 2. At 1, writing $F(1+h)=h^{-1}+1+C+O_d(h)$ gives the residue $v+C$, exactly the centering. Shift to $-1/2$. The residue at zero is $O_d((1+v)e^{-v})$ because the logarithmic derivatives have at worst simple poles. There are no other trivial sites crossed. The new vertical integral is $O_d(e^{-3v/2})$ by the functional equations, the absolutely convergent logarithmic derivatives at $3/2$ and the logarithmic bound for the gamma derivatives. The horizontal segments disappear on the separated heights used in S12 §2, using reflection to the left of $1/16$. The nontrivial residues have the same formula as above with the two single functions and $\varphi(1)=1$. Absolute convergence follows from the unit-band count $O_d(\log(2+|t|))$. This argument retains the classical fixed-character facts of S12, including nonvanishing on the line 1. It uses no effective zero-free region near that line.

## 2. Summable reciprocals for the rightmost strip

Here is a short density proof specific to the fixed finite family. For any primitive member $L(s,\chi)$ and large $Y$ the number of zeros with $\Re\rho>9/10$, $Y\le\Im\rho\le2Y$, with multiplicity, is $O_\chi(Y^{.96})$.

Take $N=\lfloor Y^2\rfloor$, $H=\lfloor Y^{1/10}\rfloor$, $P(s)=\sum_{n\le H}\mu(n)\chi(n)n^{-s}$. On $.85\le\sigma\le1.05$ and $Y/2\le t\le3Y$,

$$
 L(s,\chi)=\sum_{n\le N}\chi(n)n^{-s}+O_\chi(Y^{-.70}).
$$

For nonprincipal characters use partial summation with bounded periodic sums, giving error $O_\chi((1+|s|)N^{-\sigma})$. For zeta include the integral $N^{1-s}/(s-1)$, which has the same upper bound here. As $|P|\ll H^{.15}$, the error in the product is $O_\chi(Y^{-.685})$. After subtracting 1 the product polynomial has no terms up to $H$. Its coefficients before $n^{-s}$ are bounded by $\tau(n)\ll n^{.01}$ by the divisor bound.

Integrate its square modulus on this $t$ interval. The diagonal is bounded by $O(Y\sum_{n>H}n^{-1.68})=O(Y^{.932})$. For $m<n$ the cross integral is bounded by $2/\log(n/m)\le2n/(n-m)$. The contribution for $m\le n/2$ is bounded using $\sum_{m\le n/2}m^{-.84}\ll n^{.16}$, and for $n/2<m<n$ sum $1/(n-m)$. Together they cost $O((NH)^{.32}\log(2NH))$. The error squared costs $O_\chi(Y^{-.37})$. Thus

$$
 \int_{.85}^{1.05}\int_{Y/2}^{3Y}|LP(\sigma+it)-1|^2\,dt\,d\sigma
 \ll_\chi Y^{.94}.
$$

At every zero under consideration this holomorphic test $LP-1$ equals $-1$. The area mean inequality on disks of radius $.04$ gives a fixed positive lower bound per disk. Each point lies in at most $O_\chi(\log Y)$ such disks, including multiplicities, by the unit-band count. This proves the claimed density. Summing dyadically, and including the finite compact part, proves

$$
 W_d:=\sum_{\rho\in S}\frac{\pi}{\Im\rho}<\infty,\qquad
 S=\{\rho:\ \Re\rho>.9,\ \Im\rho>0\},
$$

where the union is over both expansions, with each distinct site included just once. The empty sum is allowed.

## 3. A compact positive convolution

Take $b_d$ to be the maximum of $.9$ and the real sites of both expansions. There are only finitely many real sites, and $b_d<1$. For each $\rho=\beta+i\gamma\in S$ put $h_\rho=\pi/\gamma$ and give a shift the law

$$
 \nu_\rho=\frac{\delta_0+e^{(1-\beta)h_\rho}\delta_{h_\rho}}
                       {1+e^{(1-\beta)h_\rho}}.
$$

Its integral against $e^{(\rho-1)t}$ vanishes, and the conjugate integral vanishes as well. The sum of independent shifts converges pointwise, bounded by $W_d$. Equivalently convolve finite lists and take their weak limit on $[0,W_d]$, which exists by uniform continuity and the summable tail of lengths. The resulting law $\nu$ annihilates every indicated conjugate pair. The sign of $1-\beta$ in the weights matters.

Integrate (2) against $v=u_0+t$, $t\sim\nu$. The absolute sum permits this term by term. Every surviving site has real part at most $b_d$. Therefore for either modulus

$$
 \left|\int R_m(e^{u_0+t})\,d\nu(t)\right|\ll_d e^{-(1-b_d)u_0}.
$$

Take $K_d=3/(1-b_d)$ and $u_0=K_d T$. For $|A|\le e^T$ the absolute value of the signed mean of the difference is at most $O_d((1+e^T)e^{-3T})\le e^{-T}$ eventually. The difference is real and continuous, including at the ramp knots where the entering term vanishes. Its expectation lies between its minimum and maximum on the interval. The intermediate value theorem gives (1). When $W_d=0$ the statement holds at the left endpoint. This proof asserts existence and gives no computable list of all right zeros.

## 4. Consequences for scale and quantifiers

Write $X=\log x$ and $T=10^6 X$. In the [earlier Rebase construction](../../advances/study/continuation/Rebase.md), put $v_0=K_dT+W_d$ and $\ell=v_0^6$. Then $\log b=\ell=O_d(X^6)$, compared with $T^{12}$ when the full quadratic endpoint is required. This is the lowest possible **power of $X$** under the current scale axioms, since every admissible datum has $\log b\ge(\log x_1)^6\ge T^6$.

Here are the changes needed in that construction. Keep its dyadic $m$, triadic $r$, tower, sphere set and prime-window proof. All five scale inequalities follow for $T\le u\le v_0$ from $\ell=v_0^6$, $v_0=O_d(X)$, $v_0\ge T$ and eventual largeness. In particular $10^6u\le\ell$, $6\log u\le\log\ell$ and $100\log\ell\le X$. The auxiliary modulus has log $O_d(X)=o(\sqrt{\ell})$, the only asymptotic separation needed by the progression estimate of Rebase §2. The thick set and level auxiliaries are independent of $u$. Its coefficient $A_x$ obeys $\log A_x\le(2\sqrt{22}+o(1))\sqrt{X\log X}$, hence $A_x\le e^T$. Fix it **before** applying (1).

At a minimizing point of the absolute second-scale residual on this interval, the exact identity now gives

$$
 R_M(x)\ \le\ \frac{m\,\mathrm{remainder}}{m a\,\#\mathrm{thick}}+x^{-10^6}.
$$

The numerator is evaluated at that one datum. Thus it suffices to prove a first-scale price there alone. A uniform theorem for every admissible datum may be evaluated there too. The argument does not imply the complete quadratic-window predicate with the smaller $\ell$, since the endpoint $T^2$ would violate the scale axiom. If that predicate is required, retain the original scale and apply the uniform price separately for every rebase. No value of this new selector bounds the numerator by itself.
