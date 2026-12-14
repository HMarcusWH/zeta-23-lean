# Two local inputs for the common family

## What is proved

This note proves the nonsplit theta-product assertion needed by Gauge §9, including the inert unit-coefficient assertion for the reverse test. It also proves the split-place Hecke identity in Gauge §4 and gives a direct criterion for the amount of rank needed at a single rebase. These are paper proofs. The last section lists the remaining interfaces. Throughout, the comparison pin is `d50f2d2131e7ea8579773dffb3b2b1ada46a4101` of `HMarcusWH/zeta-23-lean`. Paths below are relative to its `Zeta23Arithmetic` directory.

The source of the CM setup and of the earlier proof strategy is the Alpöge / Claude / Anthropic arithmetic development, via `lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`. In particular compare `Lib/CM/Sigma/CurveTheta`, `Lib/CM/LocalHeight/IntegralParameter`, `Lib/CM/LocalHeight/IsogenyIntegrality`, `Lib/CM/KroneckerLimit/LogTheta`, `Lib/CM/FormalGroup/FormalHeight`, `New/Curve/FormalParameter`, `New/Curve/ThetaProducts` and `Lib/Weil/Unramified/HeckeTransfer`. I give the mathematical details from the defining functions below. The cycle on two-isogenies and the weights of the exceptional degrees are important parts of that source. The direct argument here allows a nonunit linearized Frobenius coefficient for the upper estimate, removes the second exceptional degree at inert primes, and gives a separate reason the coefficient is a unit if the converse is required.

## 1. Statement on the actual theta products

Write $K=\mathbb Q(\sqrt{-d})$ with $d$ prime, $d\equiv7\bmod8$, and $E=K(\zeta_{N_1})$ as in Local §8. Let $p$ be nonsplit, so $p\ge13$ and $p\nmid N_1$ for the project data. Use the fixed embedding into $\mathbb C_p$, valuation $v(p)=1$, ring $O$ and maximal ideal $\mathfrak m$. All analytic functions below are first expanded at zero in characteristic zero and only then mapped coefficient by coefficient. There is no continuity assumption on this field embedding.

Use the project's CM sigma and theta functions. Suppose a finite frame $(w_i)$ satisfies $N_1w_i\in\mathcal O_E$ and
$$
 \sum_i\Phi_\tau(w_i)\overline{\Phi_{\tau'}(w_i)}
 =M\,1_{\tau=\tau'},\qquad p\nmid M .
$$
Here $\Phi_\tau$ ranges over the embeddings with the fixed restriction to $K$. For the definition with `finiteImage`, the integrality just used follows from $N_1\alpha$ integral, where $\alpha$ is the finite lattice multiplier. Only integrality at $p$ is needed. Let $c$ range over a finite set and use a common $n$ prime to $p$, $ny_{ic}\in\Lambda$. For $v(b)\ge0$ put
$$
 \Theta(X)=\prod_{i,c}(U_{y_{ic}}\theta)
 \left(b\sum_\tau\overline{\Phi_\tau(w_i)}X_{\tau c}\right),
 \quad (U_y f)(z)=\exp\left(-\frac{\pi(z\bar y+|y|^2/2)}{\operatorname{area}\Lambda}\right)f(z+y).
$$
Take
$$
 (e,\omega)=
 \begin{cases}(2,1)&p\text{ inert},\\(1,1/2)&p=d,\end{cases}
 \quad q=p^e,\quad Q=q-1,\quad \rho=\omega/Q,\quad
 \sigma_j(\tau)=\operatorname{placeOfInt}(-p^j)\tau .
$$
In $\sigma_j$ the sign is outside the power. Call $j\ge0$ active if $j$ is odd or $p=d$.

**Theorem 1.** There are $\varpi,\pi_0$ of valuations $\rho,\omega$, independent of the frame, translations, $b$ and degree cutoff, with the following property. For any finite family of integral series $L_{\tau c}$ with zero constants, if
$$
 \sum_{\tau,c} L_{\tau c}^{p^j} L_{\sigma_j(\tau),c}
      \equiv 0\pmod{\pi_0}
      \quad( j\text{ active},\ p^j\le B)
 \tag{1}
$$
through total degree $B$, then $\Theta(\varpi L)$ is integral through degree $B$. For $B=0$ the condition is empty. The stronger universal quotient test of `IsIntegralOnNullCone` implies (1) by using the coefficient quotient modulo $\pi_0$ and degree $>B$. This quotient has characteristic $p$. Testing only modulo the maximal ideal would lose precision.

At an inert prime with $v(b)=0$, moreover
$$
 \Theta(\varpi X)=\exp(\kappa\Psi(X))V(X),\qquad
 v(\kappa)=1/(p-1)-1,\qquad \Psi,V\in O[[X]],\quad\Psi(0)=0.
$$
After reduction modulo $\mathfrak m$, the derivative $\partial_{\tau' c}\Psi$ has nonzero coefficients precisely at $X_{\tau c}^{p^j}$ with odd $j$ and $\sigma_j(\tau)=\tau'$.

## 2. Integral local coordinates from the CM lattice

Start with the normalized complex lattice of `CMLattice`. Write $\eta=(1+\sqrt{-d})/2$, and $t$ for the nonzero point of order two for which $\eta t,\bar\eta t$ are both nonzero. Put
$$
 e_0=\wp(t),\quad A^2=12e_0,\quad g_2=12e_0^2-4,\quad
 \xi(z)=\wp(t+z)-e_0,\quad \phi(z)=\tfrac12(\xi'(z)-A\xi(z)).
$$
The Weierstrass equation and its derivative give
$$
 \phi^2+A\xi\phi=\xi^3+\xi,\qquad
 \xi'=2\phi+A\xi,\qquad \phi'=1+3\xi^2-A\phi .
 \tag{2}
$$
In particular $\phi=z+O(z^2)$ and $\xi=z^2+O(z^3)$. We use standard elementary complex lattice facts here. For clarity, $\wp$ is the even function with principal part $z^{-2}$ and zero constant, formed by subtracting $\lambda^{-2}$ from each nonzero lattice summand. Cancellation of poles in $\wp'^2-4\wp^3+g_2\wp+g_3$ by the Laurent series gives the cubic with $g_2=60\sum_{\lambda\ne0}\lambda^{-4}$. It has the three distinct half-period values as roots since $\wp$ is even of degree two. Degree two follows by counting its pole at zero. Also $\wp''=6\wp^2-g_2/2$.

### A closed cycle proving the discriminant is a unit

Set $T=\eta t$, $r=\wp(t-T)-e_0$, $s=\wp(T)-e_0$. These use the two distinct other half-periods, since $\eta,\bar\eta$ are complementary idempotents modulo 2. The cubic gives $rs=1$, $r+s=-3e_0$, and
$$
 \Delta=A^4-64=16(r-s)^2,\qquad
 V(\Lambda)=\frac{240\sum_{\lambda\ne0}\lambda^{-4}}
                 {\sum_{\lambda\in\Lambda}(\lambda-(t-T))^{-4}}-16
            =\frac{16s^2}{r(r-s)} .
$$
Indeed the denominator is $\wp''(t-T)/6=r(r-s)/3$, and $g_2=4(r^2-rs+s^2)/3$. Both $V$ and $\Delta$ in this formula are unchanged by renormalizing after homothety. For $\Delta$ this uses the normalization $rs=1$.

Pass to $\Lambda'=\Lambda+\mathbb ZT$ and renormalize. The image of $t$ is the nonzero point killed by $\eta$ on the new curve, hence the new $t'-T'$. The sum in the numerator before multiplication by 240 increases by $\wp''(T)/6=s(s-r)/3$. The denominator becomes $(\wp''(t)+\wp''(t-T))/6=r^2/3$. Thus
$$
 V(\Lambda')=-\Delta V(\Lambda), \qquad
 (48+V(\Lambda)+\Delta)V(\Lambda')=-4096 .
 \tag{3}
$$
There is a finite cycle of such lattices through the initial one. Indeed a rank-two lattice stable under $\mathcal O_K$ is, up to scale, a fractional ideal, by dividing by any nonzero lattice element and taking its rational span. Modulo 2 this ideal is free of rank one over $\mathbb F_2\times\mathbb F_2$ by local principality, so the point with both components nonzero is unique. The quotient always multiplies the ideal by $(2,\bar\eta)^{-1}$, since $\bar\eta T=0$ on the curve. This acts bijectively on the finite ideal class group. Finiteness here also follows from the planar shortest-vector bound applied to an ideal $I$. A nonzero $a\in I$ with $|a|^2\ll_K [\mathcal O_K:I]$ is obtained by overlapping a large disk with a lattice translate, so $(a)I^{-1}$ is integral of bounded index. Only finitely many subgroups of a fixed rank-two lattice have bounded index. Renormalization at each step is possible since the two differences from the distinguished half-period are nonzero.

Write $a_i=v(V_i)$, $d_i=v(\Delta_i)$, $\gamma=v(4096)$. Equation (3) gives $a_{i+1}=a_i+d_i$ and $v(48+V_i+\Delta_i)=\gamma-a_{i+1}$. A negative $a_{i+1}$ would force $a_i=d_i=a_{i+1}/2<0$ by cancellation of the negative minimum. Iterating backwards contradicts cyclicity. An $a_{i+1}>\gamma$ now forces $d_i<0$ and $a_i>a_{i+1}$, again impossible. Finally $0\le a_i\le\gamma$ implies $d_i\ge0$ by the second identity. Their sum vanishes. Thus $\Delta$ is a unit and $A$ is integral. This calculation works also at 2.

### Heights and sections

Let $\sigma$ be the odd sigma with $\sigma'(0)=1$ and the lattice multiplier of `SigmaFunction`, and let $\theta=U_t\sigma/(U_t\sigma)(0)$. Its multiplier differs from the sigma sign by the alternating pairing with $t$. Explicitly on $\Lambda/2\Lambda$ the multiplier of $\theta$ is $-1$ only on the class $2t$. Indeed the sigma sign is negative on all three nonzero classes and the pairing with $2t$ modulo 2 changes the signs on the other two. Thus the multiplier after scaling by $a\in\mathcal O_K$ is the original one raised to $N=a\bar a$, by the two components modulo 2. We use “degree $m$ section” for the entire functions with the automorphy factor of $\theta^m$.

The sigma has precisely the simple lattice zeros, by integrating its logarithmic derivative on a translated fundamental parallelogram. Opposite-edge differences from the factor $\exp(\pi(\bar\lambda z+|\lambda|^2/2)/\operatorname{area}\Lambda)$ give total zero count one. Hence $\theta$ has simple zeros at $t+\Lambda$, is even by symmetry of its divisor and multiplier, and equals 1 at zero. The elliptic function $\sigma^2/\theta^2$ equals $\xi$ by its divisor and leading term. We also have
$$
 \theta(2z)=\theta(z)^4-\sigma(z)^4,\quad
 \sigma(2z)^2=(\sigma\theta)^2\{4(\theta^4+\sigma^4)+A^2\sigma^2\theta^2\}.
 \tag{4}
$$
For the first identity divide $\theta(z+w)\theta(z-w)$ by $\theta(z)^2\theta(w)^2$ as a function of $z$. It is elliptic with only a possible double pole at $t$, hence has form $1+c(w)\xi(z)$ by the residue theorem. Putting $z=t-w$ gives $c(w)=-\xi(w)$ since $\xi(t-w)=1/\xi(w)$ by the divisor and leading terms. Put $w=z$. For the second, $\sigma(2z)/\sigma(z)^4=-\wp'(z)$ by its ellipticity, divisor and leading term. Substitute $\wp(z)=e_0+1/\xi(z)$ into the cubic to obtain (4).

Set $h(z)=\max(|\sigma(z)|_p,|\theta(z)|_p)>0$. After dividing both values by one of maximal norm, the two expressions on the right of (4) cannot both vanish on reduction. If the fourth powers agree, both are units and their squared ratio is $\pm1$, so vanishing of the second would force $A^2=\pm8$ on reduction. This contradicts the unit discriminant. Consequently $h(2z)=h(z)^4$. Also $G=\phi\theta^3$ is entire and $|G(z)|_p\le h(z)^3$ by the monic equation (2) after clearing $\theta^6$.

Any degree $m$ section $F$ has
$$
 F/\theta^m=P(\xi)+\phi R(\xi),
 \quad 2\deg P\le m,\quad 3+2\deg R\le m
 \tag{5}
$$
with missing terms allowed. Subtract the top pole using the monomials of pole orders $2,3,4,\dots$ at $t$. An elliptic function with just a possible simple pole is constant. Thus $|F|_p/h^m$ is bounded independently of $z$ by the maximum coefficient norm in (5).

For nonzero $a\in\mathcal O_K$, both $\theta(az)$ and $\sigma(az)^2$ are sections, of degrees $N$ and $2N$, by the multiplier computation. Thus $h(az)/h(z)^N$ is bounded. Doubling raises it to its fourth power, hence the ratio is at most 1 everywhere. For torsion $y$, set
$$
 D_y(z)=\left|\exp\left(-\frac{\pi(z\bar y+|y|^2/2)}{\operatorname{area}\Lambda}\right)\right|_p
 \frac{h(z+y)}{h(z)} .
$$
If $ny\in\Lambda$, the $2n$-th powers of the twisted translates of both sections of degree one, $\sigma$ with its own multiplier and $\theta$, have the multiplier of $\theta^{2n}$. This follows by cancellation of the translation phase raised to $2n$. Hence $D_y$ is bounded. Changing $y$ by a period changes the inside factors only by signs and a phase $\exp(\pm\pi i E(y,\lambda))$, a root of unity since $y$ is torsion and $E$ is the integral alternating form. The bounds for $D_{2^j y}$ are therefore uniform in $j$. Since $D_y(z)^4=D_{2y}(2z)$, we get $D_y\le1$.

If $|F(z)|_p\le h(z)^m$, both polynomials in (5) are integral. To see it, choose integral $x$ with arbitrary residue avoiding the finitely many roots of the reductions of the nonzero polynomials $P,R$ after normalization by their maximal coefficients, and those of $4x^3+A^2x^2+4x$. The latter polynomial has at least one unit coefficient by the unit discriminant. We can choose $x$ in the embedded complex field since its residue field is infinite. At both points with $\xi=x$, the two values of $\phi$ are integral by (2) and differ by a unit by choice of $x$. Here $h=|\theta|_p$, so subtraction gives $|R(x)|_p\le1$ and then $|P(x)|_p\le1$. These evaluations attain their coefficient maxima.

By (2), $\xi\in O[[\phi]]$ by recursively solving for $\xi$ at zero, and this ring is closed under $d/dz$. We have proved
$$
 \phi(az)\in O[[\phi]],\qquad
 \frac{\theta(az)}{\theta(z)^N}\in O[[\phi]]^\times,\qquad
 \frac{(U_y\theta)(\bar a z)}{\theta(z)^N}\in O[[\phi]]
 \quad(ay\in\Lambda).
 \tag{6}
$$
For the first apply the section estimate to $G(az)$ and divide by the cube of the second unit. For the last, the extra multiplier for the shift vanishes by $E(\bar a\lambda,y)=E(\lambda,ay)\in\mathbb Z$. The bounds used in (6) follow from the two height inequalities.


## 3. One variable and the exact exceptional degrees

Write $L=-\log\theta$ as a formal series. We have
$$
 L(0)=L'(0)=0,\qquad L''=c_2+\xi,\qquad \sqrt{-d}\,c_2\in O .
$$
The second derivative is elliptic with principal part $(z-t)^{-2}$, giving the middle equality. The logarithmic derivative of the unit in (6) and its derivative belong to $O[[\phi]]$. Thus $(N-a^2)c_2$ is integral. Subtract the cases $\eta,\bar\eta$.

Let $\zeta$ run over the $(q-1)$-st roots of unity. By passage to coefficientwise limits in (6),
$$
 \phi(\zeta z)\in O[[\phi]],\qquad
 \exp(\zeta^{p+1}L(z)-L(\zeta z))\in O[[\phi]]^\times .
 \tag{7}
$$
Indeed at an inert prime the quadratic integers modulo $p$ give $\mathbb F_{p^2}$ with conjugation the $p$-power, and at the ramified prime the residue field is $\mathbb F_p$ with conjugation trivial. Lift the reduction of $\zeta$ and take $q^j$-th powers of the lift. The two conjugate sequences tend to $\zeta,\zeta^p$ by the binomial theorem applied to a unit congruent to one. Integrality in $\phi$ is closed coefficientwise by the formal inverse substitution.

For a series $F$ let $[F]_i$ retain degrees congruent to $i\bmod Q$. Put $T=[\phi]_1$. By averaging $\zeta^{-1}\phi(\zeta z)$, $T\in O[[\phi]]$, and its linear coefficient is 1. Thus $O[[T]]=O[[\phi]]$. Also
$$
 \exp(L-[L]_{p+1})\in O[[T]]^\times .
 \tag{8}
$$
Take the product of the units in (7) to powers $\zeta^{-(p+1)}/Q\in\mathbb Z_p$. These powers preserve integrality by the binomial series, since the constants are 1. Finite root orthogonality gives (8). This uses the integral powers in $\mathbb Z_p$, without exponentiating an arbitrary integral logarithm.

Write $Z$ for the formal inverse of $T$, and choose $a=p$ in the inert case or $a=\sqrt{-d}$ in the ramified case. Then $N=q$ and $v(a)=\omega$. Equivariance under $\zeta$ shows
$$
 Z(X)=X+\sum_{i\ge1}z_i X^{1+iQ},\qquad Z'\in O[[X]] .
$$
The derivative assertion follows because $T'$ is integral in $T$ with constant 1. The series $g(X)=T(aZ(X))$ is integral by (6) and has coefficient $(a-a^q)z_1$ at $q$. Thus $v(z_1)\ge-\omega$. This bound alone suffices below for (1).

**Optional exact height for the reverse test.** In fact $v(z_1)=-\omega$. The even section $\sigma(az)^2$ of degree $2q$ yields
$$
 \sigma(az)^2/\theta(z)^{2q}=P(\xi(z)),\qquad P\in O[X],\quad\deg P\le q.
$$
The odd difference of $\phi$ at $z,-z$ makes the second summand of (5) vanish. At $t$ the coefficient of degree $q$ is $\sigma(at)^2/\sigma(t)^{2q}$, since $\theta(t)=0$ and $\xi=\sigma^2/\theta^2$. Both choices of $a$ act as the identity on the two-torsion, and $h(at)=h(t)^q$. To see the latter, double and use $h(\lambda)=|\exp(\pi|\lambda|^2/(2\operatorname{area}\Lambda))|_p$ at periods. Hence the leading coefficient is a unit. In coordinate $X=T(z)$ the left side equals $\xi(Z(g(X)))$ times an integral unit. The right side has order at most $2q$ on reduction since $\xi(Z(X))$ has order 2 with unit leading term. Thus $g$ has a unit coefficient by degree $q$. The linear coefficient $a$ has positive valuation and the next possible degree is $q$, proving the assertion.

Take $\varpi^Q=-1/z_1$ with this exact height, and $\pi_0=\varpi^Q$. If using only the lower bound on $v(z_1)$, take any $\varpi$ of valuation $\rho$. The inverse series of $Z(\varpi X)/\varpi$ is
$$
 S(X)=T(\varpi X)/\varpi\in O[[X]],\qquad
 S+\varpi^Q z_1 S^q\equiv X\pmod{\pi_0}.
 \tag{9}
$$
In the exact-height case the coefficient in (9) is $-1$. Indeed the terms $i\ge2$ of the scaled $Z$ have valuation at least $i\omega-v_p(1+iQ)\ge\omega$. For $2\le i<p$ this follows modulo $p$. For $i\ge p\ge13$, use $v_p(1+iQ)\le e+\log_p(i+1)\le(i-1)\omega$. The last bound holds at $i=13$ for $p=13$ and both $e$, and the right-hand slope dominates thereafter. Inverting a tangent-to-identity integral series is integral by coefficient recursion.

Let $F=L-c_2z^2/2$, $m(X)=F(Z(X))$, $u(X)=F'(Z(X))$. Then
$$
 m'=uZ',\qquad u'=\xi(Z)Z'\in O[[X]],\qquad u(0)=0 .
$$
Set $\kappa_0=\varpi^{p+1}/p$, with $v(\kappa_0)=1/(p-1)-\omega$. We claim
$$
 \kappa_0^{-1}[m]_{p+1}(\varpi X)
 \equiv b_1X^{p+1}+b_2X^{p+q}\pmod{\pi_0}
 \quad\text{in }O[[X]],\quad b_2=0\text{ if inert}.
 \tag{10}
$$
For details, $m$ has no terms up through degree two, so the possible degrees are $D=p+1+iQ$, $i\ge0$. In $[X^{D-1}]uZ'$ index the contributing coefficient of $Z'$ by $jQ$, so $h=D-1-jQ=p+(i-j)Q\ge1$. Since $u'$ is integral, $v(u_h)\ge-v_p(h)$. The coefficient of $Z'$ at $Q$ has valuation at least $e-\omega=\omega$, with all others integral. Hence each summand in the scaled coefficient has valuation at least
$$
 1+i\omega-v_p(D)-v_p(h)+\omega 1_{j=1}. \tag{11}
$$
At $i=0$ this is nonnegative. At $i=1$ the first denominator has valuation 1 and the second is a unit except when $j=1$, in which case $h=p$. Thus the bound is at least $\min(\omega,2\omega-1)$, which is $\omega$ in the inert case. For $2\le i<p$ the first denominator is a unit, and the second can be divisible by $p$ only when $j=i$, giving valuation 1. Here $0\le j\le i+1$. For $i\ge p$, both arguments are smaller than $(i+2)p^e$, so their valuation sum is at most $2e+2\log_p(i+2)\le1+(i-1)\omega$. Again check $i=p=13$ and compare slopes. This proves (10).

At an inert prime the first coefficient is a unit. Indeed $q>p+1$ and
$$
 b_1=p[z^{p+1}]F=[z^{p-1}]\xi/(p+1)
$$
when $b_1$ is chosen as the actual coefficient. Every series in $O[[T]]$ has integral coefficients in $z$ through degree $p$, since $T=z+O(z^q)$. Its derivative has zero coefficient at $z^{p-1}$ modulo $\mathfrak m$. Suppose that $[z^{p-1}]\xi$ were nonunit. By (2),
$$
 (\xi^a\xi')'=(4a+6)\xi^{a+2}+(a+1)A^2\xi^{a+1}+(4a+2)\xi^a .
$$
Starting with $1,\xi$, induction up to $a=(p-5)/2$ would give zero at $z^{p-1}$ modulo $\mathfrak m$ for $\xi^{(p-1)/2}$, impossible. Each $4a+6$ here is an even positive integer below $2p$, hence a unit.

Since $Z(\zeta X)=\zeta Z(X)$, substitution by $Z$ respects the congruence projections. On substituting $S$ into (10) we find
$$
 \Psi_0(X)=\kappa_0^{-1}[L]_{p+1}(\varpi X)\in O[[X]],\qquad
 \Psi_0\equiv b_0X^2+b_1S^{p+1}+b_2S^{p+q}\pmod{\pi_0}.
 \tag{12}
$$
The quadratic term occurs only at $p=d$, where $v(c_2)\ge-1/2$ and $v(\varpi^2/\kappa_0)=1/2$, so it is integral. By (6), (8) and $T(\varpi X)=\varpi S(X)$, for $p\nmid n$ and $ny\in\Lambda$ we have
$$
 (U_y\theta)(\varpi X)
 =\exp(-n^2\kappa_0\Psi_0(X/n))V_y(X),\qquad V_y\in O[[X]] .
 \tag{13}
$$
This argument does not divide by the constant term of a translated theta function. In particular zeros of a torsion translate pose no problem.

## 4. The full frame and all null-cone tests

Write $z_{\tau i}=(b/n)\overline{\Phi_\tau(w_i)}$, mapped to $O$ as before. In $O/\pi_0$ we have
$$
 \sum_i z_{\tau i}^{p^j}z_{\tau'i}
 =(b/n)^{p^j+1}M\,1_{\tau'=\sigma_j(\tau)}
 \quad(j\text{ active}).
 \tag{14}
$$
Indeed at the inert prime an odd Frobenius power cancels conjugation on the quadratic factor. At $p=d$ the two roots coincide modulo $\sqrt{-d}$, which generates the same ideal as $\pi_0$. On a cyclotomic generator the exponent is $-p^j$ in both cases. This computation extends to integral elements and $p$-unit denominators. For precision, the order generated by the quadratic integers and $\zeta_{N_1}$ is already maximal locally here. The relative cyclotomic polynomial has full degree by disjointness since $d\nmid N_1$ and the quadratic field ramifies at $d$. Its discriminant is a unit at $p$ by separability of $X^{N_1}-1$ modulo $p$, and the relative trace pairing then includes every integral element in this order locally. Thus the congruence is in $O/\pi_0$, including at the ramified prime. Apply the tight-frame equality to obtain (14).

Let $Y_{ic}=\sum_\tau z_{\tau i}L_{\tau c}$. In the ring $O/\pi_0$ truncated through degree $B$ we have
$$
 \sum_{i,c}Y_{ic}^{p^j+1}=0
 \quad(j\text{ active}),
$$
by (14), (1) and the absence of constants for larger $j$. For any $a_1,a_2\ge0$ whose absolute difference is active, it follows that $\sum_{i,c}Y_{ic}^{p^{a_1}}Y_{ic}^{p^{a_2}}=0$ by raising the relation for that difference to $p^{\min(a_1,a_2)}$. This needs no reducedness of the quotient ring.

By (9), $S(Y)$ is a linear combination of $Y^{p^{ej}}$ with coefficients independent of $i,c$ in this quotient. Iterate the equation until the remainder is zero by truncation. Thus the sums over $i,c$ of $S(Y_{ic})^{p+1}$ and $S(Y_{ic})^{p+q}$ vanish. Each pair of exponents has active difference. The quadratic term at the ramified prime is covered by $j=0$. Consequently (12) gives
$$
 \sum_{i,c}\Psi_0(Y_{ic})=0\pmod{\pi_0}
$$
through degree $B$. Each coefficient in the exponent of the product (13) therefore has valuation at least $1/(p-1)$. The factorial denominator in its $a$-th exponential term has valuation at most $a/(p-1)$, and terms of order $>B$ cannot contribute. This proves (1)'s conclusion.

For the converse assertion put $L=X$, $\Psi=\sum_{i,c}\Psi_0(Y_{ic})$, $\kappa=-n^2\kappa_0$. At an inert prime use the exact-height choice in (9), so $S(X)=\sum_{j\ge0}X^{p^{2j}}$ modulo $\mathfrak m$. Differentiating (12) gives
$$
 \partial_{\tau' c}\Psi \equiv
 b_1 M\sum_{\substack{\tau,\ j\ge1\text{ odd}\\\sigma_j(\tau)=\tau'}}
 (b/n)^{p^j+1}X_{\tau c}^{p^j}\pmod{\mathfrak m}.
$$
For each pair $(\tau,j)$ in this sum the monomial is distinct, and $b_1,M,b/n$ are units. This identifies the support of $\partial_{\tau' c}\Psi$. There is no corresponding assertion for $\partial_{\tau' c}\Theta$. In particular the integral factor $V$ in the translated product can have nonunit constant term. This proves Theorem 1.


## 5. A direct standard-vacuum reduction at nonsplit primes

The result in this section is the $\delta=1$ specialization at nonsplit $p$. It applies to the all-positive standard space in the project, including the standard Hom space used by the kernel, with the finite Heisenberg action and real Gaussian vacuum of that model. The following argument avoids the general existence theorem for tight frames at a prescribed length and the surjectivity of the finite-part map onto sections. Its input from the standard real and finite model is listed explicitly. Use $h$ coordinates and put $J=N_1$, $f=[E:K]$, $a_\infty=\sqrt{2\pi/\sqrt d}$, $\Lambda=\Omega_0\mathcal O_K$ for the one-dimensional CM lattice. In Fock coordinates set
$$
 r(\gamma)_{\tau c}=a_\infty\Phi_\tau(\gamma_c),\qquad
 I=E\cap\alpha\widehat{\mathcal O}_E,\qquad L=r(I^h)
$$
where $\alpha$ is the project's lattice idele. We use its defining ideal conditions $I\supset\mathcal O_E$, $I\bar I=\mathfrak D_{E/K}^{-1}$, $I_p=\mathcal O_{E,p}$ at $p\nmid J$. These follow from the inverse relative different components on the chosen side of the ramification over $J$, and component 1 on the opposite side. Only the displayed conditions on the ideal enter the proof.

Write $B(u,z)=\sum\bar u_i z_i$, $\mathcal E(u,z)=\operatorname{Im}B(u,z)/\pi$, and set
$$
 \mathcal U_u F(z)=e^{-B(u,z)-B(u,u)/2}F(z+u).
$$
Use the following conventions of the standard model, as in `Lib/Weil/Construction/FockThetaFunctions` and `New/Curve/IntegralVacuum`.

* The scaled vacuum has an entire function $F$ with $\mathcal U_l F=\chi(l)F$ on $L$, $\chi(l)^2=1$. The finite translates by $\alpha^{-1}\gamma$ of this vacuum have entire functions $\mathcal U_{-r(\gamma)}F$ up to roots of unity. The power series for a jet of scale $C$ is the Taylor series at $Cz$.
* For every rational $\gamma$, $(\mathcal U_{-r(\gamma)}F)(0)$ is integral at the chosen embedding. This is the finite-value normalization in the choice of `vacuumScale`, applied coordinatewise. Precisely, in rank $h$ the scaled vector is $\mathrm{vacuumScale}^h$ times the vacuum, and its values at finite points factor as the product of $h$ normalized rank-one values. Integrality of each rank-one value is an input from the choice in `New/Curve/IntegralVacuum` and `New/Curve/ConjugateGenerator`. We retain the existence of this normalization and the factorization in the standard model.

To see the translation convention, in the adelic lattice model the real function is the section value divided by $\exp(-B(z,z)/2)$. Move the rational vector with components $(r(\gamma),\alpha^{-1}\gamma)$ across the section by lattice invariance. Its real part subtracts $r(\gamma)$, the quotient of Gaussians supplies $\exp(\operatorname{Re}B(r(\gamma),z)-B(r(\gamma),r(\gamma))/2)$, and the real Heisenberg factor supplies $\exp(i\operatorname{Im}B(r(\gamma),z))$. The extra finite semicharacter in `finHeisOp` is a root of unity. Its square is 1 on integral vectors since twice its additive argument is integral in the self-dual finite normalization. The integral finite vectors fix the vacuum under the normalized action. These model laws suffice, including for a zero function, in which case every bound below is immediate.

### The projection formula

The alternating form $\mathcal E$ on $L$ is unimodular. Indeed
$$
 \mathcal E(r(u),r(v))
 =\frac{2}{\sqrt d}\operatorname{Im}\operatorname{Tr}_{E/K}
         \sum_c\bar u_c v_c .
$$
On $\mathcal O_K$ this functional is the coefficient of $\eta$, and pairing against all of $\mathcal O_K$ detects exactly $\mathcal O_K$ even on $K$, since the two tests $1,\eta$ have determinant a unit. Thus trace duality and $I\bar I=\mathfrak D_{E/K}^{-1}$ give exactly $I^h$ for the dual module. Here it suffices to check a rational vector since the integral dual of a lattice with a nondegenerate rational form is contained in its rational span.

A fixed system of multipliers on $L$ admits at most a one-dimensional space of entire sections of this form. Here is a proof. Choose a symplectic basis $a_j,b_j$ by splitting off successive integral pairs of pairing one and their orthogonal complements. The $a_j$ are a complex basis since their real span is isotropic and $\mathcal E(u,iu)>0$ for $u\ne0$. In these coordinates the matrix $H$ of $B$ is real symmetric positive definite. The periods $b_j$ have columns $Z_j$ with $H\operatorname{Im}Z=\pi I$. Multiply a section by $\exp(-z^t H z/2)$ and then by a linear exponential removing its constant $a_j$ multipliers. The result is periodic in every coordinate, so has a Laurent expansion in $e^{2\pi i z_j}$. Under $z\mapsto z+Z_j$ its factor is a fixed nonzero constant times $\exp(-2\pi i z_j)$, by the formula for $H\operatorname{Im}Z$. Thus each Fourier coefficient determines both its neighbors in each coordinate. This proves the claimed upper bound.

Take the $J$ powers $w_i=\zeta_J^i$ each repeated $J$ times, and denote the resulting repeated list by $i$. By the geometric series identity it is a tight frame of length $J^2$. Define
$$
 A_{ic}(z)=\frac{\Omega_0}{J a_\infty}
                \sum_\tau\overline{\Phi_\tau(w_i)}z_{\tau c},
 \qquad S(z)=\prod_{i,c}\theta(A_{ic}(z)).
$$
The sum of the pulled-back one-dimensional forms $\pi\bar u v/\operatorname{area}\Lambda$ is $B$ by orthogonality and $\operatorname{area}\Lambda=|\Omega_0|^2\sqrt d/2$. Consequently translations $\mathcal U_u S$ are exactly the products with factors twisted by $A_{ic}(u)$. In particular $S(0)=1$. At $l=r(\lambda)\in L$ each
$$
 A_{ic}(l)=\frac{\Omega_0}{J}\operatorname{Tr}_{E/K}(\lambda_c\bar w_i)
 \in J^{-1}\Lambda
$$
by $w_i\in I$ and the relative trace pairing. Set $D=2J$. The multipliers on $D L$ of both $S$ and $F$ are trivial. For $S$ the arguments at such periods lie in $2\Lambda$, and for $F$ take powers of its integral shifts.

On functions invariant under $D L$, the operators $\chi(l)^{-1}\mathcal U_l$ form a representation of $L/DL$. The product law for $\mathcal U$ has scalar $\exp(\pm\pi i\mathcal E(l,l'))$, cancelled by the multiplier law. We can assume $F\ne0$ to infer that law. The commutator of two shifts is $\exp(2\pi i\mathcal E(u,v))$ in the order $\mathcal U_u\mathcal U_v\mathcal U_{-u}\mathcal U_{-v}$. By unimodularity every character of $L/DL$ is obtained by commuting with some $\mathcal U_{u}$, $u\in D^{-1}L/L$. Let $P_u$ denote the corresponding character projection, with sign chosen so that $\mathcal U_u F$ is in its range. Each projection is an average over $L/DL$ with roots of unity as weights. Its denominator $D^{2fh}$ is a $p$-unit.

By the dimension bound above applied after shifting back, $P_u S=c_u\mathcal U_u F$. Now $1=S(0)=\sum_u c_u(\mathcal U_u F)(0)$ gives the exact identity
$$
 F=\sum_u(\mathcal U_u F)(0)\,\mathcal U_{-u}P_u S .
 \tag{15}
$$
In particular there is no division by a theta constant or by the value of an unknown projection. The coefficients in (15) are integral because each $u$ is a rational shift, so $(\mathcal U_u F)(0)$ is integral by the finite-value input, and each weight in $P_u$ is a root of unity divided by a $p$-unit. No assertion about $v(c_u)$ is needed. All composition phases between rational shifts are roots of unity since $\mathcal E$ takes rational values there.

### From the vacuum to every standard jet

In `standardData` at $\delta=1$ the allowed finite shift $x$ is integral above $p$. A parameter which is a unit at every place over $p$ gives exactly this same local shift condition. In particular this covers $\pi_G$ when $p\nmid g_0g_1$. There is no reduction here for a parameter noninvertible over $p$. Find $\gamma$ with $\alpha^{-1}\gamma-x$ integral everywhere by prescribing the finitely many principal parts in the fractional ideal lattice $I^h$, using the Chinese remainder theorem after clearing denominators. Thus $\gamma$ is integral above $p$. The two shifted vacua differ by a root of unity. Applying $\mathcal U_{-r(\gamma)}$ to (15) makes each argument a CM torsion translate of order prime to $p$, since every resulting shift belongs to $r(\gamma)+D^{-1}L$ up to sign and the displayed trace denominator $J$ is a $p$-unit. More explicitly, some integer $n'$ prime to $p$ puts $\gamma$ in $I^h$ after multiplication, and $n'DJ$ works for all the translates.

Evaluate at $Cz$ with $C=c\cdot\mathrm{jetScale}$, $\mathrm{jetScale}=\mathrm{periodFactor}\,a_\infty/\Omega_0$. This gives exactly the theta products of Theorem 1 with
$$
 b=c\cdot\mathrm{periodFactor}/J .
$$
Thus the standard jet at a nonsplit place is an integral linear combination of these products whenever $v(c\cdot\mathrm{periodFactor})\ge0$. This proves the nonsplit specialization of the transfer in `New/Curve/ConjugatesOfJets.norm_jetSeries_le` relative to the standard model and vacuum normalization stated above. For the actual use one needs the period factor to be a unit at $p\nmid J$, from the character and period normalizations. This calculation does not address the distinct bad-denominator construction at primes dividing $J$.

**Consequence for the marked chain.** The null test in Gauge §9 applies term by term to this finite combination. Linearity and the ultrametric inequality give the same common charged bound for every allowed datum, since the argument of Theorem 1 used only the chosen prime and the charge constraints. No change of the integral preimages, selected tags, or rational scale is made.


### Stability and the scale at $p$

Here are two local checks using the model normalization. A finite idele $x$ integral invertible above $p$ has $v(\chi_{\mathrm{fin}}(x))=0$ for the project splitting character with the half-norm removed. Indeed choose a positive power principal at the level of ideals, say $x^n$ generates $(y)$. The finite components of the quotient by $y$ are units. The principal-idele law and the infinite type give
$\chi_{\mathrm{fin}}(x)^n=\prod_\tau\Phi_\tau(\bar y)$
up to a root of unity, since any finite character on the compact units has finite image. Each conjugate of $y$ is a $p$-unit. Existence of the power follows by the same bounded-index argument as in §2, replacing a disk by a box in the full embedding space and using the product of the embeddings to bound the norm. This proof works for arbitrary integer weights in place of weight one. Thus the $\mathrm{vacuumRoot}$ defined by raising $\chi_{\mathrm{fin}}(\alpha)^{-1}$ to the $1/f$ power is a $p$-unit at $p\nmid J$. The divisor $u_0$ in `New/Curve/PeriodDefs` is the chosen Chowla–Selberg scalar from `Lib/CM/FormalGroup/FormalHeight.CMLattice.chowla_selberg`. We retain its global existence, including the clause that it is a unit at every finite embedding. The local argument does not establish its simultaneous archimedean formula. Given that choice, $\mathrm{periodFactor}=\mathrm{vacuumRoot}/u_0$ is indeed a unit.

Let $L_f$ be the standard integral finite lattice, $g$ a finite unitary element integral invertible over $p$, and $D_g=L_f\cap g^{-1}L_f$. For (16) work in the finite Heisenberg factor with the real vacuum held fixed throughout. The one-dimensionality below concerns precisely this factor. Use the finite lattice model with normalized translations $R_y$ fixing the vacuum for $y\in L_f$ and intertwining $R_y\mapsto R_{gy}$. The normalized operator on its vacuum is
$$
 \omega(g)f_0=\frac{\Delta(g)}{[L_f:D_g]}
                  \sum_{y\in L_f/D_g} R_{gy}f_0,\qquad
 \Delta(g)=\chi_{\mathrm{fin}}(\det \lambda),\qquad \lambda L_f=D_g .
 \tag{16}
$$
In fact the mean on the right before multiplication by $\Delta(g)$ is projection onto the $gL_f$-fixed line. The vacuum line is one-dimensional since translations distinguish distinct cosets by the perfect commutator pairing, and the functions supported on $L_f$ with the prescribed multiplier form a single line. The orbit vector in the mean is constant on the indicated cosets. We retain unitarity of the model and its vacuum coefficient normalization. The projection scalar is $1/\Delta(g)$ by the defining normalized vacuum coefficient $\langle f_0,\omega(g) f_0\rangle=1/\overline{\Delta(g)}$ for the unit vacuum and inner product linear in the second variable. This proves (16), also for a scaled vacuum. The index is prime to $p$, and $\lambda$ can be chosen integral invertible there, by local elementary divisors. Every $gy$ in (16) is integral above $p$. Translation of a generator of standard data accordingly stays in the same integral span, since finite phase factors are roots of unity and $g$ preserves the allowed local translations. Determinant characters in the pair action at integral invertible elements likewise have unit values by the integer-weight argument. This verifies standard-data stability on that model.

## 6. Split transfer without a spherical eigenbasis

At a marked pair choose the split field of residue cardinality $Q_\lambda=p^{2h}$. This section uses only the split matrix model, with the Haar measure of a maximal compact equal to 1. Denote the residue cardinality by $Q_*$ and a uniformizer by $\pi$. The source rank is $n$, the target rank $n'=n+k$. Write $\mathsf T_i^{n}$ for the unnormalized operator of $\operatorname{diag}(\pi I_i,I_{n-i})$ and
$$
 \mathcal H_n(Y)=\sum_{i=0}^n (-Y)^i Q_*^{\binom i2}\mathsf T_i^n .
$$
Let $\alpha_0,\beta_0$ be the source-space and target-space characters in the pair model, unramified at the split place. The model input for the local vacuum is the characteristic function of integral $n'\times n$ matrices, possibly tensored with any off-place datum. The action is
$$
 \omega(g,h')f(X)=
 \alpha_0(\det h')\beta_0(\det g)^{-1}
 |\det g|^{n'/2}|\det h'|^{-n/2} f((h')^{-1}Xg).
 \tag{17}
$$
Here $|\pi|=Q_*^{-1}$. These half-powers are forced by the Jacobian of $X\mapsto (h')^{-1}Xg$ for a unitary action, with the prescribed twists. Compare `Lib/Weil/DualPair/PairSumNegation.pairWeil_name_on`. Let $\mathcal B$ be any bilinear pairing satisfying
$$
 \rho(h')\mathcal B(f,v)=\mathcal B(\omega(g,h')f,\pi_S(g)v)
$$
on the required orbit. We take equivariance, the local realization (17) and the splitting of the input as this vacuum times the off-place datum as hypotheses. For the marked application each chosen support point must have this realization, with the same unramified characters on the pair, and every intervening lift must obey this equivariance. These are precisely the model and compatibility requirements used before (18). The identity requires no simultaneous diagonalization.

**Theorem 2.** For spherical $v$, $\mathcal B(f,v)$ is spherical and, putting
$A=\alpha_0(\pi)Q_*^{n/2}$ and $B'=\beta_0(\pi)Q_*^{n'/2}$, we have
$$
 \mathcal H_{n'}(Y)\mathcal B(f,v)=
 \prod_{l=0}^{k-1}(1-Q_*^l A Y)
 \mathcal B(f,\mathcal H_n(Q_*^k A Y/B')v).
 \tag{18}
$$

To prove this choose, for each dimension-$i$ residue subspace $U$, an integral matrix $\gamma_U$ having kernel $U$ on reduction and elementary divisors $1,\pi$ with $\pi$ repeated $i$ times. They exist by lifting a basis of the residue space. Such matrices represent left cosets, since the lattice $\gamma_U^{-1}\mathcal O^n/\mathcal O^n$ is $\pi^{-1}U$ modulo $\mathcal O^n$ and determines the left coset. Thus $\gamma_U^t$ represent right cosets, as do the $\gamma_U^{-1}$ in the inverse double coset. Use the same construction at rank $n'$.

On the target use the representatives $\gamma_U^t$. Each summand of (17) vanishes outside integral $X$. For integral $X$ of reduction rank $j$ its value is $A^i$ if all columns reduce inside $U^\perp$ and zero otherwise. On the source use $\gamma_U^{-1}$. This gives $(B')^i$ if $U$ lies in the residue kernel of $X$, and zero otherwise, again with support on integral $X$. Both statements follow from the corresponding intermediate lattices between $\pi\mathcal O^s$ and $\mathcal O^s$. The numbers of valid subspaces are the Gaussian binomials of $n'-j$ and $n-j$, respectively.

For an $a$-dimensional residue space the sum over subspaces of $(-Z)^{\dim U}Q_*^{\binom{\dim U}2}$ is $\prod_{l<a}(1-Q_*^l Z)$. Indeed divide the subspaces by containment in a fixed hyperplane. Each $(i-1)$-dimensional intersection admits $Q_*^{a-i}$ extensions outside it, giving the recurrence of this product. Thus the target-side vacuum polynomial at $X$ factors as
$$
 \prod_{l<n'-j}(1-Q_*^l A Y)
 =
 \prod_{l<k}(1-Q_*^l A Y)\prod_{l<n-j}(1-Q_*^l Q_*^k A Y).
$$
The second product is precisely the inverse-source polynomial evaluated at $Q_*^k A Y/B'$. Apply the pairing. By equivariance $\mathcal B(\omega(\gamma_U^{-1},1)f,v)=\mathcal B(f,\pi_S(\gamma_U)v)$. The latter sum is the ordinary source Hecke sum after pairing, since $\mathcal B(f,\pi_S(g)v)$ is bi-invariant under the compact groups by sphericity and (17). Its left-coset and right-coset sums agree by transpose and equal counts. Target sphericity follows directly from (17). This proves (18), keeping track of the inverse on the source.

### Integral transfer with a monic top term

In the marked chain $n_a=n_0+a k$ with $k=5r_0+1$, all ranks even. For each arrow both space characters in (17) are the same base change $\chi_{a+1}$, since the rank twist adds half the even rank as an exponent of the splitting character on the unitary determinant. Base change doubles that exponent and cancels the inverse rank factor. This is the identity in `New/Seesaw/LiftCharacters.spaceChar_rankTwist`. At the marked pair the character is a $p$-unit by the weight balance of Gauge §4. In detail the two fibers are matched by the odd-power map on the tops, neither contains a thick place, and the numerical weights on the two fibers coincide. Consequently the two valuations in the quotient of conjugate determinants cancel. Thus the source polynomial parameter in (18) is $Q_*^{k/2}Y$.

Fix $j<m$ and let $C_e$ be the first $e$ lifts with the original datum. Write $r=\lceil\log_p m\rceil$. For the spherical input, apply (18) successively to obtain
$$
 \mathcal H_{n_{j+1}}(Y)C_{j+1}
  =P(Y) C_{j+1}\mathcal H_{n_0}(p^{h(n_{j+1}-n_0)}Y),
\qquad
 P(Y)=\prod_{a\le j}\prod_{l<k}
 (1-Q_*^l p^{h n_j}\chi_{a+1}(\pi)Y).
 \tag{19}
$$
In the product $n_a+(n_{j+1}-n_{a+1})=n_j$. The identities hold on all support points with these same coefficients.

Here is a saving in the denominator allowance. Define
$$
 c_i=(-1)^{r+i} Q_*^{\binom i2-\binom r2}[Y^{r-i}]P(Y)^{-1}
 \quad(0\le i\le r).
$$
Then $c_r=1$ and
$$
 v(c_i)\ge h(r-i)(n_j-r-i+1)\ge0
$$
since $2r\le n_0$. Indeed the degree-$s$ coefficient of the reciprocal of $P$ has valuation at least $h n_j s$ by the geometric series. Extract degree $r$ in (19) after division by $P$ and multiply by $(-1)^rQ_*^{-\binom r2}$. This gives the exact transfer
$$
 \sum_{i\le r} c_i\,\mathsf T_i^{n_{j+1}} C_{j+1}
 =p^{h(n_{j+1}-n_0)r}\,C_{j+1}\mathsf T_r^{n_0}.
 \tag{20}
$$
Thus the allowance $h(n_{j+1}-n_0)r$ suffices in place of $rf(n_m+r)$ at this mark and stage. Multiplying the coefficients by the surplus power of $p$ recovers the literal older allowance. The top coefficient is a unit before this optional adjustment. There is no change to the original source Hecke operator and no additional determinant charge. Distinct supported pairs commute, so (20) can be used one mark at a time on the entire support.

## 7. A weaker sufficient rank target for the single rebase

The all-data S3 predicate is stronger than needed for the single-rebase route of Synthesis §3. Here is a precise alternative. Set $X=\log x$, $T=10^6X$, $\ell=T^{12}$, $b=e^\ell$, $x_1=e^{T^2}$ and $\epsilon=1/(b x_1^2)$. Let $D,C$ be positive row and full-column dimensions with $C/D\le2$. Consider the actual translated ramified ranges in the Petersson space. Suppose that for each span already selected with uncovered fraction $u>\epsilon$, some further translate increases its rank by at least $Cu/2$. Greedy iteration selects a list of length $t$ with
$$
 D-n\le\epsilon D,\qquad
 tC/D\le 2(\ell+2T^2)+2 .
 \tag{21}
$$
Indeed $u'\le(1-C/(2D))u$ until stopping. The ceiling of $(2D/C)\log(1/\epsilon)$ steps suffices and the ceiling costs at most 2 in the normalized count.

A sufficient analytic test for the rank-gain assumption is a positive operator $M$ dominated by the mean $\overline P$ of the actual range projections with
$$
 \|M-(C/D)I\|_{\mathrm{HS}}^2\le\frac{\epsilon}{4}\frac{C^2}{D}.
$$
For the projection $Z$ onto the uncovered subspace, Cauchy–Schwarz gives $\operatorname{tr}(Z\overline P)\ge C(u-\sqrt{\epsilon u}/2)\ge Cu/2$. Some translate attains the mean or better and its trace lower bounds the dimension gained since every singular value of the projection of its range is at most 1. More generally one needs this average inequality only on the complements actually occurring in the iteration.

With the same height and common-family hypotheses as Synthesis (3), the completion cost divided by $D$ is at most $1.02\epsilon b^2x_1^2=1.02b\le1.02fa$. The local determinant term per row is $O(fa\ell)$ by (21) and the per-translate prices of Gauge and Local. The literal ordinary price $100fa\ell^{7/3}$ and the reciprocal price $4\cdot10^9fa\ell$ are already $fa\exp(o(X))$. Since $n/D\to1$, the same argument gives the sufficient one-rebase bound $m\cdot\mathrm{remainder}\le fa\exp(o(X))$. This observation relaxes the analytic burden for that endpoint only. It does not derive the mean inequality for the actual ranges or establish the stronger literal universal predicates.

## 8. Audit of what is left

* Theorem 1 and its reverse derivative test concern the exact CM theta products. The proof uses the defining CM lattice, sigma automorphy and normalization, the standard complex elliptic function theory outlined in §2, and the indicated arithmetic of the fields. It has no premise about a height of a formal group or any prime discrepancy. The projection in §5 proves the reduction at the nonsplit places on the stipulated vacuum model. The existence and global simultaneous normalization of that model, including its finite values, period unit and ordinary conjugate sizes, are independent inputs.
* Equation (20) proves the transfer from the split matrix action and equivariance for the actual pairings. Constructing the global Weil action with these local restrictions, the good joint data, their seesaw identity and the precise lattices for the branching maps still needs validation. Split bad-denominator and level-prime tests away from the CM nonsplit calculation are separate.
* For M48 the local determinant argument of Local and M48 on the integral ordered product is still needed. This note addresses its use in physical integrality. It makes no claim to a new Smith computation. The Schur coefficient law, the ordinary one-jet estimate, the short source family and the global S3 inputs are external to this chapter. See Vacuum, Mass, Unfolding and Sieve for the additional deductions in this volume and the lower inputs they retain. In the reciprocal direction the attachment, integral cup and patching hypotheses remain.
* These are paper deductions. The finite controls in `Marked_checks.py` are diagnostic. They do not certify the formal source, the geometric hypotheses, the full Step 4 supplier, or a terminal theorem.
