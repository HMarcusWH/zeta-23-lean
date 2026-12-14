# R002 visibility on the production smooth taper

## Result and scope

This is a **conditional visibility theorem for the actual zeta Gram**, with all ordinates and all multiplicities included. The local condition concerns only other significantly displaced pairs. It requires no spacing, simplicity, or bound on the number of on-line zeros beyond the established unit-interval estimate.

Use [Defs.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Defs.lean) with fixed valid parameters. Thus $0<\lambda\le1$, $w\ge1$ is fixed, $L=\lambda\log(T/(2\pi))$, $h=2\pi/L$, $d=\lfloor T/h\rfloor$, $\tau_k=T+kh$ for $0\le k<d$, and
$$
 \phi(u)=\varrho((L/2-|u|)/w).
$$
The profile satisfies the production $C^3$ conditions. Use $\widehat f(z)=\int f(u)e^{izu}du$. For a real vector $v$ let $W(z)=\sum_k v_k\widehat\phi(z-\tau_k)$. The complete zero-side quadratic form is
$$
 v^tG_z v=\sum_{\rho} m_\rho W(\gamma_\rho-i(\beta_\rho-1/2))^2,
 \qquad \rho=\beta_\rho+i\gamma_\rho. \tag{1}
$$
The square is bilinear. The points over a single ordinate reflected about the critical line give conjugate terms. The unit-interval bound $\sum_{y<\gamma_\rho\le y+1}m_\rho\ll\log(3+|y|)$ is the [local zero count](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/WeilEF/Effective.lean). We use no hypothesis about the off-line tail. The [R002 guide](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/research/RHRC/routes/R002_multi_probe/README.md) distinguishes this operator from the hard-window CCM specialization.

**Theorem.** Fix $\epsilon>0$, $0<\nu<1/2$ and an integer $q\ge1$. Choose $0<\eta<1/10$ so small that $(1-2\eta)(1+\epsilon)>1$. There is a fixed $R=R(\eta)$ such that the following holds for all sufficiently large $T$. Suppose a pair at ordinate $\gamma\in[(1+\nu)T,(2-\nu)T]$ has displacement $\delta>0$ with
$$
 \delta L\ge (1+\epsilon)\log\log T. \tag{2}
$$
Suppose at most $q$ **distinct pairs**, including this one, satisfy
$$
 |\gamma_\rho-\gamma|\le R,\qquad |\beta_\rho-1/2|\ge\eta\delta. \tag{3}
$$
Then the full production matrix satisfies
$$
 \lambda_{\min}(G_z/L)\le -c\exp((1-\eta)\delta L),\qquad
 \lambda_{\min}(G_z/(aL^2))\le -c\exp((1-\eta)\delta L)/L, \tag{4}
$$
where $a=L^{-1}\int\phi^2$ and $c>0$ is independent of the actual zero positions and multiplicities. Both bounds tend to minus infinity under (2). The arithmetic matrix has the same bounds by the existing zero-side identity.

Equivalently, if this matrix stays positive semidefinite along a sequence of such windows with a pair satisfying (2), the number of distinct pairs in (3) must tend to infinity. The proof does not show that (2) or (3) follows from an arbitrary off-line zero. In particular a fixed low zero cannot be kept inside the moving production band as $T$ tends to infinity.

## 1. Localization and the two freely chosen phases

Put $\kappa=\eta/16$, $n=\lfloor\kappa L\rfloor$, and let $b_n$ be the $n$-fold convolution of $\tfrac12\mathbf1_{[-1,1]}$. Write $B(z)=\sin(z)/z$ with $B(0)=1$. Thus $\widehat b_n=B^n$ and $b_n$ is supported on $[-n,n]$. For
$$
 s\in J=[(1-\eta)/2,(1-\eta/2)/2],\qquad \theta\in\mathbb R,
$$
consider
$$
 W_0(\gamma+z)=B(z)^n\cos(sLz+\theta).
$$
This is the transform of
$$
 f(u)=\tfrac12 e^{-i\gamma u}\left(e^{i\theta} b_n(u-sL)+e^{-i\theta} b_n(u+sL)\right).
$$
It is supported in the plateau $|u|<L/2-w$ for large $T$, obeys $f(-u)=\overline{f(u)}$, and $\|f\|_2\ll1$ by the convolution inequality. Section 3 converts this particular family into exact real grid vectors. We first work with the ideal response.

Take $R\ge4$ large enough that $\kappa\log(R/2)>3$. At $z=x-id$ with $|d|\le1/2$, one has $|B(z)|\le e^{|d|}$ and $|B(z)|\le 2/|x|$ for $x\ne0$. All points with $|x|>R$ therefore contribute in absolute value at most
$$
 C e^{L/2}(2/R)^{2n-4}
 \sum_{\rho:\,|x|>R}m_\rho |x|^{-4}=o(1),
 \qquad x=\gamma_\rho-\gamma,
$$
by the unit-interval estimate. This includes the negative ordinates and every off-window tail. Among $|x|\le R$, all points with $|d|<\eta\delta$, including the on-line bulk, cost in total
$$
 O_R(\log T\ e^{\eta\delta L})=o(e^{(1-\eta)\delta L}) \tag{5}
$$
by $2(n+sL)\le L$ and (2). All estimates are uniform in $s,\theta$.

## 2. A finite cluster, including coalescing points

For the pairs in (3) use the positive-displacement representatives $z_j=x_j-id_j$ relative to $\gamma$. Define
$$
 S(s)=\sum_j m_j B(z_j)^{2n}e^{2isLz_j},
 \qquad M(s)=\max_j m_j |B(z_j)|^{2n}e^{2sLd_j}.
$$
The target pair has $x=0$ and $B(-i\delta)=\sinh(\delta)/\delta\ge1$, so $M(s)\ge e^{(1-\eta)\delta L}$. We claim that
$$
 \max_{s\in J}|S(s)|/M(s)\ge c_0>0 \tag{6}
$$
uniformly at all sufficiently large $T$ for fixed $q$. An argument using only distinct frequencies separated by a fixed gap would not justify (6).

Suppose the left side tends to zero on some sequence. Pass to a subsequence with a fixed number of terms. Each log magnitude is affine in $s$, so the set on which any one is maximal is an interval. One term, relabeled 0, is maximal on an interval of length at least $|J|/q$. By taking a further subsequence there is a fixed open subinterval $J'$ on which it is maximal throughout. Divide $S$ by that complex term. Every summand of the resulting sum has modulus at most one on $J'$ and has the form
$$
 C_j e^{2isL(z_j-z_0)},\qquad
 C_j=\frac{m_j}{m_0}\left(\frac{B(z_j)}{B(z_0)}\right)^{2n}.
$$
Pass to subsequences for the following finite classifications. If $|L(d_j-d_0)|\to\infty$, the term tends to zero uniformly on compact subintervals of $J'$ by its exponential slope and the modulus bound at both sides. For bounded $L(d_j-d_0)$ the constants $C_j$ are bounded, so assume they converge. If $|L(x_j-x_0)|\to\infty$ in this second group, the term vanishes after integration against any smooth test supported in $J'$ by one integration by parts. For the remaining terms take $L(z_j-z_0)\to t_j\in\mathbb C$.

The limiting finite sum $\sum C_j^{\rm lim} e^{2ist_j}$ must vanish on $J'$ against all such tests, hence identically. But the coefficient of frequency zero is at least one. Indeed $|B(z_0)|$ stays bounded below since $m_0\ll\log T$, $M(s)\ge1$, $2sLd_0\le L/2$ and $n\sim\kappa L$. For $t_j=0$, analyticity on the compact rectangle gives $B(z_j)/B(z_0)=1+o(1/L)$. Its $2n$-th power tends to one, so $C_j^{\rm lim}$ is nonnegative real, with the reference term equal to one. Distinct complex exponential frequencies are linearly independent by the Vandermonde determinant. This contradiction proves (6).

Fix a maximizing $s$. The exact sum of the conjugate pairs in (3) for $W_0$ is
$$
 \tfrac12\Re\left(e^{2i\theta} S(s)+
 2\sum_j m_j B(z_j)^{2n}
 +e^{-2i\theta} S(-s)\right).
$$
The final two terms inside the parentheses have total modulus at most $3qM(s)e^{-2sL\eta\delta}=o(M(s))$. Choose $\theta$ so the first term is $-|S(s)|$. By (5) and (6) the full ideal sum is at most $-c_1M(s)$ for some $c_1>0$. This phase choice controls all interactions at once.

## 3. Projection into the actual one-sided grid

Expand the compactly supported function $e^{iTu}f(u)$ on $[-L/2,L/2]$ in the basis $e^{-ikhu}$ with $k\in\mathbb Z$. The coefficients are
$$
 v_k=L^{-1}W_0(T+kh)\in\mathbb R.
$$
Keep only $0\le k<d$ and form the actual tapered synthesis
$$
 f_v(u)=\phi(u)\sum_{0\le k<d}v_k e^{-i\tau_k u}.
$$
Since $f=\phi f$ and the discarded frequencies have $|\tau_k-\gamma|\ge\nu T/2$ eventually, for every fixed $A>0$,
$$
 \|f_v-f\|_{C^2(\mathbb R)}=O_A(T^{-A}).
$$
To see this explicitly, for real arguments $|W_0(\gamma+x)|\le |x|^{-n}$ when $|x|\ge1$. The sum of the discarded $L^{-1}(1+|\tau_k|)^2|\tau_k-\gamma|^{-n}$ is $O_\nu((\nu T/2)^{3-n})$ by integral comparison. It bounds the omitted series with two derivatives. The taper and its first two derivatives are uniformly bounded, and the endpoints are flat to this order. The full Fourier series represents the periodic function with these derivatives because it converges absolutely with two derivatives and has the prescribed Fourier coefficients. Parseval gives $\sum_{0\le k<d}v_k^2\le\|f\|_2^2/L\ll L^{-1}$.

The complete zero sum is stable under this replacement. For $r=f_v-f$ integrate by parts twice for $|\gamma_\rho|>1$, using the elementary integral bound at smaller ordinates. Uniformly,
$$
 |\widehat r(\gamma_\rho-i(\beta_\rho-1/2))|
 \ll_A L e^{L/4} T^{-A}(1+|\gamma_\rho|)^{-2}.
$$
The ideal transform is $O(e^{L/4})$ by $\|f\|_1\le1$. Since $\sum m_\rho(1+|\gamma_\rho|)^{-2}<\infty$ and $e^{L/2}\ll T^{1/2}$, both the cross term and the squared error in (1) are $o(1)$ in absolute sum. Hence the exact vector has strictly negative energy of magnitude at least $c_2M(s)$, so it is nonzero. Its norm bound proves (4), using $0<a\le1$.

**Same witness.** At least one of the pairs in (3) has negative contribution for this exact vector, since their combined contribution stays strictly negative. Choose such a pair block $P$ and put $D=-v^tPv>0$. The entire remainder $B=G_z-P$ then satisfies $v^t Bv<D$ on the *same* vector. This realizes the [Round 7 bulk implication](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/verification/opica-round7/R7ResearchTargets.lean) in the stated regime. For a cluster the selected pair can differ from the original target. The argument proves neither universal visibility at arbitrary displacement nor the prime-side nonnegativity required for an RH conclusion. It is a paper proof without Lean verification.

## 4. A sharp masking model on the identical smooth-taper grid

The following obstruction concerns an **auxiliary population**, not the actual zeta zeros. It retains the full taper, production carrier, all lattice tails, and both signs of the exceptional ordinate. For each $T$ put $D=\log(T/(2\pi))=L/\lambda$. Take all on-line ordinates $(j+1/2)2\pi/D$, $j\in\mathbb Z$, each once, and add an off-line quadruple of multiplicity $m$ at $\pm\gamma$, $\gamma=3T/2$, displacement $\delta=x/L$ with $x>0$ fixed. The local lattice has the leading mean counting density at height $T$. It does not impose zeta arithmetic or the global zeta counting law.

For this model there is a sharp strict-inequality transition. At sufficiently large $T$ the full matrix is positive definite if
$$
 m\lambda(\sinh(x)/x-1)<1,
$$
and has a negative direction if the inequality is reversed strictly. No endpoint claim is needed.

Indeed, for the exact tapered synthesis $f_v$ of any real vector, Parseval on the interval of length $D\ge L$ with the half-step modulation gives a total on-line contribution $D\|f_v\|_2^2$. The imaginary parts of $W(\pm\gamma-i\delta)$ are
$$
 -i\int f_v(u)e^{\pm i\gamma u}\sinh(\delta u)\,du
$$
by $f_v(-u)=\overline{f_v(u)}$. The two associated functionals on $[-L/2,L/2]$ have squared norm
$$
 A=\int_{-L/2}^{L/2}\sinh^2(\delta u)\,du=\tfrac L2(\sinh(x)/x-1).
$$
Their mutual inner product is $O_x(1/\gamma)$ by integrating $\sinh^2(\delta u)e^{2i\gamma u}$ by parts. The largest eigenvalue of their two-by-two Gram thus bounds the sum of squared imaginary parts by $(A+O_x(1/\gamma))\|f_v\|_2^2$. Dropping positive real-part squares gives a lower bound $(D-2mA-O_{x,m}(1/\gamma))\|f_v\|_2^2$. This proves strict positivity in the first case since synthesis is injective on the plateau and the matrix is real symmetric.

For the converse, take a real even smooth cutoff $\chi_L$ equal to one for $|u|\le L/2-w-2$ and zero for $|u|\ge L/2-w-1$, with fixed-width transitions and uniformly bounded derivatives. Use
$$
 f(u)=i e^{-i\gamma u}\sinh(\delta u)\chi_L(u).
$$
Its norm squared is $A+O_x(1)$. At the positive exceptional ordinate the transform is purely imaginary with magnitude $A+O_x(1)$ by oddness of the remaining real-part integrand. At the negative exceptional ordinate it is $O_x(1/\gamma)$ by integration by parts. The projection of §3 again has real coefficients and an error $O_B(T^{-B})$ in the $C^2$ norm for each fixed $B$. Here the envelope $i\sinh(\delta u)\chi_L(u)$ has derivatives of every positive fixed order with uniformly bounded $L^1$ norm, so its Fourier decay to arbitrary fixed order suffices for the discarded modes. Use Parseval directly for the projected on-line contribution. The resulting exact energy is
$$
 A(D-2mA)+O_{x,m,\lambda}(L),
$$
strictly negative in the second case. Thus even a transverse pair with nonzero imaginary response can be masked on precisely the production trial space. Any universal actual-zeta theorem in this small-displacement range needs information excluding or overcoming that bulk behavior.
