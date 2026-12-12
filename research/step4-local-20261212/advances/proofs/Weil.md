# Finite-height control of the strict Weil slices

## What the estimates give

There are two finite ranges, with different number-theoretic inputs. For each row there exists a single real aperture $L\in[A,A+10^{-8}]$ at which
$$
 Q_{L,K}(u)\ge -\epsilon\|u\|_2^2
 \quad\text{for every strict odd vector, simultaneously for }1\le K\le\lceil L^4\rceil. \tag{1}
$$

| $A$ | $\epsilon$ | C1 integers covered | Numerical input |
|---|---|---|---|
| 360 | 0.00264 | $1\le n\le358$ | Platt–Trudgian |
| 383 | 0.00241 | $1\le n\le381$ | Also Kadiri–Lumley–Ng and Mossinghoff–Trudgian |

Indeed $n+2\le A$ and $\epsilon<1/(A-2)$ in each case. This uses exactly C1 from the Journal, pp. 3–4. The estimates are relaxed bounds, with no assertion of nonnegativity or of a favorable sign at every point of the intervals.

There is also a result for **all sufficiently large real $L$**. With $K=\lceil L^4\rceil$, each strict parity slice has at most
$$
(3/2+o(1))L^3\log L
$$
eigenvalues strictly below $-e^{-L}$. More precisely, the estimate depends on the number of off-line quartets below a specified height and the number of extra endpoint moments. The fraction of these eigenvalues tends to zero. A single adverse eigenvalue can still defeat the desired whole-slice bound.

This is a paper proof. The common numerical input to (1) is [Platt and Trudgian, Theorem 1](https://arxiv.org/abs/2004.09765), giving the critical line through height $H=3\cdot10^{12}$. No computation of low-zero spacings is used. Section 5 requires no finite-height input. The rational inequalities are reproduced by running `python3 -B Weil_checks.py` from the directory of this note.

## 1. Exact formula and the inverse-square tail

We use the physical norm, $u=(u_j)_{-K\le j\le K}$, and
$$
f(v)=L^{-1/2}\mathbf 1_{[0,L]}(v)\sum_j u_j e^{2\pi ijv/L},
\quad F(z)=\int f(v)e^{izv}\,dv,
\quad z_\rho=(\rho-1/2)/i .
$$
On the legal slices the canonical quadratic form is $\sum_\rho F(z_\rho)\overline{F(\overline{z_\rho})}$ with multiplicities. This is the Journal's Proposition 8.1 on p. 51, also the normalization used in [BoundaryFlatFiniteWeil.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExceptionalZero/BoundaryFlatFiniteWeil.lean#L47-L75). The cancellations of moments 0 through 2 give a globally $C^2$ extension, and the complete sum converges absolutely. By direct integration, with $a_j=2\pi j/L$,
$$
 F(z)=\frac{e^{iLz}-1}{i\sqrt L}\sum_j\frac{u_j}{z+a_j}. \tag{2}
$$
Only large $|\Re z|$ will be used in the rational expression, so all denominators there are nonzero.

Write $t_\rho=\Re z_\rho$. For $h_\rho=\min(\Re\rho,1-\Re\rho)$ use
$$
 \Sigma_A=\sum_{|t_\rho|>H} H^{14}|t_\rho|^{-16}e^{-Ah_\rho}\le S,\quad
 S=\begin{cases}3\cdot10^{-13}&(A=360),\\8.5\cdot10^{-20}&(A=383).\end{cases} \tag{3}
$$

**The first range.** Even $\Sigma_0<3\cdot10^{-13}$. For $t\ge H-100$ the logarithmic derivative of the genus-one product gives
$$
 \sum_\rho\frac{2-\Re\rho}{(2-\Re\rho)^2+(t-t_\rho)^2}
 =\Re\frac{\xi'}{\xi}(2+it)\le\tfrac12\log t+3.
$$
For the constant in this identity take the difference at $s$ and $1-s$ and use reflection on the two sides. The real parts converge absolutely by the classical zero count. For the upper bound, the Euler logarithmic derivative costs at most $\sum_{n\ge2}\log(n)/n^2<2$ by integral comparison. The digamma sum differs from $\log(1+it/2)$ by at most $\int_0^\infty|1+it/2+x|^{-2}dx\le1$ by comparison on unit intervals, and the two elementary reciprocal terms cost less than $1/2$.

For a positive ordinate $\gamma>H$, integrate its nonnegative summand on $[\gamma-100,\gamma+100]$. Its integral is $2\arctan(100/(2-\Re\rho))>3$. On this interval $\gamma^{-16}\le (1+100/H)^{16}t^{-16}$. Multiply by the weight, sum all contributions using positivity and include negative ordinates by symmetry. Thus
$$
 \Sigma_0\le \frac{2(1+100/H)^{16}H^{14}}{45(H-100)^{15}}
 \left(\tfrac12\log H+3+\frac1{30}\right)<3\cdot10^{-13}.
$$

**The second range.** Use [Kadiri, Lumley and Ng, (4.71) and Table 1](https://arxiv.org/pdf/2101.12263#page=23) at the ten individual entries $\sigma_j=1-j/100$, $1\le j\le10$. For $Y\ge H$ the number of positive ordinates through $Y$ with $\Re\rho>\sigma_j$, counting multiplicities, satisfies
$$
 N(\sigma_j,Y)\le18(\log Y)^{3+j/50}Y^{2j/75}.
$$
Their height threshold $3.0610046\cdot10^{10}$ lies below $H$. The zero count in the Littlewood integral (2.3) includes the orders of the zeros. Their tabulated parameter $k$ is 1, the leading constants are at most 17.253, and the additive term is at most $3.186(\log Y)^2$. Endpoints in height can equivalently be included by decreasing the upper cutoff to $Y$ from above.

Split the positive heights into $(2^vH,2^{v+1}H]$, $v\ge0$. At the upper endpoint the last bound is at most $18\cdot30^3(12/5)^j2^v$. To see this use $\log(2H)<30$, $\log30<3.5$, $e^{0.87}<12/5$, and $(1+v/30)^{3.2}2^{4v/15}\le2^v$. In the band $\sigma_j<\Re\rho\le\sigma_{j-1}$, use $e^{-383 h_\rho}\le46^{-(j-1)}$. In the first height block and first band one has the better bound $0.102$ by the [Mossinghoff–Trudgian zero-free region](https://arxiv.org/abs/1410.3926), since $h_\rho\ge1/(5.573412\log(2H))$ there. Reflect to cover both sides and both signs. The central strip $h_\rho\ge1/10$ costs at most $e^{-38.3}\Sigma_0$. With $t=(12/5)/46$ this gives
$$
 \Sigma_{383}\le e^{-38.3}\Sigma_0+
 \frac{4\cdot18\cdot30^3(12/5)}{H^2}
 \left(0.102+\frac{t}{1-t}+\frac1{(2^{15}-1)(1-t)}\right)<8.5\cdot10^{-20}.
$$
The second range uses these published inequalities as inputs. Neither is needed for the first range.

## 2. Choosing an aperture before any vector

Let $U=A+10^{-8}$ and $D=1.01 e^{U/2}S$. Use only the terms $|t_\rho|>H$ below, writing $z=z_\rho$. For even $j\ge16$ define
$$
 P_j(L)=\frac{1}{D}\sum_{|t_\rho|>H}
 \frac{2(1-\cos Lz)}{z^2}\left(\frac H z\right)^{j-2} .
$$
These are real by zero symmetry. Each has modulus at most 1 on $[A,U]$, by (3) and $2|1-\cos Lz|\le3+e^{U/2}e^{-A h_\rho}$. Indeed $3\Sigma_0/D<10^{-70}$ for both choices. The constant part $S_j$ obtained by dropping the cosine has modulus below $10^{-70}$ as well. In the scaled variable $x=H(L-A)$ let $P=P_{16}$, $B=P_{18}$ and $C=P_{20}$. Then
$$
 B''=S_{16}-P,\qquad C''=S_{18}-B. \tag{4}
$$
Both derivatives converge absolutely and uniformly by (3) with the unweighted estimate. The available $x$ interval is $[0,30000]$.

Fix $K_*=\lceil U^4\rceil$, $\beta=(2\pi K_*/(AH))^2<1.6\cdot10^{-8}$. Put
$$
 \mathcal P_v=P+\tfrac92vB+\tfrac{191}{16}v^2C,\qquad B_v=B+5vC
$$
for a real argument $v$. We prove that somewhere on this interval
$$
 \mathcal P_\beta\ge B_\beta^2/8-10^{-20}. \tag{5}
$$
For a positive integer $l\le72$, let $T$ be a sum of $l$ independent uniform variables on $[-2,2]$. It has mean zero, variance $4l/3$ and $|T|\le2l$. For $m=1,2$ and $J=P,B,C$, at any center with all shifts in the interval,
$$
 |\mathbb E[J(x+mT)]|\le ((1+2/H)/2)^l+10^{-70}. \tag{6}
$$
The multiplier on a cosine is $\operatorname{sinc}(2mz/H)^l$ with $\operatorname{sinc}v=\sin(v)/v$. Its modulus has the stated bound since $|\Re z|>H$ and $|\sin(a+ib)|\le\cosh b$. The normalized absolute cosine sum before this multiplier is bounded by 1. For $l=72$ the bound in (6) is less than $10^{-21}$.

Suppose (5) fails throughout. On any current interval where $|B|\le M$ we then have $B''\ge-\kappa$, with
$$
 \kappa=M^2/8+10^{-7}M+5\cdot10^{-15}.
$$
Indeed bound $P$ using the reverse of (5), expand $(M+5\beta)^2/8$, and use $|C|\le1$. At each center at least $4l$ from the ends, convexity of $B(y)+\kappa y^2/2$ gives the two inequalities
$$
 B(x)\le \mathbb E B(x+T)+2l\kappa/3,\qquad
 B(x)\ge2\mathbb E B(x+T)-\mathbb E B(x+2T)-4l\kappa/3 .
$$
The second is the midpoint inequality on the segment from $x$ to $x+2T$. Thus on the reduced interval $M$ can be replaced by
$$
 (4l/3)\kappa+3.002\cdot2^{-l}.
$$
Start at 1 and use $l=4,6,10,72$ for respectively $9,3,2,8$ steps. The rational check gives $M<10^{-12}$. At a further 288 margin, apply the same convexity argument to $C$ using $C''\ge-M-10^{-70}$ and $l=72$. This gives $|C|<10^{-10}$. There is still room for a further 144 margin. Failure of (5) would now give $\mathcal P_\beta<-\tfrac12\cdot10^{-20}$ throughout this final interval since $|B_\beta|<2\cdot10^{-12}$. This contradicts (6) with $l=72$ applied to the three fixed terms in $\mathcal P_\beta$.

At the selected aperture put $q=2\pi K_*/(LH)$, $v=q^2$. Then $|\beta-v|\le2\beta\cdot10^{-8}/A<10^{-18}$. Using $|B|,|C|\le1$ to bound the derivatives in the subscript, (5) implies
$$
 \mathcal P_v\ge B_v^2/8-6\cdot10^{-18}.
$$
Indeed the derivative of $\mathcal P_v-B_v^2/8$ has modulus at most $9/2+(191/8)\beta+(10/8)(1+5\beta)<5.99$.

## 3. Paying for the entire strict odd slice

Pad the coefficients by zero to $K_*$ before doing any estimates, so the aperture works for every cutoff in (1). Normalize $\|u\|_2=1$ and put
$$
 m_h=(2K_*+1)^{-1/2}\sum_j (j/K_*)^h u_j.
$$
All $|m_h|\le1$. Odd parity kills the even moments, and the odd slice imposes $m_1=m_3=m_5=0$. No further use of pole neutrality is needed. Let $t_j$ denote the analogous moment with the power replaced by the Chebyshev polynomial $T_j$. For $j=7,9,11$ we have $|t_j|^2<0.51$. Indeed the uniform mean of $T_j^2$ on $[-1,1]$ is $(1-1/(4j^2-1))/2$ by cosine substitution. Its discrete mean on the equally spaced points differs by at most $(2j^2+1)/K_*$ using $|T_j'|\le j^2$ and the endpoint correction. Cauchy–Schwarz gives the bound.

Put $a=t_7/64$, $b=t_9/256$, $c=t_{11}/1024$. Expanding powers by $x=\cos t$ and deleting the lower odd moments gives
$$
 m_7=a,\qquad m_9=(9/4)a+b,\qquad m_{11}=(55/16)a+(11/4)b+c.
$$

The full low part through $H$ is nonnegative by the cited finite-height theorem and reflection. There is no real nontrivial zero, by the alternating eta series. In the high part expand both rational factors of (2) geometrically. Both have argument $z$ after the second factor is conjugated, with the second set of coefficients conjugated. The numerator becomes $2(1-\cos Lz)$, even for complex $z$. The exact high sum divided by $D(2K_*+1)q^{14}/L$ is
$$
 P|m_7|^2+2vB\Re(m_7\overline{m_9})
  +\sum_{r\ge2}v^rP_{16+2r}
    \sum_{i+j=r}m_{7+2i}\overline{m_{7+2j}}. \tag{7}
$$
Absolute convergence follows from (3) and $q<1$. After including the term $r=2$, the first three orders are exactly
$$
 \mathcal P_v|a|^2+2v B_v\Re(a\bar b)+v^2 C(|b|^2+2\Re(a\bar c)).
$$
The coefficient $191/16$ is $2(55/16)+(9/4)^2$, and the mixed coefficient $10$ at order $v^2$ is $2(11/4)+2(9/4)$. Complete the square in $|B_v||a|$ using the selected inequality. This costs $8v^2|b|^2+6\cdot10^{-18}|a|^2$. The remaining orders $r\ge3$ have absolute sum at most $v^3(4-3v)/(1-v)^2$. Thus the complete form is at least
$$
 -\frac{D(2K_*+1)}{L} q^{14}
 \left(6\cdot10^{-18}\frac{0.51}{64^2}
   + 0.000086 q^4\right). \tag{8}
$$
Indeed $0.51(9/256^2+2/(64\cdot1024))+v(4-3v)/(1-v)^2<0.000086$. For the final check substitute $K_*\le U^4+1$, $L\ge A$, $2\pi<44/7$. The companion program uses Taylor sums through degree 500 with geometric tails for positive exponentials. It verifies both entries in (1).

## 4. What the sign selection changed

A direct absolute value on every high zero would start (7) with a possible cost $0.51/64^2$. The common aperture pays the adverse terms down to order $q^4$ and a small explicit perturbation. Using the three consecutive inverse-power sums lets the mixed terms be combined before imposing the sign condition. An average of quadratic forms alone would allow the bad direction to vary with the aperture and would not establish (1).

## 5. Eigenvalue count at unbounded apertures

Here take $K=\lceil L^4\rceil$, $A=2\pi K/L$, $R=(1+L^{-1/2})A$, and $J=\lceil 2L^{3/2}\rceil$. Work over the complex numbers. In either strict parity slice impose the following extra linear equations.

* All moments of orders $0\le h<J$ vanish.
* For every distinct off-line quartet with $0<|t_\rho|\le R$, impose one equation $F(z_\rho)=0$ at any one of its sites.

If the number of such quartets is $b(R)$, these equations cost at most $J+b(R)$ in complex codimension. Reflection of the original function about $L/2$ gives $F(-z)=\pm e^{-iLz}F(z)$. Therefore an equation at one site kills the cross products at all four sites, including their multiplicities. Every remaining term of height at most $R$ is nonnegative.

For $|t_\rho|>R$ the first $J$ terms in the geometric expansion vanish. Just as in (7), the absolute sum is at most
$$
 \frac{4e^{L/2}(2K+1)}{L}
 \frac{(A/R)^{2J}}{(1-A/R)^2}
 \sum_{|t_\rho|>R}|t_\rho|^{-2}
$$
for a unit vector. The inverse-square sum is bounded, $1/(1-A/R)=1+\sqrt L$, and $2J\log(1+L^{-1/2})\ge2L$ for $L\ge1$. The result is smaller than $e^{-L}$ for all sufficiently large $L$. By the min–max principle the number of eigenvalues strictly below $-e^{-L}$ is at most $J+b(R)$. A quartet uses at least two zeros of positive ordinate. The Riemann–von Mangoldt formula gives
$$
 b(R)\le N(R)/2\le (3/2+o(1))L^3\log L.
$$
The physical dimensions are $K-3$ and $K-4$ for large $L$, so the fraction tends to zero. The same count holds for the real symmetric compression by complexification.

These arguments leave the unbounded whole-slice requirement open. The extra linear equations in Section 5 depend on unknown zeros and only bound the dimension of possible failure. The finite-height cancellation in Section 2 gives no control at apertures tending to infinity.
