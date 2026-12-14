# A proved range for the two-vector determinant and a barrier to continuing it

**Scope.** This note uses the physical Weil pairing and exactly the cutoff of the [two-vector test](../../sources/spectral/Determinant.tex). It proves its required lower bound on a set of actual apertures and slopes. It also bounds the cost of trying to continue the proof by approximation. No imported Step 4 upper is used. The result depends on published zero information, so it is not a purely operator-theoretic proof. The cofinal test for unbounded fixed integers $j$ remains open.

## 1. Results

Set $H=3\cdot 10^{12}$. Use either of the following inputs.

| $r$ | Inputs | $b$ |
|---|---|---|
| 267 | [Platt–Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) | $0$ |
| 271 | The same theorem and [Mossinghoff–Trudgian, Theorem 1](https://arxiv.org/pdf/1410.3926#page=3) | $5/28$ |

All nontrivial zeros through height $H$ are on the critical line. Above this height the displacement from it is at most $\delta(t)=1/2-b/\log t$ for absolute ordinate $t$. The second row weakens the published constant $5.573412$ to $5.6$ and reflects about the critical line. Neither row assumes RH.

Let $L\ge16$ be real. Take an integer $K$ with
$$
 L^{3/4}\le K\le 2L,\qquad K\ge L/r.
$$
Write
$$
 d=\left\lfloor L/200000+(K-L/r)/4\right\rfloor,\quad
 M=2K-4-d,\qquad \epsilon(L)=L^{-4}\exp(-120-L/20000).
$$
For an arbitrary degree-$K$ trigonometric polynomial
$$
 f(t)=L^{-1/2}\sum_{n=-K}^K x_n e^{2\pi int/L}
 \quad (0\le t\le L)
$$
impose $\sum_n n^a x_n=0$ for every integer $0\le a<M$. These are exactly the vanishing endpoint derivatives through order $M-1$. There are at least $5+d$ complex dimensions before the two pole conditions and at least $3+d$ after them. In fact $K\ge8$ and $M\ge K$. Write $F_f(w)=\int_0^L f(t)e^{-wt}\,dt$. On this whole subspace,
$$
 \boxed{\quad
 \left|\sum_{\rho:\,|\Im\rho|>H}m_\rho F_f(w)\overline{F_f(-\bar w)}\right|
 \le\epsilon(L)\|f\|_2^2,\qquad w=\rho-\tfrac12 .
 \quad} \tag{2}
$$
The sum runs over distinct nontrivial zeros with multiplicities $m_\rho$. It follows that the canonical form $Q(f)$ is bounded below by $-\epsilon(L)\|f\|_2^2$ on the pole-neutral part.

**Consequence for the determinant.** For $j\ge1$ put
$$
 K=\left\lceil L/j+L^{3/4}\right\rceil,\quad
 g=(D^2-1/4)\sin^{2K}(\pi t/L),\quad D=d/dt.
$$
Then
$$
 \boxed{\quad
 \Delta_j(L)=Q(g)Q(D^2g)-Q(Dg)^2\ \ge -e^{-L/20000}
 \quad\text{if }L\ge16,\quad 1/j+L^{-1/4}\ge1/r .
 \quad} \tag{3}
$$
The second row therefore gives all real apertures $L\ge16$ for $j=1,\ldots,271$. It gives every $j$ for $16\le L\le 271^4=5\,393\,580\,481$. More generally, if $j>271$, it gives every such aperture through $(271j/(j-271))^4$. At $j=272$ that endpoint is $29\,522\,476\,096\,133\,595\,136$. This finite endpoint does not imply arbitrarily late success at $j=272$.

## 2. A discrete polynomial estimate at physical norm

Put $N=2K$, $h=2\pi/L$, $A=hK<13$, $u=K/L$. On the integers $0,\ldots,N$ take the monic degree-$M$ orthogonal polynomial $P$ with unit point weights. Its squared norm is
$$
 R_M=\sum_{y=0}^N P(y)^2
     =\frac{(N+M+1)!}{(N-M)!(2M+1)\binom{2M}M^2}. \tag{4}
$$
To prove this, use the falling factorial $(x)_{\underline M}$ and forward difference $\Delta$. Put $U(x)=(x)_{\underline M}(x-N-1)_{\underline M}$ and $P=(M!/(2M)!)\Delta^M U$. The leading coefficient is 1. The endpoint zeros of $U$ at $0,\ldots,M-1$ and $N+1,\ldots,N+M$ give
$$
 \sum_{x=0}^N P(x)B(x)=\frac{(-1)^M M!}{(2M)!}
                 \sum_{y=M}^N U(y)\nabla^M B(y)
$$
for the backward difference $\nabla$. This proves orthogonality. For $B=P$, the last difference is $M!$. Use
$(-1)^M U(y)=M!^2\binom yM\binom{N+M-y}M$
and Vandermonde's identity to get (4). All roots lie in $[0,N]$. Indeed, if the polynomial had fewer than $M$ sign changes on the nonzero grid values, a product of one linear factor per change would have degree below $M$ and have nonzero inner product with it. Each change supplies a real root between its two nonzero grid points.

Use $p(z)=(ih)^M P(K+z/(ih))$. The quotient $(p(w)-p(z))/(w-z)$ has degree below $M$ in $z$, so all its terms vanish in the moment sum. Consequently at $t=|\Im w|\ge H$,
$$
 \left|\sum_{n=-K}^K\frac{x_n}{w-ihn}\right|
 =\left|\frac{1}{p(w)}\sum_{n=-K}^K\frac{x_n p(ihn)}{w-ihn}\right|
 \le\frac{\|x\|_2 h^M\sqrt{R_M}}{(t-A)^{M+1}}. \tag{5}
$$
The roots used here are all in $i[-A,A]$. This estimate is independent of the zeros. It accounts for the exact physical norm $\|x\|_2=\|f\|_2$, including poorly conditioned linear combinations of derivatives.

## 3. Paying for the entire high tail

Write $S_H=\sum_{|\Im\rho|>H}m_\rho|\Im\rho|^{-2}<3$. Here is one verification. The logarithmic derivative of the genus-one product for the completed $\xi$ and its reflection identity give
$$
 \sum_\rho m_\rho\,\frac{2-\Re\rho}{(2-\Re\rho)^2+(\Im\rho)^2}
 =\frac{\xi'(2)}{\xi(2)}
 =\frac32-\frac{\log\pi+\gamma_{\mathrm{E}}}2+\frac{\zeta'(2)}{\zeta(2)}<\frac32 .
$$
Subtracting the logarithmic derivatives at $2$ and $-1$ cancels the constant in the product, and symmetry gives the displayed real-part identity. Above $H$ each summand without multiplicity is at least $1/(2|\Im\rho|^2)$.

The elementary transform is $F_f(w)=(1-e^{-wL})L^{-1/2}\sum_n x_n/(w-ihn)$. The product of its two exponential factors has modulus at most $4e^{\delta(t)L}$. The function $e^{\delta(t)L}t^{-2M}$ decreases above $H$ because its derivative in $\log t$ after taking logs is $bL/\log^2t-2M<0$, using $M\ge K\ge L/271$. Therefore the absolute tail at unit physical norm is bounded by
$$
 U_*=\frac{48}{L}e^{\delta(H)L}
                 \frac{h^{2M} R_M}{(H-13)^{2M}} . \tag{6}
$$
Indeed, reserve $t^{-2}$ for $S_H$ and use $(1-13/H)^{-2}<4$.

Set $p=N-M=4+d$. The inequalities
$\binom{2M}{M}\ge4^M/(2M+1)$,
$(2N-p+1)!\le (2N+1)!N^{-p}$,
and $n!\le en(n/e)^n$ give
$$
 R_M\le e(2N+1)^3 (N/(2e))^{2N}\frac{(16/N)^p}{p!}.
$$
The factorial bound follows by comparing $\sum_{l<n}\log l$ to $\int_1^n\log x\,dx$. Since $N=2K\le4L$ and $16H^2/(Nh^2)\le61LH^2$, (6) yields
$$
 U_*\le 2\cdot10^5 L^2
  \exp\big[L\phi(u)\big]\frac{(61LH^2)^{4+d}}{(4+d)!},
 \qquad
 \phi(u)=\delta(H)+4u\log(2.32u/H).
$$
Here $2\pi/[e(1-13/H)]<2.32$. The estimates used next are
$$
 \phi(1/r)<-1/2000,\qquad
 \phi'(u)<-100\quad(1/r\le u\le2),\qquad
 \log(2\cdot10^5)+4\log(61H^2)<260.
$$
For $d>0$, the additional logarithmic cost is at most $d\log(180LH^2/d)$ by $d!\ge(d/e)^d$. Take $D_*=L/200000+(K-L/r)/4$. The last cost is increasing in $d$ up to $D_*$ and at $D_*$ is at most $75D_*$ because $\log(180\cdot200000H^2)<75$. The same bound trivially applies when $d=0$. Thus
$$
 \log U_*\le260+6\log L-L/8000-80(K-L/r).
$$
For $16\le L\le 4\cdot10^7$, one has $K-L/r\ge0.7 L^{3/4}$ and $380+10\log L<56 L^{3/4}$. For $L\ge4\cdot10^7$ use $380+10\log L<3L/40000$ instead. Both logarithmic comparisons follow at the left endpoint and then by differentiation. This proves $U_*\le\epsilon(L)$ and (2). The companion script checks all numerical guards by rational arithmetic.

## 4. From the physical bound to the exact determinant

The two vectors $g,D^2g$ are pole-neutral by integration by parts. Their derivatives of orders below $2K-4$ vanish at the endpoints. Hence all linear combinations satisfy the moment conditions in Section 1. On these real vectors $W(g,D^2g)=-Q(Dg)$ by the transform rule $F_{Df}(w)=wF_f(w)$. The determinant in (3) is exactly the determinant of their pairing matrix.

The absolute sum of the unnormalized Fourier coefficients of $\sin^{2K}(\pi t/L)$ is 1 by the binomial theorem. Both physical norms are at most $30000\sqrt L$ since $A<13$ and $13^2(13^2+1/4)<30000$. Thus the squared synthesis norm of the pair is below $2\cdot10^9 L$. On a unit physical vector the low part of the Weil form is between 0 and $3\cdot10^{13}L$ by Cauchy–Schwarz and Platt–Trudgian's count of positive ordinates through their slightly larger verified height, with the negative ordinates included by reflection. The matrix has bottom eigenvalue at least $-2\cdot10^9L\epsilon(L)$ and top eigenvalue at most $10^{23}L^2$. Multiplying when signs differ gives (3) because $2\cdot10^{32}e^{-120}<1$. Equal signs give a nonnegative determinant.

## 5. A barrier to continuing by physical approximation

Take the auxiliary point $w_0=1/2+iH$. We make no assumption that this point is a zero. For any vector in the subspaces of Section 1, (5) at $w_0$ and $|1-e^{-w_0 L}|\le2$ give
$$
 |F_f(w_0)|^2
 \le \frac{4h^{2M}R_M}{L(H-A)^{2M+2}}\|f\|_2^2
 \le e^{-\delta(H)L}\epsilon(L)\|f\|_2^2 .
$$
In particular $|F_f(w_0)|\le e^{-0.246L}\|f\|_2$ in either row. The same point evaluation is bounded by $\|f\|_2$ on all of $L^2[0,L]$, since $\int_0^L e^{-t}\,dt<1$.

Now fix a sufficiently large $j$ and let $g_j$ be the original test with drifting cutoff. Its transform in equation (2) of the two-vector note gives
$$
 |F_{g_j}(w_0)|=\exp(-b_jL+o_j(L)),\quad
 b_j=2c(1-\log(2\pi c))+
 \int_0^c\log |w_0^2+(2\pi v)^2|\,dv,\quad c=1/j.
$$
This follows by Stirling and a Riemann sum at fixed $j$. In particular $b_j\to0$. For fixed $\eta>b_j$, suppose a sum of vectors $f_i$ belonging to any of the certified subspaces at that same $L$ (possibly different choices of $K$) satisfies
$\|g_j-\sum_i f_i\|_2\le e^{-\eta L}$. Then
$$
 \boxed{\qquad \sum_i\|f_i\|_2\ge
          \exp\big((0.246-b_j)L+o_j(L)\big).\qquad}
$$
Indeed the approximation error under point evaluation is negligible compared with $|F_{g_j}(w_0)|$. The displayed lower bound follows by the triangle inequality. Thus an exponentially accurate continuation to arbitrarily small slopes by sums of the certified vectors cannot keep subexponential total physical norm. This obstruction leaves open arguments using other subspaces, nonuniform error norms or direct signed estimates.

## 6. A stronger obstruction for the complete span

Adding many such vectors with large coefficients does not fix exponential approximation. Let $V_L$ be the linear span of **all** the subspaces in Section 1 at the common aperture $L$, allowing both rows and every eligible degree. If $L\ge20000$, every member is supported on the same Fourier grid with maximum frequency at most 13, and has at least $m=\lceil 0.007L\rceil$ vanishing initial derivatives. Indeed
$$
 M\ge (2/r-1/200000)L-4+\tfrac74(K-L/r)>0.007L.
$$
This common condition survives arbitrary linear combination. By Fourier Cauchy–Schwarz,
$\sup |D^m v|\le 3\cdot 13^m\|v\|_2$ for every $v\in V_L$. Taylor's formula and $m!\ge(m/e)^m$ give
$$
 |v(t)|\le 3(e\cdot 13/70)^m\|v\|_2
       \le 3e^{-0.004L}\|v\|_2,\qquad 0\le t\le L/10000 .
$$

Write $g_k=(D^2-1/4)\sin^{2k}(\pi t/L)$ for any positive integer $k\le L/90000$. On $I=[L/20000,L/10000]$ put $x=\pi t/L$. Then
$$
 \frac{g_k(t)}{\sin^{2k} x}
 =(\pi/L)^2\big[2k(2k-1)\cot^2x-2k\big]-\tfrac14
 \le 4(20000/90000)^2-\tfrac14<-1/20.
$$
Also $\sin x\ge 2x/\pi\ge1/10000$. Thus $|g_k(t)|\ge e^{-19k}/20$ throughout $I$. If $\|g_k-v\|_2\le1$, then $\|v\|_2\le30000\sqrt L+1$. The upper bound on $\|v\|_{L^2(I)}$ obtained from Taylor's estimate is at most half the lower bound on $\|g_k\|_{L^2(I)}$, since $10^5\sqrt L\,e^{-(0.004-19/90000)L}<1/40$ for $L\ge20000$. Integrating and using $\sqrt{L/20000}\ge1$ therefore gives
$$
 \boxed{\quad \operatorname{dist}_{L^2}(g_k,V_L)\ge e^{-19k}/40.\quad} \tag{7}
$$
The same inequality is immediate if the error exceeds 1.

For every fixed $j>90000$ the original cutoff $k=\lceil L/j+L^{3/4}\rceil$ meets this hypothesis eventually. The best approximation from the entire certified span cannot have a decay exponent greater than $19/j$. For any $j=j(L)\to\infty$ the exponent tends to zero. This rules out direct approximation from these spaces at fixed positive exponential accuracy even with arbitrarily large individual coefficients. It does not rule out a different estimate of the signed pairing or a different family of certified vectors.

## 7. Sharpness of the integer threshold for these inputs

The cut at 271 is sharp for arguments that use just the local strip, finite verification, symmetry, nonzero minimum height and inverse-square tail information above. This is a statement about the information used. It asserts no existence of an off-line zeta zero.

For a comparison spectrum take all actual critical-line zeros with multiplicity and add the four sites $p,\bar p,-p,-\bar p$ in centered coordinates, where
$$
 p=0.4928+iT,\qquad T=H+10^9 .
$$
The new sites lie beyond the full Platt–Trudgian height $3\,000\,175\,332\,800$. They have $0.5-0.4928>1/(5.573412\log T)$, so they obey the cited strip. The inverse-square tail is still below 3. In fact the product argument in Section 3 gives an upper bound $(1+4/H^2)(3/2)$ for the original tail, since each logarithmic-derivative summand above $H$ is at least $(1+4/H^2)^{-1}|\Im\rho|^{-2}$ times its multiplicity. Adding $4/T^2$ leaves slack.

Take $j=272$, $c=1/j$ and the same drifting cutoff. The added site's score in the two-vector note obeys
$$
 E_p(c)\ge 0.4928+4c\log\frac{2\pi c}{e(T+1)}
 >0.00015 ,
$$
since $|p^2+(2\pi x)^2|\le(T+1)^2$ for $0\le x\le c$. Thus its complex amplitude $Z_p$ has modulus $\exp((E_p(c)+o(1))L)$. The critical-line contribution below $H$ to each matrix entry is $O(L^2)$ by Section 4. On critical-line sites above $H$ use the same sum and (5) with $M=2K-4$, now taking $\delta(t)=0$. This gives (6) with no exponential factor and the same factorial estimate, with the strictly negative exponent $4c\log(2.32c/H)$. Its absolute size tends to zero. Consequently the model determinant is
$$
 -16(\Im p^2)^2 |Z_p|^2+o(|Z_p|^2)\ \longrightarrow\ -\infty .
$$
Even the single next fixed integer $j=272$ cannot be established from those spectral bounds alone. Extending to the actual zeta source requires some further property that distinguishes its zeros from the comparison spectrum.
