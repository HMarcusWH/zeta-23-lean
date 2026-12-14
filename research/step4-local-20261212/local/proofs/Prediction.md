# A positive prediction bound for the Cayley growth rate

This gives an ordinary positive Gram determinant on the same convolution operator as the [Cayley test](../../research/det2/Cayley.md). Its consecutive determinant ratios decrease to a number that detects the **sum** of the outward logarithmic displacements. The formula below has an explicit, unconditional finite-size error. The limiting excess is less than $1.5\cdot10^{-11}$ with published zero information. Showing that it vanishes remains open.

The logarithmic identity belongs to the method of [Balazard, Saias and Yor, *Advances in Mathematics* 143 (1999), 284–287, especially equations (2)–(3)](https://translations.thosgood.net/AIM-143-1999-284.pdf#page=2). We use a different center, cancel the pole in a way that preserves the boundary modulus, and give the prediction and approximation arguments explicitly.

## 1. An ordinary positive Gram matrix

Take $a=10$, $s=1/2+w$ and
$$
 z=\frac{w-a}{w+a},\qquad w=a\frac{1+z}{1-z},\qquad
 F(z)=\frac{s-1}{s}\zeta(s),\qquad
 f_0=F(0)=\frac{19}{21}\zeta(21/2)>0.
$$
The singularity at $s=1$ is removable with value one. Write $dm=d\theta/(2\pi)$ on the circle. At $w=it$, $t=a\cot(\theta/2)$ and $dm=a\,dt/(\pi(a^2+t^2))$ with orientation reversed. Thus $|F(e^{i\theta})|=|\zeta(1/2+it)|$ almost everywhere.

For $N\ge1$ put
$$
 T_N=\left(\int z^j\overline{z}^k|F(z)|^2\,dm(z)\right)_{0\le j,k<N},
 \quad \Delta_N=\det T_N,\quad \Delta_0=1,\quad
 A_N=\frac12\log\frac{\Delta_N}{f_0^2\Delta_{N-1}} .
$$

Write $w$ also for a centered nontrivial zero, counted with multiplicity $m_w$, and use $q(w)=(a+w)/(a-w)$, as in the Cayley calculation. Define
$$
 D=\sum_{\Re w>0}m_w\log|q(w)|,\qquad \rho_*=\sup_w\log|q(w)|.
$$
Then $T_N$ is strictly positive definite, $A_N$ is decreasing in the weak sense, and for **every** $N\ge1$,
$$
 \boxed{\quad
 0\le 2\rho_*\le D\le A_N
 \le D+140000\,e^{-\sqrt{(\log N)/480}}
       +\log(1+8800\,N^{-1/32}).
 \quad} \tag{1}
$$
In particular $A_N\downarrow D$. The original mixed Weil pairing satisfies $\lim_n n^{-1}\log(1+|Z_n|)=\rho_*$ by the Cayley calculation. Every $A_N/2$ bounds that rate, including if RH fails. No Cauchy–Schwarz inequality for the Weil form enters (1).

There is a direct finite bound as well. With $b_n=n^{-1/4}$ and $S_c=\sum_w|c_w|<.001$ from the Cayley calculation, for **every** $n,N\ge1$,
$$
 |Z_n|\le S_c\left[\exp\left(\tfrac n2 e^{b_n/(a-1/2)} A_N\right)+(4e^{-10})^n\right].
$$
Indeed for $0<\delta\le1/2$,
$$
 \log|q(\delta+i\gamma)|=\int_{a-\delta}^{a+\delta}\frac{x\,dx}{x^2+\gamma^2}.
$$
The logarithmic derivative of the positive integrand with respect to $\gamma$ has absolute value at most $1/x\le1/(a-1/2)$. Replacing $\gamma$ by $\gamma-b_n$ therefore multiplies the integral by at most $e^{b_n/(a-1/2)}$. For $\delta\le0$ the modulated multiplier still has modulus at most one. Apply (1) and the original cutoff error in Cayley (4).

Equivalently the squared error
$$
 d_N=\min_{\deg P<N}\int|1-PF|^2\,dm
 =1-f_0^2\frac{\Delta_{N-1}}{\Delta_N}=1-e^{-2A_N}
$$
decreases to $1-e^{-2D}$. The determinant condition
$$
 \liminf_{N\to\infty}\frac1N\log\frac{\Delta_N}{f_0^{2N}}\le0 \tag{2}
$$
is equivalent to RH since the expression is $2N^{-1}\sum_{j=1}^N A_j$. Thus (2) would give the missing cofinal Cayley upper. Positivity alone gives the opposite weak inequality.

## 2. Real construction and analytic membership

Use the Fourier convention $\widehat h(t)=\int h(x)e^{-itx}\,dx$. Define
$$
 h(x)=e^{-x/2}\{e^x\},\quad
 R_a h(x)=\int_0^\infty e^{-au}h(x-u)\,du,\quad
 k=-h+(a+1/2)R_a h,\quad
 C=-I+2aR_a .
$$
Here $C$ is convolution with exactly the unmodulated, uncut signed measure in the Cayley test. We have $|h(x)|\le e^{-|x|/2}$. For $x<0$, $h=e^{x/2}$ and $k=0$. On $x\ge0$, $k=O(e^{-x/2})$. The Mellin identity
$$
 \int_{\mathbb R} h(x)e^{-wx}\,dx
 =\int_0^\infty\{y\}y^{-s-1}\,dy=-\frac{\zeta(s)}s,\qquad 0<\Re s<1
$$
follows by integrating the floor function on $[1,\infty)$ first for $\Re s>1$ and continuing
$$
 \frac{s-1}{s}\zeta(s)=1-(s-1)\int_1^\infty\{y\}y^{-s-1}\,dy \qquad(\Re s>0). \tag{3}
$$
Consequently $\int k(x)e^{-wx}\,dx=F(z)/(a+w)$ for $\Re w\ge0$, first on the overlap and then by analytic continuation.

For clarity, multiplication by $\sqrt{2a}/(a+it)$ after the boundary change of variables is a unitary map from circle $L^2(dm)$ to $L^2(dt/(2\pi))$. It sends $z^j$ for $j\ge0$ to the Fourier transform of $(-C)^j u$ with $u(x)=\sqrt{2a}\,e^{-ax}\mathbf1_{x\ge0}$. These vectors are supported on the nonnegative half-line. For $j<0$ the rational transforms have denominator $(a-it)^{-j}$ and numerator of degree at most $-j-1$, so their inverse transforms are supported on the nonpositive half-line. Completeness follows from the full trigonometric basis. Expanding $\sqrt{2a}\,k$ in this basis uses only $j\ge0$, and applying the bounded Laplace evaluation at $\Re w>0$ identifies the resulting series with the analytic function $F$ above. Thus $F\in H^2$ with the stated boundary values.

In ordinary real $L^2(dx)$, $T_N$ is the Gram matrix of
$$
 \sqrt{2a}\, k,\quad \sqrt{2a}\,(-C) k,\quad\ldots,\quad
 \sqrt{2a}\,(-C)^{N-1} k.
$$
The target in $d_N$ is $u$. Signs may be removed by conjugating the matrix by a diagonal sign matrix. This construction needs only fractional parts, exponential convolutions and ordinary integration. Strict positivity follows because a nonzero polynomial times $F$ cannot vanish identically. Since $\int z^j F\,dm=f_0\mathbf1_{j=0}$ for $j\ge0$, projection and the $(0,0)$ cofactor give the displayed identity for $d_N$. The same cofactor or the Schur complement gives
$$
 \frac{\Delta_N}{\Delta_{N-1}}
   =\min_{P(0)=1,\ \deg P<N}\int |PF|^2\,dm . \tag{4}
$$
This proves monotonicity. In fact $d_N>0$ at every finite $N$. Otherwise a minimizing polynomial satisfies $PF=1$ throughout the disk, forcing $\zeta(s)$ to be rational in $s$. This is impossible because $\zeta(s)-1$ is positive and $O(2^{-s})$ along the positive real axis as $s\to+\infty$. Only the limiting question can give zero error.

## 3. Exact limiting logarithm

The zeros of $F$ in the disk are precisely the centered right sites in the $z$ coordinate. There are no real zeta zeros in the open critical strip by the alternating series. Hence a right site and its conjugate contribute twice the same positive term to $D$. The functional equation gives $\rho_*=0$ exactly under RH.

Here are details excluding any missing singular term in the logarithmic formula. The radial functions $F(rz)$ are uniformly bounded in $L^2(dm)$. Their positive logarithms are uniformly integrable since $\log^+ x\le x$. Jensen's formula bounds the integrals of the negative logarithms uniformly using $F(0)\ne0$. Along any subsequence approaching one, extract a further weak limit of the negative-log measures. On compact arcs away from $1$ the analytic continuation of $F$ implies local $L^1$ convergence of the logarithms. Indeed one factors the finitely many boundary zeros there and uses $|re^{i\theta}-e^{i\alpha}|^2=(1-r)^2+4r\sin^2((\theta-\alpha)/2)$. Thus the limit is the boundary negative logarithm times $dm$ plus a possible atom of mass $b\ge0$ at $1$.

For $0<x<1$ fixed apply the subharmonic Poisson upper bound at $x$ on the disk of radius $r>x$ and take that subsequence. With $P_x$ the circle Poisson kernel this gives
$$
 \log|F(x)|\le \int P_x \log^+|F|\,dm-bP_x(1).
$$
Divide by $P_x(1)$ and send $x\uparrow1$. The positive integral after division tends to zero by dominated convergence. The left side tends to zero since $s\to+\infty$ and $F(x)\to1$. Therefore $b=0$. Taking the limit in Jensen's formula, with monotone convergence of the disk zero contributions, gives
$$
 \int\log|F|\,dm=\log f_0+D. \tag{5}
$$
In particular $D<\infty$. Jensen for the polynomial in (4), followed by the arithmetic-geometric mean inequality, gives $A_N\ge D$.

## 4. A quantitative approximation by polynomials

Two estimates used here are proved in §§5–6. For $Y=\log^-|F|$, $T\ge0$ and $|u|\le\pi$ they are
$$
 E(T):=\int(Y-T)_+\,dm\le140000\,e^{-\sqrt{T/15}},\qquad
 \|F(e^{i(\cdot-u)})-F(e^{i\cdot})\|_{L^2(dm)}
       \le2200|u|^{1/16}. \tag{6}
$$

Let $L=\max(\log|F|,-T)$ on the boundary and define in the disk
$$
 B_T(z)=\exp\left(-\int\frac{\lambda+z}{\lambda-z} L(\lambda)\,dm(\lambda)\right).
$$
The real part in the exponent is the Poisson extension of $-L$. Thus $|B_T|\le e^T$, $|B_T F|\le1$ almost everywhere on the boundary and $B_T(0)=e^{-\log f_0-D-E(T)}$. For the boundary assertion it suffices to take the $L^2$ radial limit of the bounded analytic function, pass to an almost everywhere convergent subsequence and use Poisson convergence at Lebesgue points of $L$.

Let $P$ be the Fejér mean of $B_T$ with kernel $K_N(u)=N^{-1}|\sum_{j=0}^{N-1}e^{iju}|^2$. It has degree less than $N$ and the same value at zero. In the product $F P$ insert and subtract the shifted value of $F$ inside the convolution. The mean of the shifted products has norm at most one. For the difference use the second part of (6), the bound on $B_T$ and the integral triangle inequality. Since $K_N(u)\le\min(N,\pi^2/(Nu^2))$ on $[-\pi,\pi]$, splitting at $1/N$ gives $\int |u|^{1/16}K_N(u)\,dm(u)\le 4N^{-1/16}$. Hence
$$
 \|FP\|_2\le 1+8800 e^T N^{-1/16}.
$$
Apply (4) to $P/P(0)$ and take $T=(\log N)/32$. This gives the upper in (1). The small-value cutoff is used only in the proof of convergence. It does not enter the real determinant definition.

## 5. Small values on the line

For $k=0,1,\ldots$ work on $k\le t\le k+1$ and consider (3) on the disk about $s_k=2+i(k+1/2)$ of radius $15/8$. The modulus is at most $M=9(k+5)$ by (3), and at the center it is at least $1/4$ by $|\zeta(2+iv)|\ge1/\zeta(2)>1/2$ and $|(s_k-1)/s_k|\ge1/2$. Put $L_k=\log(4M)$. Jensen gives at most $L_k/\log(15/14)\le15L_k$ zeros in the open disk of radius $7/4$.

Factor out these zeros by the finite Blaschke product for the disk of radius $7/4$. The zero-free quotient there is bounded in modulus by $M$ by the maximum principle and has center modulus at least $1/4$. Apply Harnack to the nonnegative harmonic function $\log M$ minus the log modulus of this quotient. The segment on the critical line is at distance at most $\sqrt{5/2}<8/5$ from the center, so the Harnack factor is less than $23$. Each removed factor is at least $|t-\gamma_j|/4$ in modulus on the segment, by the disk Blaschke formula, where $\gamma_j$ is the imaginary part of its zero. Hence
$$
 Y(t)\le 23L_k+\sum_{j=1}^n\log(4/|t-\gamma_j|),\qquad n\le15L_k .
$$
The displayed logarithms are nonnegative. By the arithmetic-geometric mean applied to the $n$ factors and $\int_k^{k+1}|t-v|^{-1/2}dt\le2\sqrt2$,
$$
 \int_k^{k+1}\exp(Y(t)/(30L_k))\,dt
 \le e^{23/30}\,4\sqrt2<13 .
$$
For $n=0$ the bound follows directly. Integrating the exponential tail, then using conjugation and the circle measure, gives
$$
 E(T)\le\frac{20}{\pi}\sum_{k\ge0}
       \frac{390 L_k}{100+k^2}\,e^{-T/(30L_k)} .
$$
Now $T/(30L_k)+L_k/2\ge\sqrt{T/15}$, $e^{L_k/2}=6\sqrt{k+5}$ and $(k+5)^2\le(5/4)(100+k^2)$. The remaining sum $\sum_{n\ge5}\log(36n)n^{-3/2}$ is bounded by the integral from 4, namely $\log144+2<7$. This proves the first inequality of (6).

## 6. Translation continuity on the circle

For $0<v\le1$ the real function $h$ in §2 satisfies
$$
 \|h(\cdot+v)-h\|_2^2\le23\sqrt v .
$$
Indeed, the prefactor change costs at most $v^2$ after applying $|a+b|^2\le2|a|^2+2|b|^2$ and $\|h\|_2^2\le2$. For the fractional-part change one must bound twice
$$
 \int_0^\infty|\{e^v y\}-\{y\}|^2 y^{-2}dy .
$$
Above $v^{-1/2}$ the integral is at most $\sqrt v$. Below it the squared difference is at most $(e^v-1)^2y^2$ plus the indicator that $(y,e^v y]$ contains an integer. The smooth contribution is at most $4v^{3/2}$, and the crossing contribution is at most $(e^v-1)\sum_{j\le e/\sqrt v}1/j\le6\sqrt v$ by the elementary harmonic sum bound.

For $R\ge2$ average the translation estimate over $0<v<2/R$. The Fourier multiplier of the squared difference averages to $2(1-\sin(2t/R)/(2t/R))\ge1$ on $|t|\ge R$. By Plancherel,
$$
 \int_{|t|\ge R}|\widehat h(t)|^2\frac{dt}{2\pi}
 \le\frac{46\sqrt2}{3\sqrt R}<\frac{22}{\sqrt R}.
$$
On the circle $|F|^2=(1/4+t^2)|\widehat h(t)|^2$, so the $|F|^2\,dm$ mass over $|t|\ge R$ is at most $440/\sqrt R$. Its total mass is at most $40$.

Let $0<|u|\le3^{-4}$ and put $r=|u|^{1/4}$. On the circle within angular distance $2r$ of $1$, both the original and shifted integrals of $|F|^2$ are bounded by the mass within $3r$. There $|t|=a|\cot(\theta/2)|\ge a/(3r)$, so the norm of the difference on this part is at most $2\sqrt{440}\,r^{1/4}$. On the complement the whole segment of translation stays at angular distance at least $r$, hence $|t|\le20/r$. Differentiation of (3) gives $|dF/ds|\le2+4|s-1|\le4(1+|t|)$ on the line. Since $|dt/d\theta|=(100+t^2)/20$, the angular derivative is bounded by $2100r^{-3}$. This part of the norm is at most $2100|u|r^{-3}$. The sum is bounded by the second estimate of (6). For larger shifts the total mass bound suffices.

## 7. A numerical upper on the limiting excess

Put $H=3\cdot10^{12}$. [Platt and Trudgian, Theorem 1, p. 2](https://arxiv.org/pdf/2004.09765#page=2) put every site through this height on the line. For $w=\delta+i\gamma$ with $\delta>0$,
$$
 \log|q(w)|=\tfrac12\log\left(1+\frac{40\delta}{(10-\delta)^2+\gamma^2}\right)
 \le \frac{10}{\gamma^2}.
$$
Reflection pairs positive and negative displacements at each ordinate with the same multiplicity. Conjugation supplies the two signs of the ordinate. Thus $D\le10\sum_{\gamma>H}\gamma^{-2}$ with **all** upper-half-plane zeros counted with multiplicity on the right.

Use [Hasanalizade, Shen and Wong, Corollary 1.2 and Table 1](https://arxiv.org/pdf/2107.06506#page=1), [published in *Journal of Number Theory* 235 (2022)](https://doi.org/10.1016/j.jnt.2021.06.032). For $t\ge H$ the error in $N(t)-t\log(t/(2\pi e))/(2\pi)$ is at most $0.1038\log t+0.2573\log\log t+9.3675\le\log t$. Partial summation over $(H,\infty)$ gives
$$
 \sum_{\gamma>H}\frac1{\gamma^2}
 \le\frac{\log(H/(2\pi))+1}{2\pi H}
      +\frac{2\log H+1/2}{H^2}.
$$
The error includes the endpoint contribution at $H$. Using $\log H<29$, $\log(H/(2\pi))<27$ and $\pi>3.14$ gives
$$
 0\le D<1.5\cdot10^{-11},\qquad
 0\le\lim_N d_N<3\cdot10^{-11}.
$$
Together with (1) this is a finite upper on $A_N$ for every $N$. For the largest single displacement the direct bound $\rho_*\le10/H^2$ is sharper. The point of the determinant estimate is its control of the sum and the explicit positive real approximation to that sum. The small fixed upper does not exclude a positive limit. An independent proof of (2) is still required.

## 8. Refinement by horizontal displacement

The explicit preprint input in [Sphere §3](Sphere.md) gives a sharper numerical guard. By the logarithm inequality of §7, each right site costs at most $20\delta/\gamma^2$. For $s\ge0$ write
$$
 M_+(s)=\sum_{\gamma>H,\ \delta>0,\ \delta\ge s} m_w/\gamma^2 .
$$
The extra strict positivity at $s=0$ excludes the line. Reflection and §7 give $M_+(s)<7.5\cdot10^{-13}$ for every $s$. Also $M_+(i/10^4)$ is bounded by the right side $U_i$ of Sphere (4), with its stated [density constants](https://arxiv.org/pdf/2507.15184#page=2). Conjugation accounts for the two signs of $\gamma$. Integrating the right-site mass and using left endpoints for a decreasing function gives
$$
 D\le40\int_0^{1/2} M_+(s)\,ds
 \le\frac{40}{10^4}\sum_{i=0}^{4999}\min(7.5\cdot10^{-13},U_i)
 < 7.76\cdot10^{-12}.
$$
The last inequality is checked by **verify_moving.py** using the directed bounds from **verify_sign.py**. Consequently $\lim_N d_N<1.552\cdot10^{-11}$ with that additional input. Neither the convergence rate nor the identity in (1) requires the explicit density preprint.
