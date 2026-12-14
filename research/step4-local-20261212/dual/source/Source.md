# Stage A. Independent enclosure of the causal Weil pairing

At $L=49/4$ and $K=4$ the causal calculation agrees with the [Encabulator source at bdcc87b](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884/companions/discovery/analysis/weil_source.py) in all 81 centered matrix entries. On each of five unnormalized derivative probes and a constant control, the two calculations also agree separately on the gamma channel, the signed prime contribution before its factor $-2$, and the energy. All three adjacent derivative Gram determinants are strictly positive in both enclosures.

Here agreement means interval overlap. The operator identities below justify comparing the real quantities. This is a finite source check. It uses no zero list and supplies no bound uniform in length.

## 1. Measurements and replay

Set $f_j=D^j(D^2-1/4)\sin^8(\pi x/L)$ on $[0,L]$, extended by zero. Write $C=[X,U]U^{-1}$ and $c_j=\Re\langle f_j,Cf_j\rangle$. Each displayed $c_j$ has absolute error at most $10^{-24}$, and the energies are rounded for orientation.

| $j$ | $c_j$ | $u_j=W_L(f_j,f_j)$ |
|---:|---:|---:|
| 0 | $-0.000114446213330061523764$ | $3.764484894\cdot10^{-16}$ |
| 1 | $-0.236819426905553144653233$ | $7.524147709\cdot10^{-14}$ |
| 2 | $-0.478383598613960846131649$ | $1.505370655\cdot10^{-11}$ |
| 3 | $-1.066766913695403200823769$ | $3.023225343\cdot10^{-9}$ |
| 4 | $-2.707668190566185334872388$ | $6.170175163\cdot10^{-7}$ |

For example, $\langle f_0,Gf_0\rangle$ is about $-2.55320693627$, while $\langle f_0,2Ef_0\rangle$ is about $2.55297804384$. Their sum is negative. An upper certificate $c_0\le 0$ alone would miss strict positivity here. The exact tolerance for overestimating $c_j$ when proving $u_j>0$ with exact other channels is $u_j/2$.

Run from this directory with Python 3.11 or later and the pinned checkout.

~~~sh
python3 -IB source.py /path/to/Encabulator | cmp - source.txt
python3 -IOB source.py /path/to/Encabulator | cmp - source.txt
~~~

[The script](source.py) uses standard Python integer and fraction arithmetic. The independent computation finishes before importing the reference module, whose file digest is checked. [The log](source.txt) records outward cells. An integer $v$ at unit $10^{-k}$ means the closed interval $[v,v+1]10^{-k}$, also for negative $v$. The internal causal energy, matrix and determinant intervals have width less than $10^{-70}$. The cells in the log are wider. The determinant values $u_j u_{j+2}-u_{j+1}^2$ are about $5.665216015\cdot10^{-30}$, $8.578594932\cdot10^{-25}$ and $1.485091504\cdot10^{-19}$.

## 2. Causal algebra before compression

On $L^2[0,L]$ let $R_a$ be the zero-extended right shift by $a\ge0$, let $X$ multiply by $x$, and let $K_\pm$ denote convolution with $e^{\pm x/2}\mathbf 1_{x\ge0}$. Write
$$
 S=\sum_{n\le e^L}n^{-1/2}R_{\log n},\qquad
 U=(I-K_-)S,\qquad P=[X,S]S^{-1}.
$$
These are finite-interval operators. $R_aR_b=R_{a+b}$ and shifts at distance at least $L$ vanish as operators. $S-I$ is nilpotent since every delay is at least $\log2$. Its finite convolution inverse has coefficients $\mu(n)/\sqrt n$ by $\sum_{d\mid n}\mu(d)=\mathbf1_{n=1}$. On an absolutely convergent Laplace line the corresponding causal transform of $U$ is $(w-1/2)\zeta(w+1/2)/(w+1/2)$. No inversion on the critical line is needed.

The commutator $[X,R_a]=aR_a$ gives
$$
 P=\sum_{n\le e^L}\frac{\log A_n}{\sqrt n}R_{\log n},
 \qquad A_n=\prod_{d\mid n}(n/d)^{\mu(d)} .
$$
Indeed $\sum_{q\mid n}\log A_q=\log n$, so unique divisor inversion gives $\log A_n=\Lambda(n)$ by prime factorization. The program first solves the inverse recurrence on **all** integers through $208981$. It forms the integer numerator and denominator of each $A_n$ and verifies exact division. Only for $A_n>1$ does it determine the exponent $k$ with $n=A_n^k$. This independently recovers the 18,855 nonzero delays. The entire ordered list is checked against the reference sieve before comparing the ledger hash. The endpoints satisfy $208981<e^L<208982$ and $L^4<e^L<L^5$.

Causal convolution gives $K_-K_+=K_+-K_-$ and $(I-K_-)^{-1}=I+K_+$. Moreover $[X,K_-]$ has kernel $xe^{-x/2}$ at positive delay, so $[X,K_-](I+K_+)=K_+-K_-$ by integration. All causal convolutions commute, giving
$$
 C=[X,U]U^{-1}=P-K_++K_- .
$$
This computes the actual observation on $h_j=U^{-1}f_j$ by finite convolution identities. No matrix product of projected operators is substituted for an operator product.

In the physical normalization write $G$ for the gamma multiplier $\Re\psi(1/4+it/2)-\log\pi$ with Fourier measure $dt/(2\pi)$. Here $\psi=\Gamma'/\Gamma$. For a real function $f$ put $r(s)=\int_0^{L-s}f(v+s)f(v)\,dv$ on $[0,L]$, and abbreviate
$$
 g=\langle f,Gf\rangle,\qquad p=\sum_n\frac{\log A_n}{\sqrt n}\,r(\log n),
 \qquad a=\int_0^L e^{s/2}r(s)\,ds,\qquad b=\int_0^L e^{-s/2}r(s)\,ds .
$$
In the sum only $n\le e^L$ occur. The classical Weil pairing has pole kernel $e^{|x-v|/2}+e^{-|x-v|/2}$ and prime channel $-(P+P^*)$. Thus
$$
 W_L(f,f)=g+2(a+b)-2p
          =g+4b-2c,\qquad c=\Re\langle f,Cf\rangle=p-a+b.
$$
Since $E=K_-+K_-^*$, $4b=\langle f,2Ef\rangle$. These identities also apply to the real part of polarized entries using their symmetrized correlations. The project uses the [direct equation (4.4) normalization](https://github.com/HMarcusWH/zeta-23-lean/blob/f6471f0e2027e2aaaca1315e0768826ee01e5840/Zeta23/CCM/CanonicalSourceChannels.lean), where $g$ is the **negative** of the stored Archimedean channel.

## 3. Analytic correlations

Put $\omega=2\pi/L$, $t_m=m\omega$. All needed correlations are of the form
$$
 r(s)=\sum_{m=0}^4\big(c_m(L-s)\cos(t_ms)+d_m\sin(t_ms)\big).
$$
Here $c_m,d_m$ are correlation coefficients, separate from the measured scalar $c$. The unnormalized Fourier coefficients of $f_0$ are
$$
 q_m=-(t_m^2+1/4)(-1)^{|m|}\binom8{4+m}/256,\qquad -4\le m\le4 .
$$
For $m>0$ use
$$
 c_m=2q_m^2,\qquad
 d_m=-4q_m\sum_{\substack{-4\le n\le4\\n\ne m}}\frac{q_n}{t_m-t_n},
 \qquad c_0=q_0^2,\quad d_0=0 .
$$
Indeed the off-diagonal exponential correlation is $(e^{it_ns}-e^{it_ms})/(i(t_m-t_n))$ before multiplication by $q_m q_n$. Pairing opposite frequencies gives the formula. The zero extensions have sufficient endpoint vanishing since $\sin^8$ vanishes to order eight. Integration by parts gives $r_{j+1}=-r_j''$ for $j<4$, implemented by replacing $(c_m,d_m)$ with $(t_m^2 c_m,t_m^2 d_m-2t_m c_m)$. The same differentiation shows that the mixed physical entry at $(j,j+2)$ is $-u_{j+1}$.

For the normalized modes $L^{-1/2}e^{it_m x}$, real symmetrization gives $(L-s)\cos(t_ms)/L$ on the diagonal and $(\sin(t_ns)-\sin(t_ms))/(2\pi(m-n))$ off it. Integrating these correlations independently yields all 81 entries. In the reference projection the physical coordinates of $f_j$ are $\sqrt L\,i^j q_m t_m^j$, so a diagonal contraction carries the factor $L$ and the $(j,j+2)$ cross term carries $-L$. The unnormalized constant $1$ has squared norm $L$.

For a real rate $\lambda\ne0$, set $z=(\lambda-it_m)^{-1}$. The integrals of the two basis functions against $e^{-\lambda s}$ are
$$
 L\Re z-(1-e^{-\lambda L})\Re z^2,\qquad
 (1-e^{-\lambda L})\Im z.
$$
They follow by integration and $e^{it_mL}=1$. They give the two causal exponential terms at $\lambda=\mp1/2$.

## 4. Gamma channel without the source evaluator

Let $\lambda_n=2n+1/2$. Expanding the digamma in partial fractions and using Fourier inversion gives
$$
 g=(\psi(1/4)-\log\pi)r(0)+
 2\sum_{n\ge0}\left(\frac{r(0)}{\lambda_n}
                    -\int_0^L r(s)e^{-\lambda_n s}\,ds\right).
$$
For quadratic tests the differences in the frequency multiplier are nonnegative, so monotone convergence applies after removing the constant. The Fourier transforms are $O((1+|t|)^{-1})$, sufficient for the logarithmic multiplier. Polarization gives the mixed entries. The series on the physical side converges absolutely for these Lipschitz correlations.

With $v=1/4-it_m/2$ and $z_n=(\lambda_n-it_m)^{-1}$, the respective coefficients multiplying $c_m,d_m$ are
$$
 \begin{aligned}
 &L(\Re\psi(v)-\log\pi)+\tfrac12\Re\psi'(v)
              -2\sum_{n\ge0}e^{-\lambda_nL}\Re z_n^2,\\
 &\Im\psi(v)+2\sum_{n\ge0}e^{-\lambda_nL}\Im z_n .
 \end{aligned}
$$
This follows by the preceding two elementary integrals. After ten terms the omitted series in either coefficient has magnitude at most $4e^{-\lambda_{10}L}$ since $|z_n|<1$ there and $e^{-2L}<1/2$.

To compute the two special functions, shift by 96 using $\psi(v+1)=\psi(v)+1/v$ and its derivative. At $w=v+96$ the Euler–Maclaurin expansion used is
$$
 \psi(w)=\log w-\frac1{2w}
  -\sum_{k=1}^{32}\frac{B_{2k}}{2k\,w^{2k}}+R(w).
$$
The corresponding expansion for $\psi'$ is the derivative. The periodic Bernoulli remainder for the sum of $(w+x)^{-1}$ gives bounds
$$
 |R(w)|\le \frac{|B_{64}|}{64\cdot96^{64}},\qquad
 |R'(w)|\le \frac{|B_{64}|}{96^{65}}.
$$
Indeed $\sup_x|B_{64}(\{x\})|\le|B_{64}|$ by the absolutely convergent cosine series. Bound the remainder integrands by $|B_{64}|(96+x)^{-65}$ and $65|B_{64}|(96+x)^{-66}$ respectively. The Bernoulli numbers are generated from the rational binomial recurrence with $B_0=1$ and $\sum_{k=0}^j\binom{j+1}k B_k=0$ for $j\ge1$. The complex logarithm uses $\tfrac12\log(|w|^2)$ and $\arctan(\Im w/\Re w)$ in the right half-plane.

## 5. Rounding and controls

All computations before decimal display use integer enclosures on a grid with unit $2^{-288}$. Product endpoints are extrema of the four products before rounding. Division checks a positive denominator and bounds its reciprocal. Integer square root gives consecutive grid endpoints. The program uses explicit exceptions in both Python modes.

* The $\pi$ formula is $4(\arctan(1/2)+\arctan(1/3))$. All arctangent series use the first omitted absolute term as a remainder bound, with verified argument caps $1/2,17/50,1/64$ for the two constants and the complex logarithm.
* For integer logarithms, take out powers of two. Use $2\operatorname{atanh}(x)$ for $0\le x\le1/3$ with 100 terms. The remainder is at most $2(9/8)/(201\cdot3^{201})$, less than one grid unit. Monotonicity handles interval arguments. For $e^{L/2}$ the first omitted term of order 160 is multiplied by $(1-L/322)^{-1}$.
* For a delay angle $0\le\theta\le8$ use $y=\theta/16$. The cosine and $\sin(y)/y$ recurrences start with one and use factors $1-y^2 z/(k(k\mp1))$ for decreasing even $k$ from 64 to 2. Each exact intermediate remains between zero and one. The omitted terms are at most $2^{-66}/66!$, less than one grid unit. Four complex doublings recover the first frequency, followed by multiplication for the remaining harmonics.
* The check removes the first delay $\log2$, reverses each causal exponential in $C$ separately, substitutes $E$ for $2E$, and drops the factor $L$ in the reference normalization. The resulting intervals are disjoint from the correct ones on each of six probes. Removing the last event is also rejected at the ordered-list and digest checks.
* Reversing the entire pole contribution leaves all five derivative probes unchanged. In fact integration by parts twice against $e^{\pm x/2}$ annihilates $(D^2-1/4)\sin^8$, and the additional derivatives preserve the zeros of those transforms. The measured $a+b$ intervals contain zero. The constant control has nonzero pole contribution and separates the reversed sign.

The source computation eliminates the exact inverse algebraically at this one length. It supplies neither a dual residual estimate on larger supports nor an estimate on the growth of the inverse.
