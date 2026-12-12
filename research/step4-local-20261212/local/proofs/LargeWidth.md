# An unconditional joint range for the actual matrix

This gives a quantitative successor to [Scale §6](Scale.md). Use its exact vectors, let $n$ run through the integers, $p=n+\lfloor\sqrt n\rfloor$ and let $q$ be real. Put
$$
 L=q/\sqrt p,\qquad
 h(v)=\sqrt{3/(4\pi)}\,e^{-3v^2/4},\qquad
 B=h^{(4)}(0),\qquad I=\int_{\mathbb R}|h^{(4)}(v)|\,dv .
$$
For each fixed $c>0$, uniformly for $q\ge c e^{n/2}/\sqrt n$ and $0\le t-n\le e^{-(\log n)^2}$, the physical Gram matrix satisfies
$$
 \boxed{\quad
 \liminf_{n\to\infty}\ \inf_{q,t}
 \frac{\lambda_{\min} A_{q,n}(t)}{B L^5\log L}
 \ \ge\ 1-\frac{4I}{cB},\qquad
 7.642<4I/B<7.643 .
 \quad} \tag{1}
$$
In particular $q\ge 8e^{n/2}/\sqrt n$ gives a lower bound of $0.04 B L^5\log L$ for all sufficiently large $n$. The threshold in $n$ is unspecified. The constant eight is sufficient. No claim of optimality is intended. This proof uses neither a verified zeta height for the tail nor the geometric comparison. The particular exact low ordinates can be replaced here by any two fixed bounded frequencies.

## 1. Normalization of the diagonal entries

We use the kernel $K=g_a*g_b$ and transforms in [Moving §1–2](Moving.md). The scaled density $F_p(v)=L^{-1}f(v/L)$ is the convolution of $p$ uniforms of radius $1/\sqrt p$ and the dyadic uniforms of radii $2^{-l}/\sqrt p$. Its Fourier transform tends locally uniformly to $e^{-\xi^2/6}$ by the power series. In the complex transform the same series gives
$$
 T_d(w)=\exp\left((w-id)^2/(6L^2)+o(1)\right),\qquad
 |\gamma|\le R L,\quad |\delta|\le 1/2,\quad d=a,b
$$
for each fixed $R$. The error is uniform as $n\to\infty$. The dyadic logarithms are $O_R(1/p)$.

For every fixed integer $j\ge0$, the $j$th derivative of $F_p$ has uniformly bounded $L^1$ norm for all sufficiently large $p$. To see this, split the $p$ main factors into $j$ blocks of comparable sizes for $j\ge1$. Each block has a symmetric decreasing density. This follows by convolution, since the overlapping length of two centered intervals decreases with the displacement and one can integrate interval indicators over all levels. Its maximum is $O_j(1)$ by Fourier inversion. Indeed the integral of $|\sin(\xi/\sqrt p)/(\xi/\sqrt p)|^{\lfloor p/j\rfloor}$ is bounded. Use $e^{-c_0 y^2}$ for $|y|\le1$, a constant less than one for $1\le |y|\le2$, and $1/|y|$ beyond two, with $y=\xi/\sqrt p$. Thus each block derivative has variation at most twice that maximum. Assign one derivative per block and keep the dyadic law unchanged.

It follows by integration by parts on the scaled support that
$$
 |T_d(w)|\ll_j(1+|\gamma|/L)^{-j}
$$
uniformly on the strip, since $(p+1)/q=o(1)$ and the real exponential and modulation together with their fixed derivatives stay bounded in the scaled variable. By Riemann–von Mangoldt, the measures $\sum_w m_w\delta_{\gamma/L}/(L\log L)$ converge on compactly supported continuous tests to $dv/(2\pi)$ on the whole line. The preceding decay and the count $O(T\log(2T))$ control the tails by dyadic summation. Consequently both diagonals obey
$$
 \frac{Q(g_d)}{L^5\log L}\ \longrightarrow\
 \frac1{2\pi}\int_{\mathbb R} v^4e^{-v^2/3}\,dv=B .
$$
The limit follows from $(w^2-1/4)^2/L^4=(\gamma/L)^4+o(1)$ on compact scaled bands. No assumption on the actual horizontal displacements was made.

## 2. Kernel limits and variation

Define $H_{q,n}(v)=L^{-5} K(v/L)$. In the scaled variable this is the convolution of
$$
 (\partial_v^2-1/(4L^2))(e^{idv/L}F_p(v)),\qquad d=a,b .
$$
The $L^1$ derivative bounds above give $\|H_{q,n}'\|_1=O(1)$. Also
$$
 \|H_{q,n}-h^{(4)}\|_1=o(1). \tag{2}
$$
Here are details justifying the full-line convergence. The Fourier transform of $H_{q,n}$ is
$$
 (\xi^2+1/(4L^2))^2
 \widehat F_p(\xi-a/L)\widehat F_p(\xi-b/L)
$$
in the real Fourier convention $e^{-i\xi v}$. It converges locally uniformly to $\xi^4 e^{-\xi^2/3}$, with arbitrary fixed polynomial decay by the derivative bounds. Its first derivative is uniformly bounded in $L^2$, since $|\widehat F_p'|\le\int |v|F_p(v)dv=O(1)$ by the variance and there is always an undifferentiated rapidly decaying factor. Plancherel bounds $\|v H_{q,n}\|_2$ uniformly, giving an $O(R^{-1/2})$ bound on the $L^1$ tails by Cauchy–Schwarz. Fourier inversion gives uniform convergence on compact intervals, proving (2).

In particular $\|K'\|_1=O(L^5)$. For every complex $\omega$ of modulus one, (2) and the zero integral of $h^{(4)}$ give
$$
 \int [\Re(\omega K(u))]_+\,du
 \le (I/2+o(1)) L^4
$$
uniformly in $\omega$. This step is useful because the prime weights are positive.

## 3. Short prime intervals

Put $x=e^t$. The kernel support has radius $2(p+1)/q=o(1)$. Partition an interval covering its image $y=xe^{-u}$ into consecutive intervals of length $s=\sqrt x/(\log x)^3$, extending the two ends by at most one cell. All $y$ in the union are $x(1+o(1))$ uniformly. On each cell $J$,
$$
 \sum_{m\in J}\Lambda(m)\le (4+o(1))s .
$$
Indeed the [Brun–Titchmarsh bound in Harman, Lemma 2](https://repository.royalholloway.ac.uk/file/79ecc035-e26b-2eeb-aad0-589ab7793cf4/11/sumofdigitsrev.pdf#page=4) is $2s/\log s$ for the count of primes. Multiply by $\log x+o(1)$. For every power $k\ge2$ consecutive $k$th powers around $x$ are separated by $\gg\sqrt x$, so the other contributions are $O(\log^2 x)$ per cell.

Take $\omega$ rotating the complex prime sum into the nonnegative real ray, and let $U(y)=[\Re(\omega K(t-\log y))]_+$. On a cell the supremum of $U$ is at most its average plus its variation. The total variation on the union is at most $\|K'\|_1$. The physical local formula in [Moving §5](Moving.md) now gives
$$
 \begin{aligned}
 |Z_{q,n}(t)|
 &\le (4+o(1))x^{-1/2}\left(\int U(y)dy+s\|K'\|_1\right)
     +O(e^{-5t/2}L^4)\\
 &\le (2I+o(1))\sqrt x\, L^4+O(L^5/(\log x)^3)+O(e^{-5t/2}L^4).
 \end{aligned}
$$
The last error uses $\|K\|_1=O(L^4)$ and sums the trivial terms geometrically. The estimates also apply when the whole kernel image is smaller than one cell. Since $L\ge(c+o(1))e^{n/2}/n$ and $\log L\ge(1/2-o(1))n$, division by $BL^5\log L$ gives an upper limit $4I/(cB)$. Subtract the mixed modulus from the smaller diagonal to obtain (1).

## 4. Constant and scope

With $v_\pm=\sqrt{2(3\pm\sqrt6)/3}$ the positive zeros of $h^{(4)}$,
$$
 I=4(h'''(v_-)-h'''(v_+)),\quad
 h'''(v)=(27v/4-27v^3/8)h(v),\quad B=27h(0)/4 .
$$
The rational interval check in **verify_moving.py** encloses the ratio in (1). The coefficient $1-7.643/8$ exceeds $0.04$.

This estimate proves a joint upper on the mixed entry relative to the diagonal even as both parameters grow. It uses the small total prime weight that fits at the much narrower physical scale. In [Moving](Moving.md) the parameter is at most $n\lceil\log_2 n\rceil$. At the top of that range the support still shrinks, but substituting that scale into the prime estimate leaves an exponential factor of order $e^{n/2}$ up to powers of $n$. The simultaneous detection and positivity ranges have no asymptotic overlap. In particular (1) gives no passage from the large exponential scale down to the detectable one.
