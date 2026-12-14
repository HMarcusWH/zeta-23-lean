# R11 · From the discrete deficit to the Encabulator ramp

**Paper proof of the implication named in the repository.** The [source](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICARound6/PrimeDeficit/Source.lean) defines both energies and the proposition `MissingPrimeDeficitToLiteralGBridge`. Sections 1–2 prove the implication for these definitions. Sections 3–5 give a stronger comparison. Proving the antecedent `LargePrimeDeficitSubpower` independently remains the major arithmetic question. No implication to the separate character-weighted source is assumed.

## 1. The integer identity

Write $U=2^{\lfloor\log_2N\rfloor}$ and $z=U^{2/3}$ for $U\le N<2U$. Use natural logarithms except in the dyadic index. Let $D_N$ be `largePrimeDeficit`, $G$ the [signed ramp](Cofinal.md), and $\{x\}=x-\lfloor x\rfloor$. Use exactly the discrete mean, even at prime divisors of $N$. Put
$$
 \begin{aligned}
 D_N&=\gamma_E N-\sum_{p\le z}\log p\,\frac{p+1}{2p}
       -\sum_{z<p\le N}\log p\,(1-\{N/p\}),\\
 A_N&=\sum_{p\le z}\log p\,\left(\{N/p\}-\frac{p-1}{2p}\right),\\
 Q_N&=\sum_{k\ge2,\ p^k\le N}\log p\,(1-\{N/p^k\}),\\
 S_N&=\log(N!)-N\log N+N .
 \end{aligned}
$$
In these sums $p$ is prime. The factorial identity $\sum_{n\le N}\Lambda(n)\lfloor N/n\rfloor=\log(N!)$ follows by summing $\sum_{d\mid m}\Lambda(d)=\log m$. Splitting the ramp by that identity gives
$$
 \boxed{G(N)=D_N+A_N-Q_N+S_N.} \tag{1}
$$
Here $Q_N\ge0$, and $0\le S_N\le1+\log N$ by integral comparison. On any unit cell with $N\asymp U$, $G$ varies by $O(\log^2(2U))$ since away from its knots its derivative is $\sum_{n\le x}\Lambda(n)/n-\log x+\gamma_E$. Entering terms vanish at their knots.

## 2. Short elementary proof of the missing implication

For integer $K\ge64$ put $B=K^{3/2}$ and use the exact source energies
$$
 E_D(K)=\sum_{K\le N\le\lfloor B\rfloor}\frac{[D_N]_+^2}{N(N+1)},\qquad
 E_G(K)=\int_K^B [G(x)]_+^2\,\frac{dx}{x^2}.
$$
The sum includes the full final cell, even if $B$ is an integer. The cell measure is exactly $1/(N(N+1))$.

On one dyadic block expand each centered prime sawtooth in the nonzero frequencies $h/p$, $1\le h<p$. The constant coefficient vanishes because the residues are $0,\ldots,p-1$. Parseval with the normalized discrete transform bounds the total squared coefficient mass after multiplying by $\log p$ by $z\log^2(2z)$. The frequencies are distinct modulo one and separated on the circle by $z^{-2}$, by reduced fractions.

Over the $U$ consecutive integers the absolute Gram entry for two distinct frequencies is at most $1/(2\|\alpha-\beta\|_{\mathbb R/\mathbb Z})$ by the geometric series. On either side of a fixed frequency the $l$-th point up to the antipode is at least $l z^{-2}$ away. There are at most $z^2$ points. Hence the absolute row sums are $O(U+z^2\log(2z))$ with the diagonal included. Bounding a cross product by half the sum of squares gives
$$
 \sum_{U\le N<2U}|A_N|^2
 \ll (U+z^2\log(2z))z\log^2(2z)\ll U^2\log^3(2U). \tag{2}
$$
This calculation exposes the role of the exponent $2/3$. It makes $z^3=U^2$.

By (1), throughout the cell $[G(x)]_+\le [D_N]_++|A_N|+O(\log^2(2N))$. Squaring with coefficient 2 for the first term, using (2) on every intersecting dyadic block and the full final cell as an upper bound gives
$$
 \boxed{E_G(K)\le 2E_D(K)+O(\log^4 K).} \tag{3}
$$
For any prescribed $\eta>0$, invoke the antecedent with $\eta/2$ and a lateness threshold larger than the requested real $Y_0$ and large enough that $2K^{\eta/2}+C\log^4 K\le K^\eta$. Take $Y=K$ in the conclusion. This proves exactly the one-way proposition. There is no need to identify the ramp with a separately named analytic function for this implication.

The converse with cofinal real $Y$ also follows at subpower precision. Take $K=\lfloor Y\rfloor$. The complete integer cells overhang $[Y,Y^{3/2}]$ by at most one unit at either end. Their extra energy is $O(\log^4 Y)$ using the trivial $G(x)=O(x\log^2(2x))$. Use (1) in the opposite direction with $Q_N\ll\sqrt N\log^2(2N)$ by counting prime powers. The same row argument gives $E_D(K)\le2E_G(Y)+O(\log^5 Y)$. Again halve the target exponent before choosing $Y$.

## 3. Stronger result with a short-interval prime estimate

In fact the small-prime error has **finite total weighted square**,
$$
 \sum_{N\ge2}\frac{|A_N|^2}{N^2}<\infty . \tag{4}
$$
The following proof uses [Zaccagnini's theorem, Acta Arithmetica 84 (1998), p. 225](https://bibliotekanauki.pl/articles/1390756.pdf#page=1) with $\varepsilon(x)=0$. This input is unnecessary for (3).

Write $L=\log U$ and $d=\log L/L$ for large $U$. In each positive frequency choose $1\le h\le p/2$, using the matching negative frequencies without duplicating $p=2$. With $e(v)=\exp(2\pi i v)$ the exact coefficient is
$$
 c_{p,h}=-1/(p(1-e(-h/p))),\qquad |c_{p,h}|\ll1/h .
$$
The coefficients at negative frequencies are conjugates. Group the primes into dyadic pieces $P<p\le Q\le2P$, intersected with $p\ge2h$. In each group and at fixed $h$ write $T_h(N)=\sum c_{p,h}\log p\,e(Nh/p)$, with the piece implicit. In this section the norm is $\ell^2(U\le N<2U)$.

For any finite complex measure on the circle, the sum of squares of its Fourier coefficients in this block is bounded by $C U^2$ times the squared $L^2$ norm of the moving mass of an arc of length $1/(4U)$. Indeed the Fourier coefficients of that arc have modulus at least $c/U$ throughout the block, so this follows from Parseval. The sign of the Fourier convention may be reversed. Two atoms whose arcs meet must have $|p-p'|\ll P^2/(Uh)$ because $h/p$ lies in $[0,1/2]$. Each overlap has length at most $1/(4U)$. Consequently
$$
 \|T_h\|_2\ll \frac{L}{h}\left(\sqrt{UP}+\frac{P^{3/2}}{\sqrt h}\right). \tag{5}
$$
Summing by the triangle inequality over the pieces with $P<z/L^4$ or $h>L^6$ gives $O(\sqrt{Uz} L^2+U/L^2)$. In detail the first term uses $\sum_{h\le 2P}1/h\ll L$ and a geometric sum in $\sqrt P$. The second uses $\sum_{h>H}h^{-3/2}\ll H^{-1/2}$ and a geometric sum in $P^{3/2}$. The exact coefficient bound was used for every large harmonic.

On the remaining pieces replace $c_{p,h}$ by $-1/(2\pi i h)$ at cost $O(1/p)$ before multiplying by $\log p$. Summed over the retained harmonics and primes this is $O(L^8)$ pointwise. Consider the unweighted exponential sum with $\log p$ weights on one retained piece, subtracting its continuous analogue $\int_P^Q e(Nh/t)\,dt$. Apply the same arc estimate to the pushforward of $d\vartheta(t)-dt$ under $t\mapsto h/t$, with $\vartheta(t)=\sum_{p\le t}\log p$. Now $h\le L^6\ll P$, so there is no cutoff at $2h$.

Write $Y=P^2/(Uh)=P^{1/2+o(1)}$. Before clipping at the two ends of the piece, an arc corresponds to $(t-y(t),t]$, with $y(t)\asymp Y$ and arc-location differential of absolute value $(h/t^2)\,dt$. For instance an arc from $h/t$ to $h/t+1/(4U)$ has $y(t)=t^2/(4Uh+t)$. Changing interval endpoint conventions affects only null sets here. The clipped arcs have parameter measure $O((h/P^2)Y)$ and mass $O(YL)$.

For fixed lengths $y\asymp Y$, the cited theorem gives uniformly
$$
 \int_P^{2P}|\vartheta(t)-\vartheta(t-y)-y|^2\,dt\ll PY^2d^2.
$$
Indeed $y\ge P^{1/6}$ eventually, $\log P\asymp L$ and replacing the prime count times $\log t$ by the log-weighted sum costs $O(Y^2/P)$ pointwise. For the variable length bracket $y(t)$ by a grid of $O(1/v)$ fixed lengths of spacing at most $vY$, with $v=d^{2/3}$. Monotonicity bounds the absolute error by the larger of the two neighboring errors plus $vY$. Summing squared grid errors and adding $O(Pv^2Y^2)$ gives $O(PY^2d^{4/3})$. The clipped-end allowance $O(Y^3 L^2)$ is smaller in this scale. Thus the squared moving mass integral is
$$
 \ll\frac h{P^2}\, P Y^2 d^{4/3}
 =\frac{P^3}{h U^2}d^{4/3}.
$$
After Parseval the norm is $O(P^{3/2}d^{2/3}/\sqrt h)$. The continuous integral has absolute value $O(P^2/(Uh))$ by integration by parts, whose block norm is negligible on this scale since $P\le U^{2/3}$. Restore the coefficient $O(1/h)$ and sum over pieces and harmonics. This proves
$$
 \|A\|_2\ll U d^{2/3}.
$$
The errors $O(\sqrt{Uz}L^2+U/L^2+\sqrt U L^8)$ fit this estimate. The dyadic series $\sum_{k\ge 3}(\log k/k)^{4/3}$ converges, proving (4).

## 4. The prime-square term that survives

With $\kappa=2+\zeta(1/2)$ one has
$$
 Q_N=\kappa\sqrt N+O(\sqrt N/\log N).
$$
The sum from $k\ge3$ is $O(N^{1/3}\log^2 N)$. In the square term use $u=p/\sqrt N$, $f(u)=1-\{u^{-2}\}$ for $0<u\le1$. The part below $1/\log N$ costs $O(\sqrt N/\log N)$ by Chebyshev, and $f$ has total variation $O(\log^2 N)$ on the rest. Partial summation with $\vartheta(t)=t+O(t/\log^4 t)$, for example [Broadbent et al.](https://arxiv.org/abs/2002.11068), gives the claimed error on replacing the sum by the integral. The variation bound includes the exact value at each jump. The identity
$$
 \int_0^1 f(u)\,du=1-\tfrac12\int_1^\infty\{x\}x^{-3/2}\,dx
 =2+\zeta(1/2)
$$
uses the continued fractional-part formula for zeta. In particular $\kappa\ge\int_{1/\sqrt2}^1(2-u^{-2})\,du=3-2\sqrt2>0.17$.

Combining this estimate with (1), (4) and the unit-cell derivative bound proves
$$
 \boxed{\int_2^\infty
 |D_{\lfloor x\rfloor}-G(x)-\kappa\sqrt{x}|^2\frac{dx}{x^2}<\infty.} \tag{6}
$$
This is an unconditional comparison of functions. On every interval $[K,B]$, uniformly in $B\ge K$, the difference between the two positive-part norms for $D_{\lfloor x\rfloor}$ and $G(x)+\kappa\sqrt x$ is $o(1)$ as $K\to\infty$ by the triangle inequality and the Lipschitz property of the positive part. Thus $\sqrt{E_G(K)}\le\sqrt{E_D(K)}+o(1)$, using $\kappa>0$ and the complete final cell. Reverse comparison without the shift would incorrectly discard a main term.

## 5. The sharp dichotomy at the exact source normalization

Under RH write
$$
 H(t)=\sum_\gamma b_\gamma e^{i\gamma t},\qquad
 b_\gamma=\frac{m_\gamma}{1/4+\gamma^2}.
$$
The sum runs over distinct signed ordinates and incorporates multiplicities. The explicit formula in [Cofinal](Cofinal.md) gives $G(x)/\sqrt x=H(\log x)+O(x^{-1/2})$. Under RH $\sum b_\gamma=2+\gamma_E-\log(4\pi)<.047$ by the identity at $x=1$, much smaller than $\kappa$. Thus $H+\kappa$ is positive everywhere. By (6), up to a change in norm tending to zero, the discrete positive energy is the full square integral of $H(t)+\kappa$ from $\log K$ to $\log(\lfloor K^{3/2}\rfloor+1)$. This interval has length $\tfrac12\log K+o(1)$. The mean of every nonconstant exponential on such intervals tends to zero uniformly in the initial point. Absolute summability permits passing to the mean term by term in the double series. If RH fails, the lower estimate of [Cofinal §3](Cofinal.md) applies verbatim with $A=\log K$, $B=3A/2$ and gives eventual positive-power growth for the ramp energy. Use (3) to transfer that growth. Hence
$$
 \lim_{K\to\infty}\frac{E_D(K)}{\log K}
 =
 \begin{cases}
 \displaystyle\frac12\left(\kappa^2+\sum_\gamma b_\gamma^2\right)&\text{under RH},\\
 +\infty&\text{if RH fails}.
 \end{cases} \tag{7}
$$
The finite alternative lies strictly between $0.145$ and $0.147$. For an elementary enclosure use $0.539<\kappa<0.540$ (see the rational check using the alternating series) and $\sum b_\gamma^2\le(\sum b_\gamma)^2<.047^2$. Thus **$E_D(K)\le0.147\log K$ at arbitrarily large integer $K$ is equivalent to RH**. The same assumptions show $E_D(K)\ge0.145\log K$ eventually unconditionally by the dichotomy. The lower bound rules out seeking a little-oh improvement past this scale. It does not give the needed upper.

For orientation, even without the sharpened estimate (6), (3) and its converse at integer endpoints show that $E_D$ has the same positive-power growth rate as the quadratic ramp whenever $\Theta>1/2$. The sharpened estimate resolves the logarithmic scale where a polylogarithmic loss would obscure the leading term.
