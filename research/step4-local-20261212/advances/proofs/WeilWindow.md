# A larger positive window at every cutoff

**Theorem.** For the canonical matrix in the Step 4 continuation and every integer cutoff $K\ge0$,
$$
 M_{\mathrm{canonical}}(L,K)\succeq e^{-40001} I
 \qquad(0<L\le17/4).
$$
The same lower bound holds for every complex smooth Weil test supported on an interval of length at most $17/4$, in physical squared norm. This improves the length 4 and $e^{-1200001}$ of the continuation's *Window* chapter. It is a bounded-aperture result.

This is an extension of that chapter. It retains its integer proof of 74,350 positive zero brackets, its two expressions for the form, the exact frequency averaging and the [Platt–Trudgian finite-height theorem](https://arxiv.org/abs/2004.09765). The new ingredients are a local Jensen estimate and interpolation by bounded analytic functions on the same disk. They allow the useful sample to be far from frequency zero without extending the zero computation.

For reproduction, first generate `Window_brackets.txt` in the continuation directory as in [Window §4](../study/continuation/Window.md). Run `python3 -B WeilWindow_checks.py ../study/continuation/Window_brackets.txt`. The program checks the file hash, all rational bracket estimates below and both shift caps. As in the original, the hash identifies the input. Its mathematical certification is the sign-change proof of *Window* §4.

## 1. Finding the center

Translate the support into $[-17/8,17/8]$, take unit norm, and write $F(z)=\int f(v)e^{izv}dv$. Thus $|F(z)|\le\sqrt{17/4}\,e^{17|\Im z|/8}$. In the notation of *Window* §§1–2, the positive prime shift satisfies
$$
 \|T\|_{[0,4.25]}\le9.18,\qquad \|T\|_{[0,4.35]}\le10.
$$
The script uses its 4,096-cell version of the same weighted row test. It takes all prime powers below 79, includes both candidate cells for each shift and ignores cells outside the support. With $Z=10^{12}$ and integer upper weights as there, iterate $v\gets\lfloor(10Zv+y(v))/(20Z)\rfloor$ simultaneously 40 times starting at $Z$. The final upper ratios, rounded up in units of $10^{-4}$, are 91709 and 96974. All logarithms are enclosed using the downward-rounded 40-term series for $2\operatorname{atanh}u$ after binary reduction, with $0\le u\le1/3$. In units of $10^{-30}$ the series tail is below one, the Horner accumulator is at most $9/4$, and each step adds at most 7 units of rounding and input error plus one ninth the preceding error. The allowance of $10^9$ units after binary reduction suffices. The two floor endpoints are explicitly checked.

The digamma lower bounds of *Window* §2 give $D(t)\ge-7$ everywhere and $D(t)>9.21$ for $|t|\ge63000$. If $W(f)<1/50$, there is a center
$$
 y\in[-63000,63000]\cup\{i/2,-i/2\},\qquad |F(y)|>10^{-4}.
$$
Indeed, otherwise the mass in the real interval is at most $126000\cdot10^{-8}/(2\pi)$ and the two poles cost at most $2\cdot10^{-8}$. The form is then at least $9.21-9.18-16.21\cdot126000\cdot10^{-8}/(2\pi)-2\cdot10^{-8}>1/50$.

## 2. Local Jensen mass and interpolation

Write $b_j$ for the signed right bracket numerators divided by 5, reflecting the positive brackets for negative signs. Their true real nodes $x_j$ have $|x_j-b_j|<1/5$ and mutual separations at least $1/5$. Let $c$ be the nearest multiple of 10 to $\Re y$. By reflection it suffices to do the counts for $c\ge0$. Use $R=7200$ for $|c|\le2000$ and $R=1000$ otherwise. Keep the nodes with $|b_j-c|\le199R/200-6$. They lie strictly inside the disk of radius $R$ centered at $y$, since $|x_j-y|<|b_j-c|+6$.

For $1\le i<200$ count the signed brackets with $|b_j-c|\le iR/200-6$, calling the count $N_i$. Then
$$
 \sum_j\log\frac R{|x_j-y|}
 \ge\sum_{i=1}^{199}N_i\log(1+1/i)
 \ge\sum_{i=1}^{199}N_i\frac{2}{2i+1}
 >\frac{17R}{4\pi}+30. \tag{1}
$$
The first inequality telescopes for each node. The last is checked by rounding the rational weights down in units of $10^{-10}$. The certified lower totals are 9815 and 1533, respectively. If the center is a node, no interpolation is needed.

For a node use the disk Blaschke factor $b_{x_j}(z)$ with zero $x_j$ and modulus one on the boundary. Put $B_j(z)=\prod_{k\ne j} b_{x_k}(z)$. For $d=|x_j-x_k|$, the modulus formula yields
$$
 |b_{x_k}(x_j)|^{-2}
 =1+\frac{(R^2-|x_j-y|^2)(R^2-|x_k-y|^2)}{R^2d^2}
 \le \left(\frac R d+\frac d{4R}\right)^2 .
$$
Here the mean of the two squared distances to $y$ is at least $d^2/4$, and we used the arithmetic–geometric mean inequality. The function $h(d)=\log(R/d+d/(4R))$ decreases to zero on $(0,2R]$.

Every length-100 interval contains at most $m=111$ of the kept nodes for $R=7200$, or $m=137$ for $R=1000$. Indeed the corresponding signed integer numerators range over a span of at most 502. The script checks the count starting at every possible least numerator in the relevant range. The number of other nodes within distance $r$ of any node is therefore at most $m(1+2r/100)$, and zero below $1/5$. Integration of the counting function against $-h'$ gives
$$
 \log |B_j(x_j)|^{-1}
 \le m h(1/5)+\frac{2m}{100}\int_0^{2R}h(r)dr
 =m h(1/5)+\frac{2m}{100}R(\pi-2)<19700. \tag{2}
$$
The integral follows by $r=2Rv$ and integrating $\log(1+v^2)-\log(2v)$ on $[0,1]$.

If every retained sample satisfies $|F(x_j)|\le e^{-20000}$, the analytic interpolant
$$
 P(z)=\sum_j F(x_j)\,B_j(z)/B_j(x_j)
$$
has modulus below $148700e^{-300}<10^{-6}$ throughout the disk by (2). Apply Jensen to $F-P$ centered at $y$. Its center value has modulus greater than $5\cdot10^{-5}$, and the circular mean of its log modulus is bounded above by
$$
 \log(\sqrt{17/4}\,e^{17/16}+1)+\frac{17R}{4\pi}.
$$
This contradicts (1). Boundary zeros can be handled by taking radii increasing to $R$. Hence some real zero sample has modulus greater than $e^{-20000}$.

## 3. Recovering the complete form

Use exactly the averaging functions of *Window* §5 with $a=1/20$, $m=10^7$, $Y=10^{12}$. The support length after convolution is now at most $4.35$. The central modulations retain more than half of the squared sample modulus, since the sample ordinate is at most 65000 and estimate (9) there is unchanged. All other terms through $3Y$ are nonnegative. For higher zeros the absolute error estimate (10) replaces $4e^{2+a}$ by $(17/4)e^{17/8+a}$, less than twice the old coefficient. The error is below $2e^{-10^8}$.

For the outer modulations the shift cost is at most 10 per unit squared mass. The integral with $D(t)-10$ is favorable for $|t|\ge10^{10}$, and the low part costs at most $17e^{-10^8}$ by the same averaging bound. The two pole terms cost at most $(17/2)e^{17/8}e^{-10^8}$. Thus when $W(f)<1/50$ the exact average gives
$$
 W(f)\ge\tfrac12e^{-40000}-100e^{-10^8}>e^{-40001}.
$$
The other case is immediate. The bounded-variation approximation and the exact matrix dictionary of *Window* §6 use only the fixed support length and the summable inverse-square zero mass. They apply unchanged on this enlarged interval, including the jumps of uncompressed trigonometric vectors. Restriction then gives the same positive lower bound on both strict slices at every cutoff.
