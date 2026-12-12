# A uniform power bound on missed ties at the moving cutoff

## Result

Assume the single distinguished zero quadruple and the strict gap in [Quartic](Quartic.md). Set $N(L)=\lceil L^4\rceil$. Use the intervals $I_n$ centered at the positive phase zeros $x_n=\alpha n+\beta$ in Quartic §5, with $\alpha=\pi/\gamma>0$. A **miss** is an index $n$ such that there is no real $L\in I_n$ with an exact common negative bottom in the two pole-neutral spaces at the same degree $N(L)$.

For all sufficiently large $X$,

$$
 \boxed{\#\{n\in[X,2X]\cap\mathbb Z:n\text{ is a miss}\}
          \ll X^{9/10}.} \tag{1}
$$

The implied constant and starting point may depend on the zero configuration. The same bound up to $X$ follows by summing geometrically. The result requires no lower bound for rational approximations to $\gamma$, to a phase or to any polynomial coefficient. The argument refines [Correction](Correction.md) by retaining the error size at an integer transition and using integer interpolation.

## 1. Quantitative error at the transition

Work with $K\asymp L^4$ and $q=L/K$. In Correction (1), the remainders in both projected Gram entries are

$$
 O(q/K+q^3+q^2/L)=O(L^{-7}). \tag{2}
$$

Here is the error bookkeeping. Use the same fixed exponentials $H_z(t)=e^{-zt}$, $z\in\{p,\bar p,1/2\}$, and the same real Fourier basis on the half interval. All exponential endpoint errors are smaller than any inverse power, including after polynomial factors. All jet Gram inverses differ from their limits by $O(1/K)$ by the fixed power sums and invertibility of the limiting matrices.

* For even parity, the tail pairing is $O(q^3)$. In the order zero jet, after the factor $\sqrt q$ is removed, replacing the tail denominator by $\omega_j^2$ contributes $O(q^3)$ since the next summand is $O_z(\omega_j^{-4})$, $\omega_j=2\pi j/L$. Replacing $\sum_{j>K}j^{-2}$ by $1/K$ contributes $O(q/K)$. In the order two jet, after the same factor is removed, replacing $\omega_j^2/(z^2+\omega_j^2)$ by one costs $O(q^2)$ since $\sum_{j\le K}|z^2/(z^2+\omega_j^2)|=O_z(L)$. Multiplying out the quadratic jet loss leaves error $O(q^3+q/K)$.
* For odd parity, the tail pairing has error $O(q/K+q^3)$ after its first term. In the first jet, use $f_z(t)=z^2/(z^2+(2\pi t)^2)$. The function and its derivative are integrable on the positive half-line, since $\Re z>0$. On each interval of length $1/L$ integrate the difference from the value at its right endpoint. Summing these errors costs at most $\|f'_z\|_1/L$. The integral beyond $K/L$ costs $O_z(q)$. Thus $L^{-1}\sum_{j=1}^K f_z(j/L)=z/4+O_z(L^{-1}+q)$, using the integral in Correction §1. The error in the jet after removing its $\sqrt q$ factor is $O(q/L+q^2)$. Squaring and using the Gram inverse gives (2).
* Before the last pole projection, the pairing with its remaining normal is $-c_\sigma qP+O(q^2)$ by polarization of the jet and tail calculation, since the original pairing with $H_{1/2}$ is zero. Its squared norm is $1+O(q)$. Division therefore adds error $O(q^3)$ beyond the displayed second-order pole loss.

The two-dimensional eigenvalue formula is smooth on the compact range in use since $h_p>0$. Consequently the Taylor expansions in Correction (2)–(3) have error $O(L^{-7})$ when $t=L-x_n=O(q)$. Their additional Taylor remainders are $O(q^3)$, and the nonleading zeros contribute an exponentially small error by Quartic (2).

If $n$ is a miss, the two opposite endpoint signs and piecewise continuity give a transition $K=L^4$ with scaled difference $O(L^{-7})$ by Quartic (6). In particular $t=O(q)$ there. Let $s=\operatorname{sign} T'(x_n)$ and $C=c_{-s}$, $d=d_{-s}$ as in Correction. The scaled difference divided by the nonzero factor $2s\delta m h_p$ gives

$$
 t-2Cq-2\delta Cqt-2(C^2-(2\delta+1)d)q^2=O(L^{-7}).
$$

Substitution of $t=2Cq+O(q^2)$ into the mixed term gives

$$
 t=2C L^{-3}+D L^{-6}+O(L^{-7}),
 \qquad D=2(2\delta+1)(C^2-d)>0 .
$$

Since $L^4-(L-t)^4=4L^3 t-6L^2t^2+4Lt^3-t^4$ and $L^2t^2=O(L^{-4})$, we have

$$
 K=x_n^4+8C+4D x_n^{-3}+O(x_n^{-4}). \tag{3}
$$

Here $L^{-3}-x_n^{-3}=O(x_n^{-7})$. Both signs of $s$ give a nonzero coefficient of $x_n^{-3}$. Its presence drives the counting argument.

## 2. Interpolation gives common nonconstant coefficients

Work on one index parity, so $C,D$ are fixed. Set

$$
 P(y)=(\alpha y+\beta)^4+8C,\quad
 g(y)=4D(\alpha y+\beta)^{-3},\quad
 \mathcal I=[X,2X].
$$

For each missed $n\in\mathcal I$ fix one integer $k_n$ furnished by (3). Thus $|k_n-P(n)-g(n)|\le C_0X^{-4}$ with $C_0$ independent of $X,n$. On $\mathcal I$ we have $|g^{(j)}|\ll X^{-3-j}$ for $0\le j\le5$ and $|g^{(5)}|\gg X^{-8}$.

Partition into blocks of length $H=\lambda X^{1/10}$, truncating the last block as needed, where $0<\lambda\le1$ will be fixed small. Blocks with at most four misses contribute $O(1+X/H)$. For any five distinct missed indices of the chosen parity within another block interpolate a polynomial $Q$ of degree at most four taking the five integer values $k_n$. Its coefficients are rational with a common denominator at most $H^{10}$, since the absolute Vandermonde determinant is the product of the ten positive integer differences.

For every such choice, writing $Q_j,P_j$ for power coefficients,

$$
 |Q_j-P_j|\le C_1 X^{-j}\qquad(0\le j\le4), \tag{4}
$$

with $C_1$ independent of $\lambda\le1$. Indeed the degree four Taylor polynomial of $g$ at the block's left endpoint has power coefficients $O(X^{-3-j})$ in the unshifted variable. Its remainder on the block is $O(H^5X^{-8})=O(X^{-4})$. Subtract that polynomial and $P$ from $Q$. The five residual values are $O(X^{-4})$, and each Lagrange basis polynomial has coefficient of degree $j$ bounded by $O(X^{4-j})$ since its numerator has four linear factors with roots in $\mathcal I$ and its denominator is a nonzero integer. This proves (4).

Fix $\lambda$ small enough that $\lambda^{-10}>2C_1$. For $j=2,3,4$ all the $Q_j$ coincide across every block and every choice. Distinct possibilities would differ by at least $H^{-20}=\lambda^{-20}X^{-2}$, contradicting (4). If there is no block with five misses we are done.

For each choice let $d_0$ be the greatest common divisor of all node differences. Take a choice maximizing $d_0$ and denote this maximum by $d_*$. With $n_0$ its first node, interpolate in the integer variable $(n-n_0)/d_*$ instead. The Vandermonde denominator is at most $(H/d_*)^{10}$. Converting back to powers of $n$ multiplies the denominator by at most $d_*^4$. Thus the three shared coefficients have a common denominator $B\le H^{10}/d_*^6$.

For any choice, subtracting its two integer values at nodes $n,n'$ shows that $B(n-n')Q_1$ is an integer. Bézout's identity implies $B d_0 Q_1$ is an integer. Two distinct slopes would therefore differ by at least

$$
 \frac1{B d_0 d'_0}\ge\frac{d_*^4}{H^{10}}\ge\lambda^{-10}X^{-1},
$$

contradicting (4) for $j=1$. Thus the slope also is common.

Call the common nonconstant part $R(y)=\sum_{j=1}^4Q_jy^j$. Select a common denominator $B_*\le H^{10}$ for **all four** coefficients from one interpolant. Every miss in a block with five or more misses participates in some interpolation. Hence every such index satisfies

$$
 \operatorname{dist}\big(F(n),B_*^{-1}\mathbb Z\big)\le C_0X^{-4},
 \qquad F(y)=P(y)-R(y)+g(y). \tag{5}
$$

Crucially, within any block with at least five misses, all its missed indices use the **same grid value** $k_n-R(n)$. Any two of the indices occur in a common five-point choice. Their interpolant has nonconstant part $R$, so both use its constant coefficient. By (4), $F$ is bounded independently of $X$ on $\mathcal I$ and $|F^{(5)}|\gg X^{-8}$.

## 3. Counting near the grid

Cut $\mathcal I$ at solutions of $F'(y)=\pm(2B_* X)^{-1}$. There are boundedly many since multiplying by $(\alpha y+\beta)^4$ gives a polynomial of degree at most seven for each equation. Neither polynomial vanishes identically since $F^{(5)}$ is nonzero. Discard the blocks whose closures meet these cut points. There are $O(1)$ such blocks, for a total cost of $O(1+H)$ indices.

Where $|F'|>(2B_*X)^{-1}$ the function is monotone. The preimage of a $C_0X^{-4}$ neighborhood of any one grid value on such a component has length at most $4C_0 B_*X^{-3}<1$ eventually since $B_*\le H^{10}\le X$. Hence it contains at most one integer. A block with at least five misses cannot be contained in this component because all of its misses must use the same grid value.

Where $|F'|\le(2B_*X)^{-1}$, the image of a component has diameter at most $1/(2B_*)$. Even after thickening by $C_0 X^{-4}$ on both sides, it meets at most one grid value $v$. Suppose $M\ge6$ indices meet (5) there. Choose six of them with ordered ranks $1+\lfloor j(M-1)/5\rfloor$ for $0\le j\le5$. Their mutual spacings are at least a constant times $M$ by integer separation. The fifth divided difference of $F-v$ at these nodes has modulus $O(X^{-4}M^{-5})$ by its explicit interpolation formula. On the other hand it equals $F^{(5)}(\xi)/5!$ at an intermediate point by applying Rolle's theorem five times after subtracting the degree five interpolant. Thus $X^{-8}\ll X^{-4}M^{-5}$ and $M\ll X^{4/5}$.

The total per parity is

$$
 O\big(1+X/H+H+X^{4/5}\big)=O(X^{9/10}).
$$

Adding the two parities proves (1). This is a paper estimate for the specified moving degree under the quadruple and gap hypothesis. It gives no unconditional zero exclusion and allows isolated misses.
