# A sharper count of missed moving-degree ties

**Theorem.** Under the leading quadruple and gap assumptions of [Quartic](Quartic.md), the number of missed exact negative ties at the literal cutoff $\lceil L^4\rceil$ among half-period indices $n\in[X,2X]$ is $O(X^{4/5})$. This sharpens the $O(X^{9/10})$ bound in [Skips](Skips.md). The only input here is its equation (3). In particular the proof below needs no equidistribution estimate.

Work on one index parity. With $\alpha>0$, $\beta,C,D$ fixed and $D\ne0$, put

$$
 P(y)=(\alpha y+\beta)^4+8C,\quad
 g(y)=4D(\alpha y+\beta)^{-3},\quad F(y)=P(y)+g(y).
$$

For each missed $n\in[X,2X]$ there is an integer $k_n$ with $|F(n)-k_n|\le A X^{-4}$ for some fixed $A$. We will bound all indices admitting such an integer. In particular $|F^{(5)}(y)|\asymp X^{-8}$ on this interval.

## 1. Integer interpolation

Split into blocks of length $H=X^{1/5}$, truncating the last block as needed. Blocks containing fewer than 20 indices in question cost $O(1+X/H)=O(X^{4/5})$. Call the other blocks dense.

Within each dense block the values $k_n$ lie on a single polynomial $Q$ of degree at most four. Indeed choose six indices and take the integer determinant with rows $(1,n,n^2,n^3,n^4,k_n)$. From its last column subtract the values of $P$ plus the degree four Taylor polynomial of $g$ at the block's left endpoint. The remaining entries are $O(X^{-4}+H^5X^{-8})=O(X^{-4})$. Every cofactor in that column is a Vandermonde determinant bounded by $H^{10}$, so the determinant is $O(X^{-2})$ and vanishes. Interpolating on any five nodes and adjoining the others one at a time proves the claim. In particular $Q$ has rational coefficients.

Here is the useful extra divisibility from 20 nodes. For $1\le j\le4$ let $J$ be a rational polynomial of degree at most $j$ taking integer values at those nodes. Its coefficient of $y^j$ has denominator at most $H^{e_j}$, where

$$
 e_j=\frac{190}{\sum_{i=0}^{19}\lfloor i/j\rfloor},\qquad
 (e_1,e_2,e_3,e_4)=(1,190/90,190/57,190/40).
$$

This is immediate for a zero coefficient. Otherwise form the integer matrix with columns given by the evaluations of

$$
 y^{i\bmod j}J(y)^{\lfloor i/j\rfloor},\qquad 0\le i<20 .
$$

These polynomials have successive degrees $i$, so the determinant is the Vandermonde determinant times the coefficient of $y^j$ in $J$ raised to $\sum_i\lfloor i/j\rfloor$. The corresponding power of its reduced denominator divides the nonzero Vandermonde determinant, whose modulus is at most $H^{190}$.

## 2. Making the coefficients common

We descend from degree $j=4$ to $0$, splitting into boundedly many intervals at each stage. The invariant on an interval is that the dense blocks still under consideration have a common polynomial part $R$ in degrees above $j$, with common denominator

$$
 B\le H^{\sum_{l>j}e_l}.
$$

Initially $R=0$, $B=1$. At $j\ge1$ apply §1 to $J=B(Q-R)$ on each block. Hence two distinct choices of the degree $j$ coefficient $Q_j$ differ by at least $1/(B H^{2e_j})$. For $j=0$ the lower bound is $1/B$ since $B(Q-R)$ is an integer constant. Set $e_0=0$. In every case

$$
 \sum_{l>j}e_l+2e_j<15 ,
$$

so the separation is larger than any fixed multiple of $X^{-3}$ eventually. Once $Q_j$ is common on a subinterval, multiplying $B$ by the denominator of $B Q_j$ gives the invariant for the next stage.

Put $U=F-R$. Each choice of $j+1$ indices of a dense block furnishes a point $\xi$ in their convex hull such that

$$
 |U^{(j)}(\xi)-j!\,Q_j|\le A_1 X^{-4}. \tag{1}
$$

Indeed $U-(Q-R)$ has values of modulus at most $A X^{-4}$ at those nodes. The explicit divided difference formula has denominators of modulus at least one by integer separation. By Rolle's theorem its value equals the order $j$ derivative at an intermediate point divided by $j!$. At $j=0$ simply use a node. Take $A_1$ uniform over these five orders.

Cut the interval at solutions of $U^{(j+1)}(y)=\pm(2A_1+1)X^{-4}$. There are boundedly many, since clearing the denominator $(\alpha y+\beta)^{4+j}$ gives polynomials of bounded degree with a nonvanishing term at $y=-\beta/\alpha$ from $g$. Blocks whose closures meet the cuts cost $O(H)$ in total, since there are only five stages and a bounded number of intervals throughout.

* Where the derivative magnitude exceeds this threshold, no whole dense block remains. In such a block use the first $j+1$ nodes and the last $j+1$ nodes in (1). The two resulting points are separated by at least one. Their derivative values differ by at most $2A_1 X^{-4}$, contradicting the mean value theorem.
* Where the derivative magnitude is at most the threshold, $U^{(j)}$ varies by $O(X^{-3})$ over the whole component. By (1) and the rational separation, all its remaining dense blocks have the same $Q_j$. This is precisely the required descent.

## 3. Final count

In each remaining component all five coefficients agree. If it contains $M\ge6$ indices still counted, take six in increasing order with ranks $1+\lfloor l(M-1)/5\rfloor$ for $0\le l\le5$. Their mutual spacings are $\gg M$. At these points $F-Q$ has modulus at most $AX^{-4}$, so its fifth divided difference is $O(X^{-4}M^{-5})$. Its modulus is also $\gg X^{-8}$ by the fifth derivative at an intermediate point, because $Q^{(5)}=0$ and $D\ne0$. Thus $M\ll X^{4/5}$.

There are boundedly many components. Including the discarded blocks gives $O(X/H+H+X^{4/5})=O(X^{4/5})$ per parity. Add the two parities and, if counting up to $X$, sum over dyadic ranges. This conditional estimate allows individual skipped ties and does not establish that the stipulated zero configuration occurs.
