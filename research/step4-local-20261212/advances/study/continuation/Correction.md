# The second correction at the literal moving cutoff

**Conditional theorem.** Under the single leading quadruple and positive gap hypothesis of [Quartic](Quartic.md), the set of late half-periods $I_n$ containing an exact shared negative ground at $K=\lceil L^4\rceil$ has density one. In fact for each fixed integer $M>0$, every sufficiently late block of $M$ consecutive half-periods contains at most eight possible misses. In the case where the nonconstant coefficients of the polynomial $x_n^4$ are all rational, every sufficiently late half-period contains a tie.

This last case requires a second correction. The first correction alone allows an integer transition to coincide with the predicted crossing to within $o(1)$ indefinitely. All constants here may depend on the hypothetical quadruple. The calculation does not assume any Diophantine property of its ordinate.

## 1. The endpoint and its derivative

Use Quartic §§2–6, with $K\asymp L^4$ and $q=L/K$. Put $g=u+iw=H_p-H/(p+1/2)$ and
$$
 P=g(0)=\frac{p-1/2}{p+1/2},\qquad
 Q=-g'(0)=p-\frac{1}{2(p+1/2)}=(p+1)P .
$$
Let $A_\sigma$ be the integral of the square of the complex function $\Pi g$, and $B_\sigma$ the integral of its squared modulus. The unprojected values are $A=a_p$, $B=B_p$. We claim
$$
 \begin{aligned}
 A_\sigma&=A-c_\sigma qP^2+
 q^2(d_\sigma P Q-c_\sigma^2P^2)+o(q^2),\\
 B_\sigma&=B-c_\sigma q|P|^2+
 q^2(d_\sigma\Re(\bar P Q)-c_\sigma^2|P|^2)+o(q^2),\\
 (c_+,d_+)&=(9/16,3/\pi^2),\qquad
 (c_-,d_-)=(4/\pi^2,3/(2\pi^2)).
 \end{aligned} \tag{1}
$$
The second formula is the real bilinear version of the first, paired with the conjugate. All tail and jet computations below hold for any fixed linear combination of the decaying exponentials at $p,\bar p,1/2$, using its own value and negative derivative at zero.

**Even projection before removing the pole.** At positive frequency $\omega_j=2\pi j/L$ the cosine coefficient of $H_z$ on the half interval is
$$
 \frac{2}{\sqrt L}\frac{z(1-(-1)^j e^{-zL/2})}{z^2+\omega_j^2}.
$$
For each of our fixed $z$ the endpoint exponential is negligible to every order here. The omitted squared norm is $O(q^3)$. For the jet of order zero use the complete cosine series at zero and subtract the tail, using $\sum_{j>K}j^{-2}=K^{-1}+O(K^{-2})$. For order two use $\omega_j^2/(z^2+\omega_j^2)=1-z^2/(z^2+\omega_j^2)$ and the bound $\sum_{j\ge1}|z^2/(z^2+\omega_j^2)|=O_z(L)$. The jet vector of the truncation is
$$
 \sqrt q\left[
 \binom{P/2}{0}+\frac{qQ}{2\pi^2}\binom{-1}{1}+o(q)\right].
$$
The jet Gram inverse equals
$\left(\begin{smallmatrix}9/4&-15/4\\-15/4&45/4\end{smallmatrix}\right)+O(K^{-1})$ by the power sums. Since $K^{-1}=o(q)$, the loss from the jets and tail together in the bilinear square is $(9/16)qP^2-(3/\pi^2)q^2PQ+o(q^2)$.

**Odd projection before removing the pole.** The corresponding sine coefficient of $H_z$ is the same expression with $z$ in the numerator replaced by $\omega_j$. The omitted pairing is $qP^2/\pi^2+O(q/K+q^3)$ using the next term of the expansion at $j>K$. For the first jet use
$$
 \frac1L\sum_{j=1}^K\frac{z^2}{z^2+(2\pi j/L)^2}
 \longrightarrow \frac1{2\pi}\int_0^\infty\frac{z^2}{z^2+t^2}\,dt
 =\frac z4.
$$
This is a Riemann sum with integrable quadratic decay. The last identity follows for real $z>0$ and then by analyticity on $\Re z>0$. Thus the jet is $\sqrt q(P-qQ/4+o(q))/\pi$. Its Gram inverse is $3+O(K^{-1})$. Adding the omitted pairing gives $(4/\pi^2)qP^2-(3/(2\pi^2))q^2PQ+o(q^2)$.

**Removing the pole.** Orthogonally project away the remaining pole row inside the jet kernel. The reflected pole differs from $H$ by an exponentially small amount in norm. Before the tail and jet corrections $g$ pairs to zero with $H$. After them it pairs to $-c_\sigma qP+o(q)$ by polarization of the leading loss and $H(0)=1$. The pole's remaining squared norm tends to one. Hence this final projection costs $c_\sigma^2 q^2P^2+o(q^2)$ in the bilinear square, proving (1).

## 2. Solving for a crossing to second order

Set $h=h_p$, $x=x_n$, $t=L-x$, and $s=\mathrm{sign}\,T'(x)$. Thus $T'(x)=s\delta h$, $T(x)=0$. We work at $t=O(q)$. For a given parity write $C=c_\sigma$, $d=d_\sigma$, $R=C^2-(2\delta+1)d$. By $P^2=2pA$, $|P|^2=2\delta B$ and $\gamma^2|A|^2=\delta^2 h^2$, (1) gives
$$
 \begin{aligned}
 \Re(e^{i\gamma L} A_\sigma)&=s\delta h
 \left(t-2Cq-2\delta Cqt-2Rq^2\right)+o(q^2),\\
 (B_\sigma^2-|A_\sigma|^2)/h^2&=1-4\delta Cq-4\delta Rq^2+o(q^2).
 \end{aligned} \tag{2}
$$
For example $\Re(e^{i\gamma x}P Q)=2(2\delta+1)T'(x)$ and the squares of the first-order losses cancel in the second line. Expanding the actual lower eigenvalue of Quartic §4 and absorbing its exponentially small operator error yields
$$
 \frac{e^{-\delta L}E_\sigma}{mh}
 =-1+\sigma s\delta t-\frac{\delta^2t^2}{2}
  +2\delta(1-\sigma s)\big(Cq+\delta Cqt+Rq^2\big)+o(q^2). \tag{3}
$$
Only parity $-s$ has a correction at these orders. For the rest of the calculation put $C=c_{-s}$ and $d=d_{-s}$. If the scaled difference is $o(q^2)$, first substitute $t=2Cq+O(q^2)$ from (3) and then
$$
 t=2Cq+Dq^2+o(q^2),\qquad
 D=2(2\delta+1)(C^2-d)>0. \tag{4}
$$
Both strict signs follow directly from the constants in (1), using $3.14<\pi<22/7$.

## 3. The integer constraint

If a literal moving tie is missed in $I_n$, Quartic §5 gives a transition $K=L^4$ at which $t=O(q)$ and the scaled difference is $O(L^{-7})=o(q^2)$. At this transition $q=L^{-3}$, so (4) and $x=L-t$ give
$$
 K=x_n^4+8C+4D L^{-3}+o(L^{-3}). \tag{5}
$$
Indeed $L^4-x^4=4L^3 t+O(L^2t^2)$ and the quadratic remainder is $O(L^{-4})$. Thus the correction in (5) is strictly positive in both parities.

If every nonconstant coefficient of $x_n^4=(\alpha n+\beta)^4$ is rational, then $\beta/\alpha$ is rational, so the constant term is rational too. The fractional parts of $x_n^4+8C$ belong to a finite set even allowing the two alternating constants. They must be zero for any sufficiently late missed crossing by (5). But then (5) places the integer $K$ strictly between consecutive integers. This proves eventual existence in that case.

Otherwise let $r\in\{1,2,3,4\}$ be the highest degree with an irrational coefficient. Fix $M$. If more than $2r$ intervals were missed in infinitely many length-$M$ blocks, select $r+1$ offsets $j_0,\dots,j_r$ of the same parity recurring for an unbounded sequence of block starts $n$. Pass to one parity of $n$ so $C$ is fixed. Choose integers $b_i$ by clearing denominators in the divided difference,
$$
 \sum_i b_i j_i^v=0\quad(0\le v<r),\qquad
 \sum_i b_i j_i^r\ne0.
$$
Applying this linear combination to the $r+1$ integer relations (5) cancels the constant correction. Higher-degree terms have rational coefficients and contribute a rational number of bounded denominator as $n$ varies. The degree-$r$ term contributes one fixed irrational number and the remaining terms vanish or tend to zero. This stays a positive distance from the integers, a contradiction. Hence at most $2r\le8$ misses occur in any such sufficiently late block. As $M$ is arbitrary this proves the density assertion uniformly over late blocks. No passage from a small unscaled difference to equality has been used.
