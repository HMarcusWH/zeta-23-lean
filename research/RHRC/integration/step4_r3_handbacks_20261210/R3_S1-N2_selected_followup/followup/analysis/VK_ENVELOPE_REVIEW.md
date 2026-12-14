# Independent review of the quantitative VK-envelope obstruction

**Conclusion:** all constants and inequalities in the proposed calculation are valid. The lower bound concerns the integral of the available envelope, not the actual weighted energy.

Let

\[
F(x)=\frac{\exp(- (\log x)^{11/20})}{\log x},\quad
Z=Y^{3/2},\quad L=\log Y,\quad Y\ge4.
\]

For x>1, F is positive and strictly decreasing, since

\[
F'(x)=-\frac{e^{-(\log x)^{11/20}}}{x(\log x)^2}
\left(1+\frac{11}{20}(\log x)^{11/20}\right)<0.
\]

Also Z≥2Y. Hence `[Z/2,Z]⊆[Y,Z]` and

\[
I(Y):=\int_Y^Z F(x)^2\,dx
\ge\frac Z2F(Z)^2
=\frac29\,
\frac{Y^{3/2}\exp\!\left(-2(\tfrac32L)^{11/20}\right)}{L^2}.
\tag{1}
\]

The coefficient 2/9 is exactly `(1/2)/(3/2)²`.

For L≥1024, both of the claimed loss bounds hold:

\[
2(\tfrac32L)^{11/20}\le\frac L8,
\qquad
2\log L\le\frac L8.
\tag{2}
\]

For the first inequality, the ratio of its left side to L/8 is `16(3/2)^(11/20)L^(−9/20)`, which decreases with L. At L=1024=2^10, raising the positive quantities to the twentieth power reduces the inequality precisely to

\[
3^{11}=177147\le2097152=2^{21}.
\]

For the second, `g(L)=L/8−2 log L` has derivative `1/8−2/L>0` on `[1024,∞)`, while `g(1024)=128−20 log 2>0` (already `log 2≤1` suffices).

Combining (1)–(2), for every 0<κ≤1 and L≥1024,

\[
\begin{aligned}
\frac{I(Y)}{Y^\kappa}
&\ge\frac29\exp\!\left[
(\tfrac32-\kappa)L
-2(\tfrac32L)^{11/20}-2\log L\right]\\
&\ge\frac29\exp\!\left[(\tfrac32-\kappa-\tfrac14)L\right]
\ge\boxed{\frac29Y^{1/4}}.
\end{aligned}
\tag{3}
\]

This covers every `κ_i=1/(i+1)`. It gives a quantitative failure of the proposed envelope comparison: for a fixed positive prefactor D² and any fixed target amplitude A>0,

\[
D^2I(Y)>AY^\kappa
\]

whenever

\[
Y>\max\!\left(e^{1024},\left(\frac{9A}{2D^2}\right)^4\right).
\]

Thus a route that first bounds actual energy by `D² I(Y)` cannot complete its next step by showing this particular upper envelope is at most `A Y^κ` on arbitrarily late windows. The envelope itself is too large for every fixed amplitude at these κ.

**Scope:** from `actual energy ≤ D² I(Y)` and (3), no lower bound on actual energy follows. The actual field may be much smaller than its envelope, and (3) does not contradict a Good condition, prove a bad horizon for the actual primeError, or rule out an independent arithmetic cancellation estimate. This is a paper calculation, with no new Lean predicate, theorem, or supplier claim.
