# The precise cost of increasing the coefficient order

Use the notation and hypotheses of [the fixed-center test](Filter.md). Its finite proof controls the region $n/m\le M$. Passing to arbitrary coefficient orders at fixed filter degree is the obstacle. Here is a way to characterize the entire boundary between the two behaviors, including exact ties.

For fixed real $t\ge0$ use
$$
 n_m=\lfloor tm+\sqrt m\rfloor,\qquad
 P(t)=\lim_{m\to\infty}\frac1m\log|D(n_m,m)|.
$$
The limit exists, including at a change of dominant sites, and satisfies
$$
 \boxed{P(t)=\max_p\big(\log|Q(\lambda_p)|+t\log|\lambda_p|\big).}       \tag{1}
$$
In particular $P$ is convex, continuous and piecewise linear, with finitely many pieces on each bounded subinterval. This expresses a function computed from real Taylor coefficients as a maximum over the actual zero divisor. It does not presume that the divisor is known.

**Proof.** The intercepts tend to minus infinity with height by Filter (4). The slopes are uniformly bounded. This leaves only finitely many candidates on each compact interval. At any fixed $t$, choose the largest slope among the maximizers. Within each set of equal slopes the argument comparison from Filter §2 gives a unique best intercept among distinct sites. Thus a single site is selected, preserving its full multiplicity. Terms of lower slope tying at $t$ lose at least a factor $e^{-c\sqrt m}$ from the additional index shift. Terms strictly below the maximum lose at least $e^{-c'm+O(\sqrt m)}$. Uniform gaps in the latter estimate follow from the intercept bound. The sum of absolute weights is finite. The selected term therefore gives a relative error $o(1)$ and is nonzero for all sufficiently large $m$. This proves (1).

Let $p_1$ be the first positive line site identified in Filter §3, and $q=|Q(\lambda_{p_1})|$. A site with nonpositive real part cannot improve on its intercept or on its slope for $t\ge0$. Every right site has strictly smaller intercept by (4) and the finite-height theorem. With the convention $\min\emptyset=+\infty$, put
$$
 t_*=\min_{\Re p>0}
       \frac{\log(q/|Q(\lambda_p)|)}{\log|\lambda_p|}.
$$
If the set is nonempty the minimum is attained, since the ratios tend to infinity with height. Then
$$
 P(t)=\log q \ \ (0\le t\le t_*),\qquad P(t)>\log q \ \ (t>t_*).
$$
For $t_*=+\infty$ the second assertion is vacuous. The argument of Filter §4 gives $t_*>M$. In fact each right site at height $y=|\gamma|$ and displacement $d$ satisfies
$$
 \frac{\log(q/|Q(\lambda_p)|)}{\log|\lambda_p|}
 \ge\frac{y^2\log(qy)}{2d}.
$$
This follows by retaining $2d$ in the last estimate of Filter (4).

An independent proof that $P(t)\le0$ at arbitrarily large **fixed slopes** would suffice. If there is a right site, its individual affine function tends to positive infinity. Conversely, under RH $P$ is the constant $\log q$. One can equivalently prove $\liminf_{t\to\infty}P(t)/t\le0$, since the actual limit equals $\max_p\log|\lambda_p|$.

**Why finite propagation is delicate.** The exact scalar recurrence
$$
 4D(n,m+1)=D(n,m)+(i-1)D(n+1,m)-iD(n+2,m)
$$
contracts the sup norm on a full row by a factor at most $(2+\sqrt 2)/4$. To control one new position by this rule the old row must already extend two positions farther to the right. Iterating from an established band does not advance its right edge. Indeed the [planted example](Filter.md#5-a-control-with-tied-growing-sites) obeys this same recurrence and has positive limiting slope. Any induction pushing the right edge forward must use more than the displayed identity and its norm bound.
