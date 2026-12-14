# One arithmetic comparison on a prescribed interval of jets

**S34+.S, S1 and S2 · independent reduction and a sharp exponent**

For an allowed **fixed** prime $d$, one finite prime calculation chooses a short interval. On it, all geometric weights, the field, the ranks and the level prime can stay fixed. For the selected-prime objective it suffices to obtain **one** favorable comparison there, at a jet index of one's choice. Equivalently a signed mean comparison suffices. The construction permits congruence restrictions on that choice. The mean is over genuinely different jet degrees, so one must still justify any determinant estimate used to bound it.

## 1. Choosing the interval without a zero or a centering constant

Take $Y=2^{2j}$ with $j$ an integer tending to infinity. Put $a_0=\log Y$, $a_1=(3/2)\log Y$, $M=18480$, $A=1/3840$, $\lambda(n)=\mathbf1_{n\equiv1\bmod M}\Lambda(n)(1-(n/d))$. Use the centered $R_d$ of [Prime](Prime.md). Write $t=\log x$ and set
$$
 p(t)=[1-(t-a_0)]_+^2+[1-(a_1-t)]_+^2,\qquad
 F(t)=R_d(e^t)-p(t)\quad(a_0\le t\le a_1).
$$
Compute
$$
 B(x)=\sum_{n\le x}\lambda(n)(1/n-1/x)-A\log x-p(\log x)
$$
at integers in $[Y,Y^{3/2}]$ to absolute error $\le Y^{-2}$. These are finite calculations using, for instance, rational enclosures for logarithms. Use the first largest approximate value with a fixed rule for enclosures. Let $z$ be its integer argument. One can use running sums of $\lambda$ and $\lambda(n)/n$. The quantity $B(e^t)-F(t)$ is constant. The algorithm asks for no value of that constant.

**Claim.** Every $x$ with $|x-z|\le z^{3/4}$ satisfies
$$
 R_d(x)\ge \max_{eY\le v\le Y^{3/2}/e}R_d(v)-O(z^{-1/2}). \tag{1}
$$
In particular all such points lie inside the large search interval eventually.

**Proof.** Each term $\lambda(n)(1/n-e^{-t})_+$ has an upward derivative jump at $\log n$. Between jumps the negative part of the second derivative of the sum is at most $2e^{-t}\sum_{n\le e^t}\Lambda(n)=O(1)$ by Chebyshev's bound. The two penalty pieces have Lipschitz first derivative. Thus $F(t)+Kt^2/2$ is convex for an absolute $K$ on the whole interval. Also $R_d(x)\to0$ for fixed $d$ by [GWIN](../study/continuation/GWIN.md). A global maximum $t_*$ and the selected $\log z$ therefore both lie at least $1/2$ from the endpoints eventually, by comparison with an integer in the zero-penalty portion.

At an interior maximum the one-sided derivatives must both be zero, since the jumps are upward. The supporting line of the convex function gives $F(t)\ge F(t_*)-K(t-t_*)^2/2$. Rounding $e^{t_*}$ to an integer and using the evaluation tolerance shows $F(\log z)\ge F(t_*)-C Y^{-2}$. At $t_0=\log z$ use any supporting slope $v$ after subtracting $Kt_0$ from the convex slope. At $t_0\pm1/Y$ the inequality
$$
 F(t_0+h)\ge F(t_0)+vh-Kh^2/2
$$
implies $|v|\le (C+K/2)/Y$. For $|x-z|\le z^{3/4}$ take $|h|\le2z^{-1/4}$. The error $O(Y^{-2}+z^{-1/4}/Y+z^{-1/2})$ is $O(z^{-1/2})$. Dropping the nonnegative penalty proves (1).

This argument is one-sided. The lower curvature bound follows from the actual sign of the von Mangoldt coefficients. An arbitrary signed sum need not admit the same selection.

## 2. A whole family with constant weights

Choose a closed interval $I$ in $[z-z^{3/4},z+z^{3/4}]$ of length at least $z^{3/4}/5$ that lies in a single dyadic block $[V,2V]$ and a single cell where $r=3^l\in[x^5,3x^5]$. For example take a longest piece after splitting at the powers of two and the fifth roots of powers of three, with the leftmost tie. For large $z$ there is at most one break of each type, since successive ratios are bounded away from 1. Endpoints shared by cells are permitted. All these comparisons are algebraic. Take the least power of two $m\ge\sqrt{2V}$. As $V$ is dyadic, $m\le2\sqrt V$. Set $s=22\log_2m$. Use the field conductor $N_1$, auxiliary primes, norm and sphere of [Rebase §§2–3](../study/continuation/Rebase.md) with this $s$. In particular $s\log2=11\log x+O(1)$ uniformly, so the construction and estimates there still apply.

Here are precise integral scales. Set $T_V=10^6\log V$, $L=(10^6\log(2V))^{12}$. Choose any integer $J\ge1$ with $J\le e^{L/2}$ and put $Q=N_1J$. For example, $J=\lfloor\sqrt L\rfloor!$ works eventually. Choose
$$
 b=Q\lceil e^L/Q\rceil,\quad \ell=\log b,\qquad
 b'=N_1\left\lceil 2V b\,e^{-T_V^2}/N_1\right\rceil .
$$
For each multiple $a$ of $N_1$ with $a/b\in I$, take
$$
 x=a/b,\qquad x_1=a/b',\qquad u=\log x_1 .
$$
There are $\gg b z^{3/4}/Q$ choices even in **any one** specified residue class modulo $Q$ divisible by $N_1$. With $T_x=10^6\log x$ we have
$$
 T_x^{12}\le\ell=L+o(1)\le x^{1/100},\qquad
 T_V^2-\log 2-o(1)\le u\le T_V^2\le T_x^2 .
$$
Indeed $N_1=V^{11+o(1)}$, so each relative rounding error tends to zero exponentially in $L$. In particular $u\ge T_x$ and $u/T_x^2\to1$ uniformly. These bounds check the five scale conditions for fixed parameters. The auxiliary primes and sphere can be fixed once, since their tests involve only the chosen scales, $s$ and the parameters. With $A_I=\#\mathrm{tops}/\#\mathrm{thick}$ this gives
$$
 1\le A_I\le \exp\big((2\sqrt{22}+o(1))\sqrt{\log z\log\log z}\big).
$$
The lower inequality follows from the prescribed reduction $-1\bmod M$ and the equal sizes of fibers over $1$ and $-1$.

All three applications of roundUp in [AdmissibleData](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/AdmissibleData.lean#L108-L162) are exact. They give $a,b,b'$ respectively. In particular at the two kinds of places the respective nominal weights are $b,b'$, and at index $j$ the additional weight is $(2j+1)r^8$. Thus the entire row parameter and the [log level target](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/IndexTypes.lean#L141-L158) are common. The predicate defining the chosen prime is the same, so the same prime serves every member. In the direction cost every nominal argument is at most $b$ and every nominal weight is at least $b'$ eventually. No summand with $\nu>b/b'$ contributes, and $a>b/b'$. Hence that cost, including its factorial term, is common as well.

The jet degree $a$ still varies. The columns, distinguished maps, their integral representatives and their costs may depend on it. The statement about the fixed row parameters does not identify those columns across different $a$.

## 3. The price and its exponent

Set $f=3840\,\#\mathrm{tops}$ and let
$$
 P_a=\frac{m\cdot\mathrm{remainder}}{fa}
$$
be the **actual signed scalar** of [Synthesis §3](../study/continuation/Synthesis.md). Use any probability weights on the finite nonempty admissible list, possibly concentrated on a single element, and write $\bar P=\sum_a\omega_a P_a$. From the [exact remainder identity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean#L72-L98),
$$
 R_d(a/b)=\frac{3840 A_I}{m} P_a+
 R_d(e^u)-A_I R_{d,1}(e^u).
$$
By GWIN (7) the last two terms combined have absolute value at most $e^{-T_x}$ since $A_I\le e^{T_x}$ and $u/T_x^2\to1$. Averaging (1) now gives
$$
 \max_{eY\le v\le Y^{3/2}/e} R_d(v)
 \le \frac{3840 A_I}{m}\bar P+O(z^{-1/2}). \tag{2}
$$

Write $\Theta_d$ for the supremum of the real parts of the **surviving signed sites** in [S12 §1](../study/continuation/S12.md). Fix $1/2\le b_0<1$ and suppose every surviving real site strictly right of $b_0$ has positive residue in the transform of $e^t R_d(e^t)$. Avoidance of twisted real zeros there is sufficient. Define
$$
 \tau_Y=\frac{\log(1+[\bar P]_+)}{\log z}.
$$
Then, uniformly over all the choices of weights and admissible congruence restrictions just described,
$$
 \boxed{\quad \lim_{Y\to\infty}\max(b_0-1/2,\tau_Y)
       =\max(b_0,\Theta_d)-1/2 .\quad} \tag{3}
$$
Limits in this chapter are along the search sequence $Y=2^{2j}$. In particular, if $\Theta_d>b_0$, **all** these prices have the same strict positive exponent on every sufficiently late search interval.

**Upper bound.** The absolutely convergent zero expansion [S12 (3)](../study/continuation/S12.md) gives $|R_d(x)|\ll_d x^{\Theta_d-1}$, since $\Theta_d\ge1/2$ and the term $(1+\log x)/x$ is smaller. Therefore $|P_a|\ll_d z^{\Theta_d-1/2}$ by the exact identity, $A_I\ge1$ and $m\asymp\sqrt z$. The bound survives arbitrary probability averages.

**Lower bound by two averaging measures.** Here is a direct proof that also gives a measure estimate. It uses neither a rightmost zero nor a localized Landau theorem. Put $X=\log Y$. Suppose $\Theta_d>b_0$. Fix any $b_0<\theta<\Theta_d$. For any fixed $1<c<c'<3/2$ with $c'(1-\theta_1)<1-\theta$ for some $\theta<\theta_1<\Theta_d$, we will prove
$$
 \int_{cX}^{c'X}[R_d(e^t)]_+\,dt>Y^{\theta-1} \qquad(Y\text{ sufficiently large}). \tag{4}
$$
Such $c,c'$ can be chosen arbitrarily close to 1. More generally, on **any** window $[cX,c'X]$, $0<c<c'$, for each surviving site $\rho$ of real part $\sigma>b_0$ the integral is $\gg_{\rho,c,c',d}e^{-(1-\sigma)c'X}$. This latter assertion immediately gives (4) by choosing $\sigma>\theta_1$.

Write $G(t)=e^{(1-\sigma)t}R_d(e^t)$. By S12 (3),
$$
 G(t)=O_d((1+t)e^{-\sigma t})+\sum_\lambda r_\lambda e^{(\lambda-\sigma)t},
 \qquad \sum_\lambda |r_\lambda|<\infty .
$$
Here sites $\lambda$ are distinct, with signed multiplicities included in the nonzero $r_\lambda$. The error is a real function. Put $\delta=(c'-c)/2$, $n=\lfloor\delta X\rfloor$. Let $\omega$ be the law of $cX$ plus the sum of $n$ independent uniform variables on $[0,1]$. It has density bounded by one for $n\ge1$. Choose a fixed $B>2|\Im\rho|+2$ so large that
$$
 e^{c'X}(2(e+1)/B)^n=o(1).
$$
For each of the finitely many sites $\lambda\ne\rho$ with $|\Im\lambda|\le B$, use a complex measure
$$
 \frac{\delta_h-e^{(\lambda-\rho)h}\delta_0}{1-e^{(\lambda-\rho)h}}
$$
where $0<h\le1$ avoids a zero denominator. Write $\mu$ for their convolution, or unit mass at zero for an empty list. Its total mass is 1 and its total variation is finite independently of $X$. Since the exponential integral of this factor at $\lambda-\rho$ vanishes,
$$
 \int e^{-i(\Im\rho)t}G(t)\,d(\omega*\mu)(t)=r_\rho+o(1).
$$
Indeed, for $|\Im\lambda|>B$ the single uniform multiplier at $\lambda-\rho$ has modulus at most $2(e+1)/B$, by integrating the exponential. The initial shift costs at most $e^{c'X}$, and the factors in $\mu$ have bounded contribution by compact support. Absolute summability controls the full tail. All measures used here have support inside the window eventually because their extra fixed shifts occupy $O(1)$ length. In particular
$$
 \int |G|\,d(\omega*|\mu|)\ \ge\ |r_\rho|/2 .
$$
This part requires **no sign hypothesis**.

To pass to the positive part, for every nonreal site $\lambda$ with $|\Im\lambda|\le B$ convolve one further positive measure
$$
 \delta_0+e^{-(\Re\lambda-\sigma)h_\lambda}\delta_{h_\lambda},
 \qquad h_\lambda=\pi/|\Im\lambda|.
$$
Apply these factors to $\omega*|\mu|$ and call the result $\nu$. The measure dominates $\omega*|\mu|$ because every new factor contains $\delta_0$. Its density is bounded by a fixed constant and its support is still inside the window eventually. Its integral against $G$ is at least $-o(1)$. Indeed each low nonreal exponential vanishes, the high ones are negligible by the same uniform multiplier bound now at $\lambda-\sigma$, and at every low real site the coefficient is positive or the exponential decays since $\sigma>b_0$. Consequently
$$
 2\int [G]_+\,d\nu=\int |G|\,d\nu+\int G\,d\nu\ge |r_\rho|/2-o(1).
$$
The density bound and $e^{(1-\sigma)t}\le e^{(1-\sigma)c'X}$ prove the asserted lower estimate. Dividing by the window length and using the strict margin in (4) gives $\max R_d(v)>Y^{\theta-1}$ on the inner interval. More explicitly use (4) at any slightly larger $\theta<\Theta_d$ and absorb the length factor.


Because $z\ge Y$ and $\theta>1/2$, the error in (2) is negligible against (4). Hence
$$
 \bar P\gg \sqrt z\,Y^{\theta-1}/A_I
          \ge z^{\theta-1/2-o(1)}.
$$
Letting $\theta\uparrow\Theta_d$ proves (3). No attained supremum is needed. If $b_0<\Theta_d<1$, (4) and the upper bound also imply $\log z/\log Y\to1$ by comparing $Y^{\theta-1}$ with $O_d(z^{\Theta_d-1})$ in (1).

## 4. What would finish the selected path

For each $1/2<b_0<1$ and height $T\ge0$, select one allowed $d$ with all its twists avoiding the closed rectangle $\Re s\ge b_0$, $|\Im s|\le T$ in the critical strip. Keep $d$ **fixed**. The following criterion is equivalent to selected S1 and selected S2.

* Along a cofinal subsequence of the prescribed searches, obtain $\bar P\le z^{b_0-1/2+o(1)}$ for some probability weights on the eligible comparisons.

Indeed (3) then forces $\Theta_d\le b_0$. A putative untwisted right zero can be put strictly to the right of $b_0$ and inside the height bound, where avoidance prevents cancellation. Thus all untwisted zeros are on the line. Taking $T=0$ at arbitrarily small $b_0-1/2$ then yields the twist infimum in [Prime (14)](Prime.md). Conversely those two conditions give a $d$ with all twist real parts strictly below $b_0$, so the upper proof of (3) suffices for every admissible choice.

The universal price of Synthesis, if its lower arithmetic assumptions were proved, would give $P_a\le5\cdot10^9\ell=z^{o(1)}$ everywhere here. The present reduction allows much larger losses and a choice of one jet degree. It does **not** prove that even one such price is available. The no-cancellation conclusion under an off-line hypothesis in (3) shows precisely the strength of the required comparison. This result also leaves the literal all-rebase and universal family predicates intact.

## 5. How sparse can the exceptional set be?

Suppose $\Theta_d>b_0$. For fixed $0<c<c'$ and $s<\Theta_d$, the set
$$
 \{t\in[cX,c'X]: R_d(e^t)> e^{(s-1)t}\}
$$
has Lebesgue measure at least $e^{-o(X)}$ as $X\to\infty$, in the sense that it exceeds $e^{-\epsilon X}$ eventually for every $\epsilon>0$. Indeed use the preceding positive measure at a site with $\max(s,b_0)<\sigma\le\Theta_d$. Outside the set $[G]_+\le e^{(s-\sigma)cX}$, negligible even after integration over the window. Everywhere $[G]_+\ll_d e^{(\Theta_d-\sigma)c'X}$. The density bound for $\nu$ thus gives a lower bound $\gg_{\rho,c,c',d}e^{-(\Theta_d-\sigma)c'X}$. Take $\sigma$ arbitrarily close to $\Theta_d$. No uniformity of the constants in that last choice is required.

Consequently even a price proof outside an exceptional set of logarithmic measure $\le Y^{-\epsilon}$, for any fixed $\epsilon>0$, suffices on cofinally many full search windows at this $d$. Precisely, if $R_d(e^t)\le e^{(b_0-1+o(1))t}$ uniformly there except on that set, take $s$ strictly between $b_0$ and any alleged larger $\Theta_d$. The estimate contradicts the preceding lower bound. One may produce this estimate with the exact identity at each real $x$ and the rebase of Synthesis. This exceptional-set criterion and the single selected comparison of §4 have different quantifiers.

## 6. A two-sided version using the same finite prime list

There is a way to remove the real sign condition at the cost of allowing either orientation of the arithmetic inequality. Let $B_0(x)=B(x)+p(\log x)$. For $N=\lfloor(\log Y)/8\rfloor$ take
$$
 U=(5/4)\log Y+\sum_{j=1}^N U_j,\qquad
 \widehat C=\mathbb E B_0(\lfloor e^U\rfloor),
$$
where the $U_j$ are independent uniform variables on $[0,1]$. This uses the same finite list. For instance, the cumulative function of the sum at $t$ is $\sum_{j=0}^N(-1)^j\binom Nj[t-j]_+^N/N!$ by inclusion-exclusion in a simplex. Its values at the shifted logs of successive integers give all the required probabilities. The full finite expression can be enclosed to error $Y^{-2}$.

For fixed $d$,
$$
 |\widehat C-C_d|\ll_d Y^{(5/4)(\Theta_d-1)-\delta_d}
                              + Y^{-5/4}\log Y \qquad(\delta_d>0).
$$
Indeed the single uniform multiplier at $\lambda-1$ is bounded in modulus by some $q_d<1$ simultaneously for all the sites. For $|\Im\lambda|>4$ it is at most $1/2$, and the remaining finite list satisfies the strict bound by $\Re\lambda<1$. Apply S12 (3) and absolute convergence. The continuous term costs $O_d(Y^{-5/4}\log Y)$, and rounding costs $O(Y^{-5/4})$ because the ramp is uniformly Lipschitz in $t$ by Chebyshev's bound.

Maximize $\varepsilon(B_0(n)-\widehat C)-p(\log n)$ to the precision of §1 over the same integers and $\varepsilon=\pm1$, with fixed tie breaking. Use the resulting $z,\varepsilon$, now with radius $\sqrt z$ in §2. Lipschitz continuity alone gives, for every point of the resulting cell,
$$
 \varepsilon R_d(x)\ge
 \max_{eY\le v\le Y^{3/2}/e}|R_d(v)|-O(z^{-1/2})-2|\widehat C-C_d|.
$$
The endpoints again stay away because both errors tend to zero. The first, complex measure of §3 proves (4) for the absolute value without any sign hypothesis. The centering error is negligible compared with $Y^{\theta-1}$ for $\theta<\Theta_d$ sufficiently close to $\Theta_d$, even at $\Theta_d=1$. The upper proof of (3) is unchanged. Therefore
$$
 \lim_{Y\to\infty}\frac{\log(1+[\varepsilon\bar P]_+)}{\log z}
   =\Theta_d-1/2 .
$$
The same limit holds with $|\bar P|$ in the numerator inside the logarithm in place of the positive part. If $\Theta_d=1/2$ only the upper bound is needed.

This orientation matters. For example, if the only site on an attained rightmost line $\beta>1/2$ were real with a negative coefficient, dominated convergence in S12 (3) would give $x^{1-\beta}R_d(x)\to r_\beta<0$. A positive-part comparison alone could then be small. This is a hypothetical obstruction. No such site has been exhibited.
