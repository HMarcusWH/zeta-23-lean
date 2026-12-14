# The two determinant bounds on one selected datum

**S3–S4.Q–S34 · worked comparison and conditional conclusion**

This is the calculation specified on pages 1 and 5 of the study plan (not included). It uses the interval of [Peak](Peak.md), with arbitrary eligible $a$ and $x=a/b$. The short and long estimates must be evaluated on that same datum. A useful relaxation is to charge the signed local discrepancy between the two determinant ratios. This permits testing different twists **when their discrepancy is controlled**. The resulting formula explains why separate existence of the two cheapest choices proves nothing by itself.

## 1. Data frozen before the comparison

Use $d$ for the allowed prime, $D$ for the row dimension, $n>0$ for the rank retained, $q=D-n$, $C$ for the full column dimension and $f$ for the number of infinite places. Write
$$
 \mathcal R=m\cdot\mathrm{remainder},\qquad
 g_0=4m^2(5r)x^{999},\quad \beta=x^{99}+b^2 x_1^2,\quad K=\beta+g_0 .
$$
Here $g_0$ denotes a completion allowance, distinct from either auxiliary prime. Let $H$ be the common main height of [Synthesis](../study/continuation/Synthesis.md). Use one ordered basis of the row space, whose first $n$ vectors come from the selected columns and whose remaining $q$ vectors supply the completion. Require the period normalizations used in [Heights §§2,7](../study/continuation/Heights.md) and keep their trivial-twist factors fixed. For the Gram matrices after lifting, put
$$
 A=\det G_1,\qquad Z_\theta=\det G_\theta/A .
$$
All determinants and ratios used below must be nonzero. This is a genuine injectivity or nonvanishing hypothesis.

For a finite place test take a prime $p$, an identification $\iota$ as in Heights §1, a forward twist $\theta$, a reciprocal twist $\psi$, and a nonzero completion ratio $\gamma$. The two twists can agree. In the actual application $\gamma$ is the period ratio at $\theta$. Let $B,C_0$ be **fixed** nonzero common factors for the inverse period square and the inverse Gram ratio square, respectively. They must be chosen compatibly with the local families. The required upper bounds and their roles are as follows.

| Factor | Archimedean log upper at every automorphism | Finite log upper at the test |
|---|---|---|
| $A$ | $n(H-\mathcal R+P)+q\beta$ | $\log\lvert\iota(A Z_\theta\lvert\gamma\rvert^{2q})\rvert_p\le F_{p,\iota}$ |
| $B$ | $B_\infty$ | $\log\lvert\iota(B\lvert\gamma\rvert^{-2})\rvert_p\le B_{p,\iota}$ |
| $C_0$ | $C_\infty$ | $\log\lvert\iota(C_0 Z_\psi^{-2})\rvert_p\le C_{p,\iota}$ |

The inner $|\gamma|^2=\gamma\bar\gamma$ is a complex product taken **before** applying $\iota$. For $A$ at infinity use the two mixed exterior powers of [Periods §6.2](Periods.md) and their squared covolume bounds. The two conjugate identifications do not commute in general. At a finite place one can use the determinant expansion there or clearing the two conjugate lattices. The common factors $B,C_0$ are the respective height witnesses from the completion and reciprocal estimates, when available. They are separate from the matrix clearing factors. The reciprocal estimate must use its appropriate powers and lifts at $\psi$.

## 2. A placewise joint inequality

Define
$$
 E_{p,\iota}=\log\left|\iota(Z_\psi/Z_\theta)\right|_p,\qquad
 S=A^2 B^{2q} C_0 .
$$
Adding the three finite inequalities with weights $1,q,1/2$ gives the exact comparison
$$
 \tfrac12\log|\iota S|_p
 \ \le\ F_{p,\iota}+q B_{p,\iota}+\tfrac12 C_{p,\iota}+E_{p,\iota}. \tag{1}
$$
In particular a lower valuation of the reciprocal ratio than the forward ratio costs a **positive** amount. If a separate period ratio $\gamma'$ is used for the $B$ estimate, add $q\log|\iota(|\gamma'|^2/|\gamma|^2)|_p$ on the right. With exact values the sum including these corrections is invariant. Thus the savings can come from bounding the product more accurately, or from the existence of usable tests at different twists. They cannot come from ignoring the compensating factor.

The archimedean hypotheses force $S$ algebraic by the transcendence basis argument in Heights §1. Let $K_S=\mathbb Q(S)$. For every finite place $v$ of this field it suffices to obtain (1) at **one** extension of that place to the allowed identifications, using the same $S$. Use the normalized absolute value $|p|_v=p^{-1}$. The left side is independent of the extension chosen over $v$. Tests and upper bounds on the right may be chosen separately for each $v$. Put $\langle X\rangle_p=\sum_{v\mid p}[K_{S,v}:\mathbb Q_p]X_v/[K_S:\mathbb Q]$. This is an ordinary weighted mean, so even the infimum of all valid right sides at each $v$ suffices. When tests are only given after further finite extension one can average there as well.

Suppose that, for every sufficiently large prime cutoff, we have
$$
 \sum_{p<T}\langle F+E\rangle_p\le J,\quad
 B_\infty+\sum_{p<T}\langle B\rangle_p\le g_0,\quad
 \tfrac12\left(C_\infty+\sum_{p<T}\langle C\rangle_p\right)
          \le D(L+g_0/4-H).
$$
A joint inequality on their weighted sum with weights $1,q,1$ works just as well, interpreting the last term with its one-half already included. Take $T$ above the support of $S$. The product formula for $S$ with weights as above and the archimedean bound now give
$$
 \boxed{n\mathcal R\le nP+DL+Dg_0/4+J+q(K-H).} \tag{2}
$$
The coefficient of the unknown is $n$. In particular the term $q(K-H)$ has the indicated minus sign on $H$. This proof permits cancellation **inside** a place before taking an upper bound and weighted means in place of uniform worst-case costs. If the only known inputs are the three original height witnesses, use $E=0$ and their uniform bounds. Formula (2) then recovers Synthesis (3) on the same datum.

**A local check.** Take $q=0$, $A=C_0=1$, $Z_\theta=p^l$ and $Z_\psi=1$ with $l>0$. The exact forward log bound is $-l\log p$ and the reciprocal bound vanishes. The correction is $l\log p$, giving zero as required. Separately, a basis change by $\mathrm{diag}(1,p^l)$ costs $l\log p$ in a single determinant and $2l\log p$ when used on both sides of a Gram pairing. Full rank alone cannot give a uniform integral estimate.

## 3. Substitution with extra room for rank loss

Use the weaker greedy input of [Marked §7](Marked.md) for the chosen datum. Set $\epsilon=1/(b x_1^2)$ and assume each uncovered fraction $u>\epsilon$ admits a translate gaining at least $Cu/2$, with $C/D\le2$. The recurrence there uses only $\log(1/\epsilon)=\ell+2\log x_1$. Thus it applies unchanged to the small displacement of $u_{\mathrm{time}}=\log x_1$ in Peak §2. It gives
$$
 q\le D/(b x_1^2),\qquad tC/D\le2(\ell+2\log x_1)+2=(2+o(1))\ell .
$$
In the stronger original construction $q\le2D/b^2$ suffices as well. Use $|H|\le b^2 x^{99}$, so $K-H\le1.02b^2x_1^2$ eventually. It follows that $q(K-H)/D\le1.02 b$, even at the weaker rank. Also $g_0/4=o(b)$ since $b$ dominates every fixed power of $x$.

Here is one **conditional** substitution. Use the alternative simultaneous ordinary scale and all its marked primes from [Gauge §8](../study/continuation/Gauge.md). On the retained geometric and reciprocal inputs of Synthesis take
$$
 P\le1300fa\ell,\qquad L\le4\cdot10^9fa\ell,\qquad J\le6Dfa\ell .
$$
Indeed the two clearing prices sum to at most
$2tCfa(1.39\,\#\mathrm{tops}/f+120\ell x/k)$, which is at most $6Dfa\ell$ for all sufficiently late data by the preceding count and $k\ge x^5/2$. Here one uses a common twist for the two directions, hence $E=0$. Since $b\le fa$ and $D/n\le1.001$, (2) gives
$$
 P_a=\mathcal R/(fa)\le 5\cdot10^9\ell .
$$
The original ordinary scale $P\le100fa\ell^{7/3}$ also gives $P_a\le z^{o(1)}$. Either suffices for Peak. These calculations are insensitive to the tiny shifts in $\ell$ and $u$ since the original bounds are on admissible scales.

For the selected target with tolerance $s>0$ even an extra total signed error $Dfa\,z^{s+o(1)}$ in (2) is affordable. For a finite probability distribution over degrees, multiply each instance of (2) by $\omega_a/(n_a f a)$ and sum. This gives exactly the signed comparison in Peak (2) with the corresponding weighted cost. No global identification of vector spaces across different degrees was used. This observation requires actual estimates of the averaged cost. It does not derive them.

**The study plan's exact upper endpoint.** At a single $x$ one can instead set $T=10^6\log x$, $u=T^2$, $\ell=T^{12}$ and use the original upward roundings of [Rebase](../study/continuation/Rebase.md). None of (1), (2), the rank recurrence or the substitution uses equality of the rounded weights across degrees. Thus on the same retained inputs the endpoint has
$$
 R_d(x)\le 5\cdot10^9\cdot3840 A_x\ell/\sqrt x+e^{-T}
        \le x^{-1/2}\exp\big((2\sqrt{22}+o(1))\sqrt{\log x\log\log x}\big)
        \quad\text{as an upper bound}.
$$
For the last upper use the sphere estimate for $A_x$ and absorb the polynomial in $\log x$. The late-time term uses GWIN for this fixed conductor. The first inequality is precisely where a proof stops without the comparison witnesses above. The nearby times of Peak are used to keep the whole collection of nominal weights fixed while permitting a choice of $a$.

## 4. Where a proof still has to enter

* [Mass](Mass.md), [Unfolding](Unfolding.md) and [Sieve](Sieve.md) give the mass and the two global passages on their stated local systems. The single-link estimate, geometric count and local kernels still matter for unconditional rank gain.
* [Marked](Marked.md) and [Vacuum](Vacuum.md) handle the CM calculation and the ordinary estimate on the specified models. Global normalizations, good data, seesaw, the local pairing bounds and the remaining Schur data are required for $A$.
* [Descent](Descent.md) and [Periods](Periods.md) handle parts of the attachment, simultaneous choice and denominator calculation. They leave the specific automorphic inputs, small-cost integral classes, global patching and comparison data needed for $B,C_0$. An upper bound for a mismatched twist additionally needs $E$ in (1).

In particular, choosing a formal product $S=1$ with no verification of the three upper bounds would simply relocate the missing inequality. The unconditional estimate of $P_a$ is still open.
