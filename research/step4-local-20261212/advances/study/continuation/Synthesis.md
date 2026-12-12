# What the joint calculation now costs

**Conditional result on the actual arithmetic objects.** Under the lower inputs listed in §4, the construction gives the pointwise estimate
$$
 \mathcal R=m\cdot\mathrm{remainder}\ \le\ 5\cdot10^9 f a\ell,
 \qquad \ell=\log b,\qquad B=fa\ell^3. \tag{1}
$$
This is a different scale choice from the literal M48 normalization. For the latter we obtain $\mathcal R\le101 B/\ell^{2/3}$ under the same lower inputs. Both estimates use a common family throughout their respective proofs. To compare, the previous [joint calculation](Join.md) gave $2.00012\ell B$. The arithmetic source is [PR 333 at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic), including the explicitly attributed Alpöge / Claude / Anthropic development. These deductions do not invoke its final prime bound or an RH conclusion.

## 1. Choose once at a given datum

Write $D$ for row dimension, $C$ for column dimension, $t$ for the number of selected translates, $n$ for the prefix rank and $q=D-n$. The integer $k=r+1-m$ is a geometric rank, distinct from $q$. Write $d$ for the conductor, $H$ for the main height and $h_T$ for the number of tops. We use $D$ where [Heights](Heights.md) uses $d$ for dimension.

1. [Orbital §5](Orbital.md) proves the clipped Hilbert–Schmidt estimate with relative squared error at most $2.00001b^{-6}$. At threshold $.99C/D$ it misses at most $20001D/b^6$ dimensions. Direct greedy selection in §5.1 gives $tC\le(2\ell-.69)D$ and $0\le q\le 2D/b^2$, hence $n>0$. The metric here is Petersson. The physical isotypic estimate is proved separately in that chapter.
2. Take [Gauge §6](Gauge.md)'s integral ramified spanning set. Select the corresponding translated projected columns spanning the chosen subspace and extract a basis, retaining their preimages and translate labels. Multiplication by one nonzero rational scale preserves all independence relations. Fix either the literal hybrid scale of §1 of Gauge or its new scale of §8. The latter marks all served nonsplit primes **below $x_1$**, including some that may have had a free unmarked test on the old scale. Use that single scale throughout. The ordinary squared covolume exponent of this basis, simultaneously at all required ordinary conjugates, can be taken to be
$$
 V=n(H-\mathcal R+P),\qquad
 P=\begin{cases}
 100B/\ell^{2/3}-2\log d&\text{literal},\\
 1300B/\ell^2-2\log d&\text{alternative}.
 \end{cases}
$$
This uses Hadamard on the actual squared norms. The common scalar for the period map of Heights is fixed before the basis comparison and is distinct from the rational normalization of the columns.
3. At each marked prime use [Local](Local.md) with the integral product and rectangular pullback of [M48](M48.md). The new end count halves the main coefficient. The price summed over nonlevel primes is at most $1.39tCh_Ta$. This is an upper bound computed over the whole eligible range, so enlarging the marked list as above is allowed. At the level prime use the single coordinate multiplicity argument of Gauge §5 once. The combined logarithmic cost satisfies
$$
 \delta\le tCfa\left(1.39\frac{h_T}f+120\ell\frac{x}{k}\right),
 \qquad 2\delta\le6Dfa\ell . \tag{2}
$$
Indeed $h_T\le f$, $k\ge x^5/2$, $\ell\le x^{1/100}$, so $120\ell x/k<.01$. The physical inclusion follows from Gauge §§7–8 on the same list. Local coefficient changes may depend on the embedding and prime. They work for every coprime admissible twist at that place. This argument also applies to dependent lists. Only the subsequent quotient argument uses a basis.

## 2. One completion and the two comparisons

Use the fitted family and completion of [Heights](Heights.md) and [S34](S34.md). The common table scalar is chosen by [TableCost](TableCost.md) before the twists, preserving integral tests and relative determinants. Its smaller norm bound replaces the old table allowance on **every** lift. Put
$$
 g=4m^2(5r)x^{999},\qquad \beta_0=x^{99}+b^2x_1^2,\qquad K_0=\beta_0+g .
$$
Here $g$ denotes the completion allowance, not the product of the auxiliary primes. The forward volume comparison and reciprocal product give
$$
 n\mathcal R\le nP+D\frac{4\cdot10^9 B}{\ell^2}
                  +Dg/4+2\delta+q(K_0-H). \tag{3}
$$
In detail, if $z$ is the family of twist-to-trivial volume ratios, Heights (10) bounds the height of its inverse square by $2D(C_{\rm rec}B+g/4-H)$ with $C_{\rm rec}\le4\cdot10^9/\ell^2$. Heights (11) gives $\mathrm{ht}(z)\le V+2\delta+qK_0$. Multiplying the witnesses to obtain the constant 1 and dividing by two gives (3). The two local determinant charges have already appeared in $2\delta$.

By the crude bound $|H|\le b^2x^{99}$ of [ShortAndEnough](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean#L80-L91), $K_0-H\le1.02b^2 x_1^2$. Since $\log x_1\le\ell^{1/6}$, $q(K_0-H)\le2.04Db$ and $g/4\le241b$. Also $b\le fa$ and $D/n\le1.001$. Therefore, dropping the saving $-2\log d$,
$$
 \mathcal R\le P+2\log d+1.001(4\cdot10^9+250)fa\ell.
$$
This proves (1) at the alternative scale. At the literal scale use $\ell^{4/3}>10^{10}$ to obtain the stated $101B/\ell^{2/3}$.

**The frozen aggregate has a different definition.** Put $L_*=\ell B$ and $B_*=\ell L_*$. With $J=2\delta$ the ordinary inequality $V+2\delta\le n(H-\mathcal R+L_*)+J$ holds. The literal completion cost is $Q+qg=qK_0$. Thus the specified aggregate obeys
$$
 n\mathcal R\le J_*=(2D+n)L_*+2\delta+q(K_0-H)
 \le 3.00001 nL_* \le nB_*.
$$
For the penultimate bound use $D/n\le(1-2/b^2)^{-1}$ and $2\delta/(DL_*)\le6/\ell^3$. For the full joint defect condition one may use the $.99C/D$ spectral selection of S34 with $tC\le2.03D\ell$ instead. Inequality (2) still holds since $4.06\cdot1.4<6$. The estimates with $D_*$ and $K-H$ in S34 §6 apply unchanged, using the same spectral selection for both sides. A lower price for the sharper comparison (3) does not change the definition of $J_*$.

## 3. From first-scale data to the prime residual

For each fixed allowed prime $d$ and $N_0=18480$ set $F_0=\varphi(N_0)$, $X=\log x$, $T=10^6X$. [Rebase](Rebase.md) independently constructs all required first-scale data for $T^{12}\le\ell\le x^{1/100}$. It fixes $A_x=\#\mathrm{tops}/\#\mathrm{thick}$ before $u$ varies. Reconstruct the geometric family at the datum rebased to $u$ for each $u\in[T,T^2]$. Fixing the first scale does not demand that local families be identical across different $u$.

Write $R_d$ and $R_{d,1}$ for the two actual prime errors at moduli $N_0$ and 1. The [exact coefficient-dependent receiver](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean#L72-L98) uses $f=F_0\#\mathrm{tops}$ and gives
$$
 \begin{aligned}
 R_d(x)-R_d(e^u)+A_x R_{d,1}(e^u)
 &=\frac{\mathcal R}{ma\,\#\mathrm{thick}}\\
 &\le5\cdot10^9 F_0 A_x\ell\,x^{-1/2}.
 \end{aligned} \tag{4}
$$
In the receiver's notation take $K=5\cdot10^9/\ell^3$. There are two uses.

* At $\ell=x^\epsilon$ with $0<\epsilon<1/100$ fixed, $A_x\le\ell$ eventually. The right side in (4) is at most $5\cdot10^9F_0 x^{-1/2+2\epsilon}$. For the specified relaxed-power predicate choose $\epsilon=\min(\eta/12,1/200)$ and $\sigma=0$. The literal aggregate above meets the cap with its original order of choices. For the balanced predicate at tolerance $s>0$ take $0<\epsilon<\min(s/2,1/100)$. Here $A_x\le e^T$ and one amplitude works throughout all sufficiently late first windows at this prime.
* At $\ell=T^{12}$ retain the actual $A_x$ in (4). It is $\le e^T$ by Rebase (1) and need not be $\le\ell$. For the one-sided upper it is enough to use $u=T^2$. [GWIN](GWIN.md) bounds the absolute contribution of the two second-scale errors together by $e^{-T}$ at that time. We obtain the single quantitative estimate
$$
 R_d(x)\le x^{-1/2}\exp\left((2\sqrt{22}+o(1))\sqrt{\log x\,\log\log x}\right). \tag{5}
$$
In particular the positive-window energy of [S12](S12.md) satisfies
$$
 E_d(Y)\le\exp\left((4\sqrt{33}+o(1))\sqrt{\log Y\,\log\log Y}\right)
$$
by bounding the exponential at $Y^{3/2}$ and integrating $dx/x$. This is an upper for each fixed allowed prime under the same lower assumptions. For every fixed $\beta>1/2$ it gives $R_d(x)\le x^{\beta-1}$ eventually. The fixed-height avoidance and population arguments of S12 and [Join §3](Join.md) then give S1, S2, the critical-line conclusion and C1 **conditionally**.

There is also a precise alternative target. It suffices to prove a price $\mathcal R\le fa\,e^{o(X)}$ just on one choice of the §3 sphere sets at $\ell=T^{12}$ and $u=T^2$ for each sufficiently large $x$ and each fixed allowed prime. This uses (4)'s equality, $A_x=e^{o(X)}$ and the same selector. If only a cofinal conclusion is sought, the sparse first-scale tests in Join §4 reduce the required family further. This target need not supply all the literal universal predicates.

## 4. Where the independent proof still stops

The following are examples of substantial dependencies used in the displayed deductions. The individual chapters state the relevant identities and cuts more fully. “Retained” means that the paper uses the indicated mathematical input from the attributed source. A source location is evidence of what is being used and carries no new validation here.

| Stage | What the present calculation establishes | Remaining input |
|---|---|---|
| S3 | Clipped trace, orbital summation, exceptional-rank estimate, actual projections and greedy choice | Admissibility and mass, Petersson unfolding, level pair bounds, Schur test, finite block bounds and global sieve. The physical transfer also uses the primitive Rallis, triangle and multiplier identities. |
| S4 and M48 | Integral front of the marked calculation, local end and middle counts, Frobenius coefficient, conjugate transpose, two simultaneous scale constructions and level price | Served-prime data, local representation identities and the lower lattice comparisons specified in Local and M48. The charged Schur inequality in Gauge §9 still needs the theta-product normal form on the null cone and reduction of the standard jets. |
| S4.Q and S34 | Common periods, simultaneous torsion selection, fitted comparison, direction prices, table normalization and reciprocal product | Grid descent, good data, seesaw, global automorphic attachment of the row and distinguished column constituents, balanced rows, Selmer size and patching, the geometric comparison maps and integral pairing. |
| I19 | [Attachment](Attachment.md) derives the three local period extensions from constituents, supplies one filtered frame across iterates, and gives a lattice formula for the exact simultaneous loss | Uniform losses for changing blocks, local period and cup estimates, comparison and the global arithmetic listed in Attachment §8. An example in §2 shows why rational splitting cannot be substituted for an integral estimate. |
| S34+, S34+.S, S1 and S2 | The cost and rebase calculation, (1)–(5), and the corresponding implications | The preceding lower inputs on the same datum. A direct analytic proof of the signed-prime bound independent of those inputs remains open. |

All these estimates are on paper. Relative to the listed facts, the argument constructs the named quantities and obtains the prime upper. It does not show that the full transitive set of facts is valid and independent of prohibited endpoints. In particular a mathematical implication using a retained lemma and an independently audited implementation of that lemma have different evidence. The separate [native path](Native.md) and [bounded-aperture theorem](Window.md) do not require these geometric hypotheses.
