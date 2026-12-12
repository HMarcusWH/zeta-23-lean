# From the individual kernels to the physical rows

All definitions refer to Zeta23Arithmetic at [d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic). The geometric inputs retain the Alpöge / Claude / Anthropic attribution and Apache-2.0 provenance of lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207. This is a paper deduction. The single-kernel and arithmetic inputs left at the end are substantial.

## Claims

Write $\ell=D.\mathrm{logB}$, $b=e^\ell$, $X=\log x$, $V=\log x_1$, $B=fa\ell^3$, $H=D.\mathrm{mainHeight}$, $\mathcal R=mD.\mathrm{remainder}$, $h_T=\#\mathrm{tops}$, $C=\dim\mathrm{Column}$. Here $d$ is the quadratic conductor, $k=D.k$ and $t$ is a set of translates. In Heights these are $d_K$, $k$ and a separate translate set. The symbols $N$ and $q$ here always denote the level prime and the positive scale, respectively. Keep the **literal** rational hybrid normalization of M48. Its integral ramified spanning family can be taken to satisfy, simultaneously for every translate and ordinary conjugate,
$$
 \log\|\Theta_1(q\,\mathrm{projectedPoincare}(s)\phi)\|^2
 \le H-\mathcal R+100B/\ell^{2/3}-2\log d. \tag{1}
$$
A zero vector satisfies the corresponding exponential inequality. The error is below $10^{-6} B$. At each prime and each embedded valuation, the same integral source conditions work for all twists with conductor prime to that prime. The logarithmic price at $N$ can be reduced to
$$
 |t|\,(m/2+1)\,C h_T a\,\log N/k
 \ \le\ 120|t|Cfa\,\ell x/k. \tag{2}
$$
At other primes use the marked determinant estimate of M48 only on the exceptional set $E'$. Neither the scale nor the ordinary family depends on the local choices.

We give the proof including two accounting details. At $p=d$ there is a zeroth coupling term even though there is no zeroth term in the ask. At $N$ the budget for imposing divisibility is governed by the total multiplicity of **one** coordinate in the stage-zero representation.

## 1. Scale and supported primes

Use the admissible data of New/Data/AdmissibleData. The scale inequalities give
$$
 V\ge10^6X,\quad \ell\ge\max(V^6,10^6 V),\quad X\ge100\log\ell,\quad
 \log\ell\ge10^{12}c_0,\quad c_0=P.c\ge64.
$$
Write $r_0=D.r$, $n_j=k+j(5r_0+1)$. Then $m\in[\sqrt x,2\sqrt x]$, $r_0\in[x^5,3x^5]$, $k=r_0+1-m$, $n_m\le x^6$. From $2^s=m^{22}$, $s\le32X$, $N_1=N_0 3^{\lfloor\log_3 s\rfloor+5}2^s$, we have $f\le N_1\le x^{12}$ and $N_1d\le x^{13}$. Rounding adds at most $N_1$. Thus
$$
 xb\le a\le xb+N_1,\qquad
 w_\sigma=a/(x\text{ on thick},\ x_1\text{ elsewhere}),\qquad
 w_\sigma\le w_j(\sigma)\le w_\sigma+x^{42}\le2b\quad(j\le2m).
$$
Here $w_j$ includes the rounded baseline and $(2j+1)r_0^8$. Use the actual level prime $N$, with $m\ell\le\log N\le30m\ell$ and the sharper lower endpoint used in §6.

Let $\mathcal P$ be the nonsplit primes below $x_1$, $\omega=(1-\chi_d(p))/2$, $\sigma'=\mathrm{placeOfInt}(-p^e)\sigma$ and “live” mean $e\ge1$ with $e$ odd or $p=d$. Put
$$
 A_p(y,\sigma)=\omega\sum_{e\ {\rm live}}(y/p^e-w_{\sigma'})_+,\qquad
 G_p=m\left(\sum_{\tau\in{\rm tops}} A_p(a,\tau)+k\sum_\sigma A_p(w_\sigma,\sigma)\right).
$$
Write $K_U$ for the sum of $a/p^e$ over live pairs $(\sigma,e)$ with both ends in $\mathrm{tops}\setminus U$. Put $\Delta_p=fa\ell^2/p$, $D_p=\Delta_p$ multiplied by $m$ if $p\equiv\pm1\bmod m$. Take
$$
 u_p=\min\{\lceil mK_\varnothing+D_p-G_p\rceil,\ \lfloor3D_p-G_p\rfloor\}
 \quad(p\in\mathcal P),\qquad
 u_N=\lfloor4mfb\rfloor,\qquad q=N^{u_N}\prod_{\mathcal P} p^{u_p}.
$$
The level splits, so there is no overlap. Set all omitted exponents to zero. This finite positive rational has $|q|_p=p^{-u_p}$ for every choice of embedding. Let $E'$ be the primes where the first entry strictly exceeds the second.

At $p=d$, the hypothesis $d^e\ne-1\bmod N_0$ prevents any collision. At an inert prime a collision requires $o=\mathrm{ord}(-p\bmod N_0)$ to divide the odd number $e$. If $p$ is nonshort and unserved then all collisions have $e\ge r+1$, $r=\lceil\log_p m\rceil$. Consequently $mK_\varnothing\le2fa/p$ there. At short primes $mK_\varnothing\le2mfa/p$. In either case $mK_\varnothing\le D_p$, so the ceiling fits. Hence every prime of $E'$ is served, and $d$ saves at least one full unit since $2D_d\ge2$.

Write $S=\sum_{\mathcal P}G_p\log p$. Then
$$
 \log q+S+\log d
 \le 3\sum_{\mathcal P}D_p\log p+4mfb\log N
 \le 15fa\ell^2 V(1+V)+480fa\ell. \tag{3}
$$
Indeed the unweighted reciprocal sum is at most $1+V$. For each of $p=mc\pm1$, $m/p\le2/c$, $1\le c\le x_1$. Apply the harmonic bound twice and $\log p\le V$. The last term uses $m^2b\le4a$. Thus twice the right side is at most $61fa\ell^{7/3}$.

## 2. Passing from one kernel to a chain

Fix a good datum in the literal sense of New/Columns/ChainValuation. It has finite support, coefficients integral for every embedding away from the twist conductor, ordinary conjugate absolute sum at most $\exp(x^{60})$ for the trivial twist, the stated joint invariance and the paired expansion at $N$. The translated vacuum is standard with parameter $\pi_G$ away from $N$ and the twist conductor, and with parameter 1 also away from $g=g_0g_1$. This follows by multiplying the allowed translations by $\pi_G$ and using $\pi_G\bar\pi_G=g$. At a marked pair the vacuum stays fixed under local projection, since both components are integral. The characters are unramified there and at $N$ by the tame support conditions.

Let $F_j$ be the gauge of a stage value at $g_j d_j$, where the point $d_j$ is fixed. It is the coordinate maximum after applying the inverse of $g_jd_j$ in the Weyl realization. For ordinary estimates take the square root of the conjugate Weyl norm squared. Suppose each datum, possibly changed by a linear map commuting on the given data with the two successive levels, has one-kernel bound $F_{j+1}\le R_j F_j$ at every pair of points. The resulting chain has bound
$$
 \sup F_m\le \prod_{j<m} R_j\ \sup F_0
$$
in the integral case. In the ordinary case multiply the right side by the absolute coefficient sum and $\prod_{j<m}\#\mathrm{StdClasses}(K_j)$.

Here is why one can use the level classes even for summands that are not individually invariant. Insert the class integral at the first interface. The action of the source level on the column is trivial. The joint tensor identity moves a level variable between successive kernels by equivariance, where its actions cancel. This remains true after changing the data by the commuting maps. The resulting integrand **after summing support** descends at every interface. The normalized integral of each level coset is one and all rational stabilizers at these levels are trivial. Thus each tuple of class representatives contributes the sum over support of the iterated matrices, in their original order, evaluated on the initial column value. Apply the one-kernel inequalities along this tuple. Ordinary triangle inequalities give the stated extra factors. The ultrametric inequality takes a maximum and the support coefficients are integral. This argument uses the defining class integral, with no separate level invariance of an individual support point.

Restriction evaluates at $\mathrm{diag}(g,1)$, applies the integral branching matrix $M$ and multiplies by $\prod_\tau\Phi_\tau(\bar\pi)^{-b_\tau}$, with $b_\tau=\mathrm{branchExp}(\tau)$. The block equivariance law of $M$ turns the input gauge at $\mathrm{diag}(g,1)d_m$ into the output gauge at $g$, with the last-axis characters. For $p\ne N$ take $d_m=1$ and all displayed factors are units. For $p=N$ take $d_m=\mathrm{diagPointN}(m)$. In the weight embedding its last-axis entry is $N$ precisely when $\overline{\mathrm{inducedPlace}(\tau)}\mid\pi$, and 1 otherwise. Its valuation equals that of $\Phi_\tau(\bar\pi)$, so the two scalar valuations cancel, including for negative $b_\tau$. The entries of $M$ then cost at most one. Ordinarily $\pi\bar\pi=N$ gives squared multiplier $N^{-\sum b_\tau}$. The branching matrix bound costs at most $\exp(x^{70})$ squared, and $b_\tau\ge a1_{\rm tops}(\tau)-2b$ by the retained height-one columns and the last determinant weight $n_{m-1}/2-w_m(\tau)$.

## 3. Direct comparison with the jet

At the step from $j$ to $j+1$, write $n=n_{j+1}$, $u_\sigma$ for the count of columns other than height one below $n$, $B_\sigma$ for their boxes. For a set $U$ put $t_\sigma=a1_{\mathrm{tops}\setminus U}(\sigma)$. Then
$$
 kw_\sigma\le B_\sigma\le kw_\sigma+x^{60},\qquad u_\sigma\le w_\sigma+x^{60}.
$$
Indeed the multiplicity at $k$ is $w_1-\lfloor(k+5r_0+1)/2\rfloor\ge w_\sigma$, and at most $n$ further heights contribute at most $2r_0^8$ columns each. Set $Z=h_T a+\sum B_\sigma$, $l=\lfloor\log_p Z\rfloor$, $v=a/(pm)$. For $p\in\mathcal P$, $Z\ge a$, $\log Z\le2\ell$, $l+1\le4\ell$, $v\ge x^{100}$. The coupling cost is
$$
 C_e(\sigma)=\min(t_\sigma/p^e,u_{\sigma'}+t_{\sigma'})
  +u_\sigma/p^e+\min(B_\sigma/p^e,B_{\sigma'}).
$$
The base jet exponent, before tableau charges, in New/Curve/JetDivisibility and New/Columns/JetExponentBound is
$$
 J=\omega\Big(Z\sum_{e\ {\rm live}}p^{-e}
 -\sum_{0\le e\le l,\ e\ {\rm odd\ or}\ p=d}\ \sum_\sigma C_e(\sigma)\Big)-fn^3(l+1).
$$
The leading factor is the geometric identity for $1/(p-1)-\rho_p$.

For positive live $e\le l$, the last minimum is bounded by $k\min(w_\sigma/p^e,w_{\sigma'})+x^{60}$. Also $u_\sigma/p^e\le v$ since $m(w_\sigma+x^{60})\le a$. The first minimum is bounded above by
$$
 1_{\rm tops}(\sigma)\min(a/p^e,w_{\sigma'})
 +1_{\rm collision}( \sigma,e)a/p^e
 +x^{60}-1_{e=1}1_{\mathrm{tops}\cap U}(\sigma)a/x_1.
$$
If the second top is absent or excluded, use the low-column bound. If the first top is excluded the actual minimum vanishes and the subtraction fits since $p<x_1$. For $e>l$ keep the positive baseline and pay no coupling.

**Zeroth term.** Only $p=d$ has it. Two thick ends would both have class $-1\bmod N_0$, impossible under multiplication by $-1$. Two top ends are likewise impossible. Thus the last minimum is bounded by $ka/x_1+x^{60}$, and the first two terms by $2(a/x+x^{60})$ together. Since $d\le c_0$, $m\le2\sqrt x$, $x_1\ge x^{10^6}$, this costs at most $3v$ per place. In particular no zeroth positive geometric term was added. Subtracting the minima from their baselines gives precisely the two positive parts in the ask. Since $n^3\le v$,
$$
 J\ge G_p/m-K_U+\omega\,\#({\rm tops}\cap U)a/x_1-4f(l+1)v. \tag{4}
$$

## 4. Moving the Hecke product and paying the charges

Fix $p\in E'$ and an embedded valuation. Write $\lambda_\tau$ for the place induced by $\tau$. The cyclotomic description gives that multiplication by $-p$ exchanges the two places of each induced pair. Precisely the powers of $-p$ exhaust the embeddings inducing that pair. The order of $-p$ is divisible by $m$. Indeed if $m=2^z$ and $\nu_2(p\pm1)<z$ for both signs, the usual factorization of $(-p)^{2^i}-1$ adds one factor 2 per squaring after the first. The order modulo $2^{22z}$ must therefore be divisible by $2^z$. Here $p$ is odd since every prime dividing $N_1$ splits in the quadratic field. The power $(-p)^o$ moves between tops inducing conjugate places. Both orientations occur and are distinct. Choose one place per pair meeting the tops and call their set $\Lambda$. Let $U=\{\tau:\lambda_\tau\in\Lambda\}$. Every live top collision meets $U$, so $K_U=0$. No embedding inducing either side of a marked pair is thick, since $-1\bmod N_0$ cannot be in the odd order subgroup generated by $-p$. In particular multiplication by $-p$ proves
$$
 \sum_\tau F(w_i(\tau),\lambda_\tau)=
 \sum_\tau F(w_i(\tau),\bar\lambda_\tau)
$$
whenever $F$ is supported on $\Lambda$ in its second argument. This is the balance used both in character valuations and in tableau determinants.

### Transfer at a single mark

At $\lambda\in\Lambda$ write $Q=p^{2h}$ for the residue cardinality, so $2h=\mathrm{ord}(-p\bmod N_1)\le f$. Let $T_i^{(e)}$ be the **unnormalized** basic double coset acting at stage $e$. For a fixed support point let $C_e$ denote its unmodified chain of $e$ lifts. For fixed $j<m$ put
$$
 y_e(i)=p^{h(n_{j+1}-n_e)i} Q^{\binom i2},\qquad
 P_e(U_0)=\prod_{a<e}\prod_{b'<5r_0+1}
  (1-U_0 Q^{b'}p^{h n_j}\chi_{a+1}(\lambda)).
$$
$\chi_{a+1}$ denotes the base change of the chain character at a local uniformizer. It is integral by the weight character formula, since the valuation contribution is a signed sum of the $w_{a+1}$ on the two fibers and balance makes it zero. Unramifiedness gives unit factors on compact determinants. The primitive spherical pairing identity in Lib/Weil/Unramified/HeckeTransfer gives, for spherical $\phi$,
$$
 \sum_i(-U_0)^i y_e(i)T_i^{(e)}C_e\phi
 =P_e(U_0)C_e\left(\sum_i(-U_0)^i y_0(i)T_i^{(0)}\phi\right).
$$
Here the Hecke polynomial has coefficients $(-X)^i Q^{\binom i2}T_i$. Start at $e=0$ and use the pairing identity at each vacuum. The backward parameter gains $Q^{(n_{a+1}-n_a)/2}$ and the new linear factors carry $Q^{n_a/2}p^{h(n_{j+1}-n_{a+1})}=p^{hn_j}$. Sphericity propagates at each step. These factors depend only on characters and ranks.

Set $\delta_p=rf(n_m+r)$. Invert $P_{j+1}$ modulo $U_0^{r+1}$, possible integrally because its constant term is 1. Extract degree $r$ and multiply by $(-1)^r p^{\delta_p}/y_0(r)$, integral since $h[(n_{j+1}-n_0)r+r(r-1)]\le\delta_p$. We obtain coefficients $c_i$ integral and common to all support points with
$$
 \sum_{i\le r} c_iT_i^{(j+1)} C_{j+1}=p^{\delta_p} C_{j+1} T_r^{(0)}.
$$
Write $A_\lambda=a\,\#\{\tau\in{\rm tops}:\lambda_\tau=\lambda\}$ and $Y_0$ for the ordered product of $p^{A_\lambda}T_r^{(0)}$. On datum $j$ apply the ordered product of $p^{A_\lambda-\delta_p}\sum c_iT_i$ using the target action on the datum. Source actions commute. On the data in question the target Hecke operator intertwines the compact stabilizer. Indeed the vacuum is fixed at the mark and multiplication by a compact element permutes the cosets modulo right compact factors. Earlier operators at other marks preserve this property. Equivariance moves each target operator through the last lift and the displayed identity then inserts the corresponding source operator. Induct on the list, starting with the rightmost mark, using that every partial source product preserves the column level. This gives
$$
 L_j(\mathrm{modified\ datum})C_j=C_{j+1}Y_0.
$$
Iterating over stages gives the original chain on $Y=Y_0^m$. No permutation between operators at the same prime has been required.

### The shell of a target coset

Each tuple of target cosets factors into compact matrices and a simultaneous diagonal, with entries $p$ on $J_\lambda$ of size at most $r$ at $\lambda$ and inverse entries at $\bar\lambda$. A gauge calculation needs the diagonal **at the weight embeddings**. For a label $b'$ the logarithm to base $p$ of its absolute value is
$$
 d_{\tau b'}=1_{\lambda_\tau\in\Lambda,\, b'\in J_{\lambda_\tau}}
 -1_{\bar\lambda_\tau\in\Lambda,\, b'\in J_{\bar\lambda_\tau}}.
$$
The reversal comes from conjugation in the weight embedding. Compact factors may be absorbed into standard data. To see the reduction for arbitrary evaluation points, use weak approximation to choose a rational multiplier making the source integral above $p$, and a target multiplier making the target times the first compact and diagonal integral, also after conjugating by that diagonal. These are simultaneous open conditions about the identity. Rational equivariance preserves gauges. Move the resulting compact factors through the kernel by the pair action, which preserves standard data. The remaining matrix is a standard jet with the row multiplied by the diagonal weight. Its norm is bounded by the maximum of the weighted entries.

For $p\in\mathcal P$ the standard jet reduces to theta products at radius at most one by the integral jet expansion and the period-factor unit formula. Use the theta-product normal form at degree $Z$, with parameter norms $p^{-\rho_p}$ and $p^{-\omega}$. Its null constraints are exactly the edges indexed by the second sum in §3. Apply the primitive null-cone estimate with charges on a box of height $h'$ and label $b'$ as follows. Give one unit if $\lambda_\tau\in\Lambda$, $h'=1$ and $b'\notin J_{\lambda_\tau}$, or if $\bar\lambda_\tau\in\Lambda$ and $b'\in J_{\bar\lambda_\tau}$. Otherwise give zero. In each omitted coupling one end is a marked singleton, the other in its conjugate fiber with the same label. The two tests on the label are complementary. Thus the null-cone charge hypothesis holds. The determinant exponent $\sum_{\tau,b'}(n_j/2-w_{j+1}(\tau))d_{\tau b'}$ vanishes by balance. Adding $d_{\tau b'}$ to the box charges leaves zero on the conjugate side, one per marked singleton and at most $r$ per other marked column, since labels in a column are distinct. Relative to the jet exponent $J$, the shell therefore costs at most
$$
 \sum_{\lambda\in\Lambda} A_\lambda+r\sum_{\sigma\in U}u_\sigma-J.
$$
The transfer coefficients add $\sum_\lambda(\delta_p-A_\lambda)$ by the ultrametric inequality. With no marks the same argument applies to every $p\in\mathcal P$, including $d$, taking all charges zero.

For $p\le m$, $r\le m$ and $m^3/x_1\ll1$ give $r(a/x_1+x^{60})\le v$. For $p>m$ one has $r=o=1$. The entire marked orbit then consists of tops, so $r u_\sigma\le a/x_1+v$ on $U$. In both cases $\#\Lambda\,\delta_p\le fv$, since $\#\Lambda\le f$ and $rf(n_m+r)<x^{100}$. Hence
$$
 \#\Lambda\,\delta_p+r\sum_{\sigma\in U}u_\sigma
 \le 2fv+\#({\rm tops}\cap U)a/x_1.
$$
Equation (4) pays the second term exactly. Summing over the $m$ stages and applying §2 gives the sharpened exponents, with $E_p=18fa\ell/p$,
$$
 \begin{aligned}
 \mathrm{gauge}(B_\mu(Yu))&\le p^{E_p-G_p} &&(p\in E'),\\
 \mathrm{gauge}(B_\mu(v'))&\le p^{mK_\varnothing+E_p-G_p} &&(p\in\mathcal P),
 \end{aligned} \tag{5}
$$
for integral columns $u,v'$. Away from $\mathcal P\cup\{N\}$, the standard-data estimate with parameter $\pi_G$ gives factor $(|\bar\pi_G|_p/|\bar\pi_Gd|_p)^Z=1$, including at $g_0,g_1$.

## 5. The level calculation

Fix an embedding at $N$, let $P'$ be the noninduced set of split places and let $S_\pi$ consist of the places dividing $\pi$. Write $D_j(S)$ for the embedded diagonal with last coordinate $N$ on $P'\cap S$ and $d_j=D_j(S_\pi)$. Write $F_j$ here for the finite Fourier operator in New/Seesaw/NamesAtSplitLevel, and $U_0$ for the **local** diagonal with last coordinate $N^{-1}$ on all $P'$. In the local representation $\rho_j$ conjugated by $d_j$,
$$
 F_j=\rho_j(U_0)\sum_{y:\,y_{\rm last}\ {\rm unit}}
      \psi_N(y_{\rm last})\rho_j(k_y),
$$
where $k_y$ has both last row and column $y$ modulo $N$. Such matrices can be obtained from the identity with last column replaced by $y$, multiplying by its transpose and dividing by $y_{\rm last}$. Use the residue ring $\prod_{P'}\mathbb F_N$.

### Fourier reduction of the pairs

For each support point let $L_j[f]$ be lifting by the datum obtained by naming $f$ on $P'$ and acting by $(d_j,d_{j+1})$. Let $B_y$ indicate last column $y$, $B_*=B_{e_{\rm last}}$, $E_*$ indicate last row $e_{\rm last}$, and $C_y$ denote the additive character pairing the last row with $y$. All these residue functions are extended by zero off integral matrices. We use the primitive named pair action. On local arguments $(a',b')$ its change of variable is $Z\mapsto (b')^{-1}Za'$ with coefficient
$$
 D_{\chi,n_{j+1}}(a')^{-1} D_{\chi,n_j}(b'),\qquad
 D_{\chi,k'}(g')=\prod_{w\in P'}\chi_w(\det g'_w)|\det g'_w|_w^{-k'/2},
$$
where $\chi$ is the base change for this step. Integral invertibles contribute no character. Substituting $a'=b'=U_0$ gives
$$
 \rho_{j+1}(U_0)L_j[E_*]=\gamma_j L_j[B_*]\rho_j(U_0),\qquad
 |\gamma_j|_N\le1,
$$
because $E_*(U_0^{-1}ZU_0)=B_*(Z)$ by inspection of the last row and column. The coefficient is the ratio $D_{\chi,n_{j+1}}(U_0^{-1})/D_{\chi,n_j}(U_0^{-1})$, whose character terms cancel.

Ramification means being in the image of $1-\rho_j(c)$ for a unit scalar at each local factor, trivial modulo $N$ elsewhere. Every ramified column has this property by the central difference construction, using inverse conjugate units if needed. It persists under $F_j$ by centrality and under $L_j[B_*]$ by simultaneous scalar equivariance. An indicator of a last column or row vanishing at a local factor annihilates such a vector, since scaling there preserves the indicator. A condition on the bottom right entry alone vanishing there works as well.

On these vectors,
$$
 \rho_{j+1}(U_0)L_j[C_{e_{\rm last}}]
 =F_{j+1}L_j[B_*]=\gamma_j L_j[B_*]F_j.
$$
For the first equality partition by last column, discard nonunit last entries by partitioning first by bottom right entry, and translate $B_*$ via $k_y$. For the second partition by last row, translate $E_*$ using the same $k_y$, and apply the diagonal identity. In each paired sum a nonprimitive $y$ gives zero by the same scalar argument. All primitive $y$ give the same result by transitivity of the middle integral group and cancellation of its simultaneous actions. Each pair thus contributes an integer count and one Fourier operator. Moving successive Fourier operators back across all preceding lifts adds only factors $\gamma_j$ of norm at most one.

More explicitly the paired translation identity on the two projected vacua gives the sum of named functions $B_y(ZD_{2i}(S_\pi))$ and $C_y(D_{2i+2}(P'\setminus S_\pi)Z)$ in the two factors, with the local components understood. This lower identity uses finite additive orthogonality at the split places. Moving these diagonals through the two lifts with the displayed pair action yields
$$
 d'_i\,\rho_{2i+2}(U_0)\sum_y L_{2i+1}[C_y]L_{2i}[B_y].
$$
The first factor of $d'_i$ is $D_{\chi_{2i+1},n_{2i+1}}$ at the positive diagonal on $S_\pi$, the second $D_{\chi_{2i+2},n_{2i+1}}$ at the positive diagonal on its complement. Indeed the middle $d_{2i+1}$ cancels and the last shift is inverse on the full set. Each positive diagonal character has norm at most $N^{2fb}$ by the weight formula $w_j\le2b$ and nonnegative rank. Over $m/2$ pairs this costs at most $N^{2mfb}$. All scalars are common to support points.

To apply §2 to the remaining $B_*$-data, conjugate each level by $d_j$. At $P'$ its local component is integral invertible and fixes the last vector modulo $N$. This follows by scaling the last row down and column up where $w\mid\pi$, using the level row congruence, and using the inverse conjugate row congruence elsewhere. Consequently the last-column cut is invariant, and the shifted naming map intertwines the level actions. In gauges at $d_j,d_{j+1}$ the shifts cancel. The unshifted cut costs at most $N^{fb}$ per step. Here are the denominators behind this bound. Choose an integer of the quadratic field $\alpha$ vanishing at the induced prime over $N$ and a unit at its conjugate, by the split Chinese remainder theorem. Then $\bar\alpha$ vanishes on all $P'$ while $|\bar\alpha d|_N=1$ at the chosen embedding. The finite residue expansion with modulus supported on $P'$ writes the indicator as an additive character sum divided by at most $N^{2fn_jn_{j+1}}$ in divisibility order, using $N$ to clear the modulus. The shifts in this expansion become integral after multiplication by $\alpha$, using $\bar\alpha$ as the alternate modulus multiple. The projected vacuum also has this standard-data property because the projection removes the local translations and $g$ is prime to $N$. This is precisely the two choices of modulus multiple in New/Curve/IntegralVacuum, isAdmissibleComb_name. The standard jet bound now costs at most one and $2n_j n_{j+1}\le b$.

The good datum's paired expansion, §2 and the preceding calculation prove
$$
 \mathrm{gauge}(B_\mu(\phi))\le N^{3mfb}
 \quad\text{if $\phi$ is ramified and $F_0^{m/2}\phi$ is a column integral at $d_0$.} \tag{6}
$$
In particular $u_N$ suffices. No inversion of a Gauss sum is involved.

### Price of the Fourier preimage

Write $d_*=d_0$, $D(S)=D_0(S)$, $W(c)$ for columns integral at $c$ and $F=F_0$. First $F$ preserves the column space. In fact if the local level element in conjugated coordinates is $u$, then $u$ fixes the last column modulo $N$ and $v=U_0^{-1}uU_0$ is integral invertible fixing the last row modulo $N$. The substitution $y\mapsto\bar v y$ preserves the coefficient, where the bar here denotes reduction. The residual factor $k_{\bar v y}^{-1}v k_y$ fixes the last vector modulo $N$, hence belongs to the conjugated local level. For the latter implication conjugate back by $d_*$, use the level row congruence and its inverse conjugate as in the direct check above. The action outside $N$ is unchanged. This proves invariance even when the initial level element has components away from $N$.

Passing from a list in $W(d_*D(S)^{-1})$ to combinations lying in $W(d_*)$ costs at most
$$
 t_*=\sum_{c,I}\sum_\tau \mathrm{tableauWeight}(I,\tau,\mathrm{last})
$$
in determinant valuation. Here $c$ runs over classes at level zero and $I$ over Weyl indices. Indeed choose for each class a representative $z$ with both $z d_*D(S)^{-1}$ and $D(S)^{-1}z d_*$ integral invertible above $N$, by weak approximation at their simultaneous identity neighborhoods (take $z$ locally near $D(S)d_*^{-1}$). The original entries at $z$ are integral. Impose divisibility on entry $(c,I)$ by $N^{\sum_\tau\mathrm{tableauWeight}(I,\tau,\mathrm{last})}$. Since $(zd_*)^{-1}=(D(S)^{-1}zd_*)^{-1}D(S)^{-1}$, the weight action of $(zd_*)^{-1}$ proceeds by the last-axis inverse diagonal on a subset of embeddings, followed by an integral invertible matrix. The imposed condition thus suffices, using lastEntry zero at stage zero. The same holds at other representatives by rational equivariance and $d_*^{-1}K_0d_*$ being compact integral above $N$. Each row condition of order $u$ costs at most $u$ on an arbitrary list. Pick an entry of minimum valuation, eliminate the other entries over the valuation ring and multiply this direction by $N^u$. Iterate on the transformed list, skipping zero rows.

The sum $t_*$ is independent of the chosen coordinate. Indeed diagonal matrices scaling one axis by 2 are conjugate by permutations. Their determinants in the representation across all classes are powers of 2 with exactly these exponents. The sum over all $k$ axes equals $C h_T a$, since at rank $k$ the only positive heights **strictly below** $k$ that occur are the top singletons, and freeness identifies $C$ with the number of class-index pairs. Consequently $t_*=C h_T a/k$ is an integer.

Take $S=S_\pi$ first, passing from $W(1)$ to $W(d_*)$. For $\phi\in W(d_*)$, the Fourier formula gives $F\phi\in W(d_*D(P')^{-1})$. Indeed each term at $g'$ evaluates $\phi$ at $g'd_* D(P')^{-1} k_y d_*^{-1}$ with the local embedding understood. Its gauge at that argument times $d_*$ is the new gauge up to the integral $k_y$, and the additive coefficient is a unit. Apply the comparison again with $S=P'$ on these images, pulling the same matrix of combinations back to the original list. Repeat $m/2$ times. This costs $(m/2+1)t_*$, proving (2) per block by $\log N\le30m\ell$, $m^2\le4x$. All tests here are independent of twist. In particular this also fits $4mfbC$ in valuation units since $a\le2xb$ and $k\ge x$.

## 6. A short spanning family and the ordinary bound

We give details to control costs before inflating to the published per-row budget. Write $R=6(N_1d)(fk)^2$, so $\log R\le60X$. For each class representative $z$, short-basis transference for the standard space supplies a matrix $A_z\in\mathrm{GL}_k(E)$ with $z^{-1}A_z$ integral at all finite places and conjugate entries bounded by $R$, using $N_1d$ in the different. At stage zero the representation has determinant exponent zero and at each top just one symmetric power of degree $a$. Take a delta form at the class with value obtained by applying the Schur matrix of $A_z$ in the weight embeddings to a pure power at each top, with coordinates roots of unity. These forms are integral for every embedding by $z^{-1}A_z$ integrality and the integral Schur formulas. Under any ordinary conjugate the squared norm is at most $(k^3R^2)^{h_Ta}$, since each transformed coordinate is bounded by $kR$ and the squared Weyl norm on pure powers is the corresponding power of the squared vector norm. This normalization follows by evaluation of the one-row Weyl kernel at a basis vector. The values span since a polynomial vanishing on a Cartesian power of the roots of unity is zero, by induction in the variables. Invertibility of $A_z$ and freeness finish the spanning argument.

Apply the product of the $f$ central differences defining ramification. Central compact translations preserve all gauges and permute the evaluation points, so each difference costs at most 4 in squared norm. The resulting set spans the ramified image, remains integral everywhere and has log squared norm at most
$$
 f\log4+h_T a(3\log k+2\log R)\le 200faX.
$$
This set is fixed independently of the valuation, translation and twist.

For the trivial twist the ordinary single-jet input used below is the operator part of New/Rows/MemberKernels, norm_jet_le_of_isAdmissibleComb, applied to each single translated vacuum with parameter $a+1$. Put $\Omega=P.\mathrm{bigOmega}(s)$, $g=g_0g_1$, $u=\log(g/\Omega)$ and $\mathrm{st}(z)=\log(z!)+zu$. The norm identity for $\pi_G$ and the root discriminant bounds give $0\le u\le22\ell+13X$. At each stage the log squared operator cost is at most
$$
 2c_0(N_1 n_j n_{j+1}+1)^2+
 2 f n_j n_{j+1}\log(2a+4)
 +\sum_{\sigma,i<n_j}\left(\frac{R_{\sigma i}}{a+1}
                   +\mathrm{st}(R_{\sigma i})\right),
$$
where $R_{\sigma i}=\sum_{i<h<n_{j+1}}\kappa_\sigma(h)$. The comparison row lengths are $a1_{\rm tops}(\sigma)$ at $i=0$, $w_0(\sigma)$ at $1\le i<k$, and zero thereafter. At every place the sum of positive increases is at most $2b+n_j x^{50}\le3b$ because the $k$-height term in the first row is at most $2b$ and each row receives at most $x^{50}$ beyond its comparison from the weight gap and the higher columns. All lengths are at most $2a$. Thus increasing by one costs at most $\log(2a+1)+u\le30\ell$. The fractions sum to at most $2fn_j$ per stage. Bounding $k-1$ by $k$ is allowed because $\mathrm{st}\ge0$.

The total squared log error for these kernels, support, class counts, restriction and projection above the main terms is bounded by
$$
 90mfb\ell+2fb\log N+x^{105}. \tag{7}
$$
For clarity, the first two jet prefactors and fractions sum to at most $x^{55}$ since $\ell\le x^{1/100}$. The support costs $2x^{60}$. For any relevant rank $n\le2n_m$ the maximal-level class bound is $(1+2(6N_1d(fn)^2)^3)^{4fn^2}$ and passing to principal level $gN$ costs at most $(gN)^{2fn^2}$ by reduction of matrices. These log counts are each below $x^{30}$ and the levels used contain this principal level. The restriction contributes $x^{70}$ and $2fb\log N$ above $-h_Ta\log N$. For projection write the sum of translates with coefficients $|\mathcal G|e_0(u')$, where $\mathcal G=D.G$. Every conjugate of $e_0$ is a central idempotent and its coefficients are bounded by 1 by the regular representation, since it is an orthogonal projector. The total coefficient sum is bounded by $|\mathcal G|^2$. The group order has logarithm at most $x^{32}$ by counting matrices over the chosen residue fields. This and the output class count cost less than $x^{99}$. These bounds prove (7) for the universal family after the seesaw equality at the trivial twist.

The main terms so far, excluding the scale and source, are
$$
 m\left(h_T\mathrm{st}(a)+k\sum_\sigma\mathrm{st}(w_0(\sigma))\right)-h_Ta\log N
 = H-\mathcal R+2S+h_T\left(m(\mathrm{st}(a)-\mathrm{mainAsk})-a\log N\right).
$$
Indeed the prime sum at $y\le a$ is exactly $2\sum_{\mathcal P} A_p(y,\sigma)\log p$ by grouping prime powers. The lower cutoff on $w_\sigma$ kills $p^e\ge x_1$. Put $\bar w=f^{-1}\sum\log w_\sigma$ and $G=\log(g\,\mathrm{rootDisc}/(2\pi))$. By the definition of $\Omega$ and $\log(a!)\le a\log a-a+1+\log a$ from integral comparison,
$$
 \mathrm{st}(a)-\mathrm{mainAsk}\le a(\bar w+G)+1+\log a.
$$
The level satisfies $\log N\ge m(\bar w+G)-G-15\ell/2$. As $G\le23\ell$, the final term in parentheses times $h_T$ contributes at most $32fa\ell$.

Finally add $2\log q$ and the initial $200faX$. The latter, (7) and $32fa\ell$ together are at most $300fa\ell$ using $m b\le 2a/\sqrt x$, $x^{105}\le a$, $X\le\ell$. Equation (3) and $300\ell\le39\ell^{7/3}$ give (1).

## 7. Physical inclusion and quantifiers

At $p\in E'$ put $j_p=\lceil 2mfa/p\rceil$. Use integrality of $Y$ from the marked calculation. By (5), $E_p\le\Delta_p$, $u_p\ge3\Delta_p-G_p-1$ and $mK_\varnothing\le j_p$. Therefore
$$
 qB_\mu(YL_0+p^{j_p}L_0)\ \text{is integral}.
$$
More generally let $s_*=m|\Lambda|e$ with $e$ the local scalar allowance of M48 §4 and $h=\lceil mK_\varnothing+\Delta_p-G_p\rceil-u_p$. Then $0<h\le j_p$, and $s_*\le\Delta_p-1$ by the scalar bound of that calculation. The larger lattice $(p^{-s_*}YL_0\cap L_0)+p^hL_0$ has the same physical inclusion, since $s_*+E_p-G_p\le u_p$ and $mK_\varnothing+E_p-G_p-h\le u_p$. Outside $E'$ in $\mathcal P$ the ceiling in §1 and (5) give all of $L_0$. At remaining primes other than $N$ use the unit estimate in §4. At $N$ use (6) on the list after imposing the Fourier tests.

Now fix any list of scaled projected rows with preimages integral ramified. Group by translate. In each block impose the indicated conditions by changing the basis of the coefficient module, with the marked rectangular pullback from M48 or the direct level tests of §5. The resulting combinations are still ramified. Ramification is required only on the **combined** vector in the seesaw equality. The decomposition into two summands in a local lattice need not preserve it. For each permitted twist take its good datum and apply the seesaw equality to the combined vectors. The projected translates remain integral because $|\mathcal G|e_0(u')$ is an algebraic integer by the character formula for central idempotents and the group lifts are compact integral. All physical rows are therefore cleared by the same coefficient change, transposed if combinations are written as rows. Empty blocks, repetitions and dependent rows pose no restriction. The determinant valuations add over blocks. No new choice of the ordinary family, tags or scale is involved.

In the notation of Join, if $|t|C\le2.03 D\ell$ and the separate nonlevel determinant bill is $\le2.78|t|Ch_Ta$, then
$$
 2\delta\le4.06(2.78+120\ell x/k)DB/\ell^2<10^{-6}DB.
$$

## Exact boundary

With §9 the argument derives the single charged Schur jet estimate, the chain inequalities, marked transfer coefficients, charge comparison, rational scale, restriction costs, level index and source-to-row inclusions without invoking the corresponding packaged endpoint estimates. It retains the following inputs.

| Input | Needed content |
|---|---|
| Admissible datum and number fields | Split and inert place formulas, different and discriminant bounds, chosen characters with their weight and tame formulas, and the level prime window |
| Algebraic forms | Free level and normalized class integral, weak approximation, short-basis transference, maximal-level class bound, Schur and branching identities including the ordinary branching norm |
| Individual kernels | Pair action and lift equivariance, unramified spherical pairing identity, standard-data stability, reduction to theta products and their null-cone normal form, and the ordinary one-jet operator inequality |
| Level and supply | The paired translation identity on projected vacua, integral residue expansion, existence of the good data with their paired and joint identities, and the arithmetic seesaw identity |
| Separate marked calculation | Identification, integrality, determinant and scalar bounds for the actual ordered product |

The analytic work in the theta-product normal form and ordinary jet estimate, the global seesaw construction and the marked determinant calculation are not proved here. The bounds are deductions on this cut. Formal checking of the strengthened inequalities is separate.

## Reproducible finite controls

Running Gauge_checks.py checks signed coefficient extraction on 432 basis cases, 8,184 charge configurations, 1,632 rational coupling comparisons including zeroth terms, 2,204 mirabolic substitutions preserving the additive coefficient and 378 independent counts of the last-axis multiplicity. These are small algebraic controls. They do not test the geometric inputs or approximate the enormous admissible scales.

## 8. Optional alternative scale with ordinary price $1300 B/\ell^2$

The literal hybrid result (1) keeps its original meaning. For the unprescribed positive scale in a family existence theorem one can do better. Use **all served primes in $\mathcal P$** for the marked tests, including any served primes where the old unmarked test was cheap. The proof of (5) used only servedness, the range $p<x_1$ and the corresponding local hypotheses. The determinant estimate of M48 §4 likewise requires just those conditions, and its summation in §6 majorizes by a sum over all primes in the range. Thus enlarging the marked set leaves the same upper price $2.78 |t| C h_T a$. This option changes the scale and the list of primes charged. It need not obey a requirement to charge zero at every prime outside the original $E'\cup\{N\}$.

First replace $v$ in §§3–4 by $v'=a/(pm\ell)$. All comparisons remain valid. Indeed $\log v'\ge\ell+X-V-\log m-\log\ell\ge100X$, and
$$
 m\ell(a/x+x^{60})\le a,\qquad
 2d m\ell(a/x+x^{60})+d m\ell(ka/x_1+x^{60})\le3a .
$$
The second bound handles the zeroth term. For $p\le m$ use $m^3\ell(a/x_1+x^{60})\le a$. For $p>m$ the top credit still handles $a/x_1$. All polynomial errors and the $\delta_p$ allowance fit as before. Since $l+1\le4\ell$, the final error is at most
$$
 (4(l+1)+2)mf v'\le 18fa/p.
$$
This strengthens both exponents of (5), now on the enlarged marked set for the first inequality.

Define a new finite rational product $q'$ using the same exponents off $\mathcal P$ and
$$
 u'_p=
 \begin{cases}
 \lceil19fa/p-G_p\rceil & p\text{ served},\\
 \lceil mK_\varnothing+18fa/p-G_p\rceil & p\text{ unserved}.
 \end{cases}
$$
This is chosen before the local orientations. At every served prime the marked gauge after the scale costs at most $p^{-fa/p}$. The unmarked tail at cutoff $j_p$ costs at most this much too, since $mK_\varnothing\le j_p$. Thus $YL_0+p^{j_p}L_0$ suffices. For the larger source use $h'=\max(0,\lceil mK_\varnothing+18fa/p-G_p\rceil-u'_p)$, which is at most $j_p$ because $j_p$ is an integer. The scalar allowance satisfies $s_*\le fa/(m^3p)\le fa/p$. The physical proof then also applies to the enlarged source. At unserved primes all columns pass directly. The level tests and unit cases are unchanged.

For $p\in\mathcal P$, $1\le fa/p$, so
$$
 u'_p+G_p\le(22+2m\,1_{\rm short}(p))fa/p.
$$
This follows from the two unserved collision bounds in §1. The same harmonic estimate gives
$$
 \log q'+S\le 30fa V(1+V)+480fa\ell\le481fa\ell .
$$
The last inequality uses $\ell\ge V^6$. In §6 the source, jet, restriction and level-window excess cost at most $300fa\ell$ together. We obtain
$$
 \log\|\Theta_1(q'\,\mathrm{projectedPoincare}(s)\phi)\|^2
 \le H-\mathcal R+1262fa\ell
 \le H-\mathcal R+1300B/\ell^2-2\log d. \tag{8}
$$
Every basis selected after scaling has the same span and the same independence relations as before. Use the same $q'$ for the ordinary and local sides of any determinant argument employing (8). No saving on the scale can be inserted into a fixed family while retaining that family's old local tests without a new verification.

## 9. Deriving the charged Schur jet inequality from the null-cone property

Here is a further reduction of §4. It explains the exact three terms of $C_e$, including the asymmetric role of a singleton at the **second** end of an edge. Use the valuation ring in $\mathbb C_p$ for the auxiliary calculations, with $v(p)=1$. Return to the embedded valuation ring for the actual matrices of combinations. There is no descent of a frame matrix to the coefficient field in this argument.

### Single series input

Write $n=n_{j+1}$, $n_-=n_j$, $l=\lfloor\log_p Z\rfloor$. Use variables $X_{\tau b a}$ with $b$ a target label and $a$ a source label. Let $\varpi,\theta$ have valuations $\rho_p,\omega$ respectively. For every $0\le e\le l$ with $e$ odd or $p=d$, set $\tau'=\mathrm{placeOfInt}(-p^e)\tau$. The input on the series $\Theta$ is the following special case of IsIntegralOnNullCone. For linear forms $L_{\tau b a}$ in finitely many variables with integral coefficients, suppose
$$
 \sum_{\tau,b,a} L_{\tau b a}^{p^e} L_{\tau' b a}=0\pmod{(p,\theta)}
$$
for each such $e$ as a polynomial identity. Then $\Theta(\varpi L)$ has integral coefficients through total degree $Z$. Indeed each identity persists under every map to a characteristic-$p$ quotient killing $\theta$, as the definition requires. We use this property from the theta-product normal form, together with the integral reduction to these products.

Let $g_{\tau hb}$ be the nonnegative integer charge on label $b$ in a column of height $h$. Require that for every omitted pair of heights $(1,h')$ at an edge $\tau\to\tau'$, namely when $\tau\in U$ or $h'=1$ and $\tau'\in U$, one has $g_{\tau,1,b}+g_{\tau',h',b}>0$ for every $b$. For a target tableau $I'$ let $M_g$ be the sum of its box charges.

### Integral frames

Fix arbitrary integral entries $Y_{\tau a j'}$ with $j'$ a column-position index. Only the first $h$ positions are needed for a column of height $h$. These exist in the source since $n_j<h<n_{j+1}$ contributes zero by the spacing of $\kappa$. For each $(\tau,h)$ choose an integral square matrix $M_{\tau h}$ of size $h$ and write $V_{\tau h}=M_{\tau h}Y_\tau^t$ using those positions. We arrange
$$
 \sum_a V_{\tau h,ia}^{p^e} V_{\tau'h',i'a}=0 \pmod{(p,\theta)}
$$
except for the omitted pairs, while
$$
 \sum_{\tau,h}\kappa_\tau(h)v(\det M_{\tau h})
 \le\omega\sum_{e,\tau} C_e(\tau). \tag{9}
$$
Heights with no columns can be left out. A linear condition $L(u)\in cO$ on all rows $u$ of a matrix costs at most $v(c)$ in its determinant. Start with the identity, evaluate the functional on the current rows, isolate a least-valuation entry by integral invertible row operations, and multiply its row by $c$. All previous conditions persist. Coordinatewise divisibility on a whole row costs at most $hv(c)$.

At the edge put $Q=p^e$ and choose $\xi^Q=\theta$. We prescribe the following linear conditions, multiplying determinant costs by their column multiplicities throughout.

* For $h,h'>1$ make all source rows divisible by $\xi$ or all target rows divisible by $\theta$. Choose the cheaper side. The cost is at most $\omega\min(B_\tau/Q,B_{\tau'})$.
* For $h>1$ and $h'=1$ choose $z_a^Q=Y_{\tau'a1}$ in the valuation ring. On each source frame of height $h>1$ impose the one functional $\sum_a V_{\tau h,ia}z_a\in\xi O$ on all rows. Taking $Q$-th powers in characteristic $p$ and using that a target singleton frame is scalar proves the pairing identity. This costs at most $\omega u_\tau/Q$. The target singleton is included even if $\tau'\in U$.
* For $h=1$ discard the omitted pairs. If there are any remaining, either impose divisibility by $\xi$ on the source singleton or impose $\sum_a Y_{\tau a1}^Q V_{\tau'h',i'a}\in\theta O$ on each relevant target frame. The cheaper choice costs at most $\omega\min(t_\tau/Q,u_{\tau'}+t_{\tau'})$.

Every prescription is linear on the final rows of its own frame, independent of the choices of the other frames. This works even at a repeated vertex or a loop. Adding the costs proves (9).

### From the frames to the coefficients

For a polynomial $P$ let $\mathcal J_\Theta(P)=P(\partial)\Theta(0)$. A monomial of multi-index $\alpha$ contributes $\alpha![X^\alpha]\Theta$. In the Schur realization the polynomial for a tableau is the product over columns of the minors with row labels supplied by the tableau and the first $h$ column positions. Write it as $B_I$. The Schur coefficient law reads
$$
 B_{I'}(XY)=\sum_I S_{I'I}(X)B_I(Y)\prod_\tau \det(Y_\tau)^{\kappa_\tau(n_-)}.
$$
Here products of matrices are taken separately at each place. The common determinant factor accounts for height $n_-$, which occurs on the target and is omitted from the source tableau index. The coefficient required is $\mathcal J_\Theta(S_{I'I})$.

Introduce $T_{\tau h i b}$ indexed by the place, height, position $1\le i\le h$ and target label. Use the linear forms
$$
 L_{\tau b a}=\sum_{h,i}p^{g_{\tau hb}} V_{\tau h,ia} T_{\tau h i b}.
$$
The frame pairings kill every required coefficient after taking the $Q$-th power in characteristic $p$. For the omitted pairs at least one of the charges is positive, which kills their contribution as well. Hence $\Theta(\varpi L)$ has the stated integral coefficients. Apply to it the degree-$Z$ operator that is the product, over the target tableau columns, of the determinants of $(\partial/\partial T_{\tau h i b})_{b,i}$ with $b$ running over that column's labels. By the linear chain rule, evaluation at zero gives, up to harmless signs,
$$
 \varpi^Z p^{M_g}\prod_{\tau,h}(\det M_{\tau h})^{\kappa_\tau(h)}
       \mathcal J_\Theta(B_{I'}(XY)).
$$
In fact the derivative directions for a column are the rows of $V_{\tau h}$, so multilinearity extracts one frame determinant per column. On the other hand, expanding the operator into monomials uses integer coefficients and at most $fn\sum_{h<n}h\le fn^3$ variables. Each degree-$Z$ multi-index satisfies
$$
 v(\alpha!)\ge Z/(p-1)-fn^3(l+1)
$$
by the digit-sum formula for factorial valuation. This bounds the displayed evaluation from below in valuation. Divide out the three explicit factors, using (9), to get
$$
 v\big(\mathcal J_\Theta(B_{I'}(XY))\big)\ge J-M_g.
$$

This holds for every integral $Y$, though the frames depended on $Y$. The residue field is infinite, so the Gauss valuation of a finite polynomial is attained at an integral point, by reducing after division by a coefficient of minimal valuation. Finally the products of minors $B_I(Y)$ for the chosen standard basis have independent reductions by the integral Schur basis property over the residue field (Lib/GLn/SchurModule/SchurMatrix, linearIndependent_nablaBasis). Multiplication by the common determinant polynomial preserves independence since its reduction is nonzero. Divide by the coefficient of smallest valuation and reduce to see that the Gauss valuation of the expansion equals that minimum. Thus the same valuation bound holds on every coefficient $\mathcal J_\Theta(S_{I'I})$ in the Schur expansion. By the integral jet reduction it holds for the actual standard datum.

This proves the charged single Schur jet estimate used in §4. The remaining input here is the theta-product normal form and the reduction of standard jets to it, together with the integral Schur basis property and coefficient law. The frame construction and determinant estimate do not require the packaged jet inequality.
