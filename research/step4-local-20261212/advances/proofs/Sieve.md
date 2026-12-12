# A direct lattice sieve for the projected-row argument

**S3 · B024.01–03 · the global estimate on the actual scales**

This proves a version of [GlobalSieve](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/GlobalSieve.lean) with an elementary packing estimate and room for correlated coefficients. The kernel assumptions are stated in §2. For the unweighted application they are the [local system requirements](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/EichlerFlag.lean#L89-L102) of the attributed compact source. I use neither its global sieve nor its sublattice discriminant theorem. The estimates are uniform over a finite alphabet and the set of places. This uniformity permits the order of limits required by Orbital §4.1.

## 1. Counting in a product of complex disks

Keep the CM notation of Mass. Use one embedding from each complex pair. Let $T$ be a finite set of finite places of $E$, $\mathcal O_T$ the ring of $T$-integers, $I(y)=\prod_{w\in T}|y|_w^{-1}$ and $D(y)$ the absolute norm of the denominator ideal $\mathfrak d_y$ for $0\ne y\in\mathcal O_T$. The product formula implies $\sqrt{I(y)}\le\prod_v|y_v|$. For $a\ge0$ put $\ell_a(t)=t^a\min(1,t)^6$. For positive $R_v$ the bound is
$$
 \sum_{0\ne y\in\mathcal O_T}
 \frac{I(y)^{a/2}}{D(y)^6}
 \prod_v\ell_a(R_v/|y_v|)
 \ \le\ 75^f \prod_v R_v^a\max(1,R_v)^2. \tag{1}
$$
This has no field discriminant on the right.

**Proof.** Cancel the power $a$ by the product formula. Fix a denominator ideal $\mathfrak d$ of norm $D$. Distinct points of $\mathfrak d^{-1}$ in a polydisk of radii $B_v\ge1$ have differences $z$ with $\prod|z_v|\ge D^{-1/2}$ by integrality of $(z)\mathfrak d$. After rescaling to unit disks they are separated in the maximum complex norm by at least $\delta=(D^{-1/2}/\prod B_v)^{1/f}$. Disjoint open polydisks of radius $\delta/2$ lie in a concentric one of radius $1+\delta/2$. This gives at most $9^f D\prod B_v^2$ points. Split each coordinate into its central disk of radius $B_v=\max(1,R_v)$ and shells ending at $2^j B_v$ for $j\ge1$. The sum of the relative factors in one coordinate is at most
$$
 1+\sum_{j\ge1}2^{2j-6(j-1)}=1+64/15 .
$$
Summing over all nonzero ideals, the final constant per complex place is bounded by $9(1+64/15)(5/4)^2<75$ since $\zeta_E(5)\le\zeta(5)^{2f}$ and $\zeta(5)\le5/4$. Counting each denominator in the larger inverse ideal is harmless. This proves (1).

## 2. Kernel theorem and the common entry

Use $n=\varrho+1$, $k\ge 512000 n^9$, $f\ge k$, $b\ge1000$, $n\le b$, $d_E\le b$, $g\ge1$, $1\le|\kappa_v|\le b^{23}$, $1<N\le b^{60n}$. Put
$$
 s_{vi}=|\kappa_v|^{2(\varrho-i)}/N,\quad
 c_i=(2/d_E)^f\prod_v s_{vi}^{-2},\quad
 R_v=|\kappa_v|^{2\varrho+1}/(gN),\quad K=k-n^7 .
$$
Fix an imaginary generator $\varpi$ of the absolute different, $|\kappa_v|=g|\varpi_v|/(2\pi)$. Take $T$ large enough that $g^{-1}\in\mathcal O_T$ and the finite nonempty alphabet $A$ consists of $T$-units. Embed an entry $t$ at position $i$ as $((s_{vi}t_v)_v,(t_w)_{w\in T})$. Entries beyond a prefix are padded by the embedded 1's.

Use the product of the real-place and finite systems. Its forms $J_i$ on pairs of padded sequences have the following properties. These spell out the inputs sufficient below. All pairings may be complex.

* At depth $n$, on any finite family with the same last entry the matrix is positive semidefinite and the kernel is continuous on units. At depth zero $|J_0|\le E_0$.
* Integrating the two inputs of $J_{i+1}$ at a common entry $z$ in position $i$ gives $J_i$, for $0\le i<n$. Each integrand is integrable. The integration uses Lebesgue measure on $\mathbb C^f$ and local additive measures at $T$ giving integral rings volume one. Use the specified measurable unit substitution off the unit locus. Its choice on this null set does not affect the integral.
* The Fourier transform of this common-entry integrand at a frequency $\xi$ invertible in every factor has modulus at most $\beta(\xi)\Lambda_i(p)\Lambda_i(q)$. When $i<n-1$ and the two entries in position $i$ differ, the absolute value of $J_{i+1}$ is bounded by $\beta(\xi)\Lambda_{i+1}(p)\Lambda_{i+1}(q)$ at the difference of the corresponding inverses, with inverses multiplied by $g^{-1}$ at finite places.

The product conditions follow by Fubini, the Schur product theorem for positive matrices, and multiplication of bounds. With $\Theta=\mathrm{bandConst}$, write $\xi=((C_v y_v)_v,(y_w)_{w\in T})$ for $y\in\mathcal O_T\setminus\{0\}$. The actual frequency bound needed is
$$
 \beta(\xi)=\Theta^f b^{2001n^9 f}
   I(y)^{K/2}D(y)^{-6}\prod_v\ell_K(1/|C_v y_v|).
$$
For each prefix $p$ of length $i$ put $y_j=\prod_{a\le j}p_a$. Its head weight is zero unless every $y_j$ is integral at $T$. Otherwise
$$
 \Lambda_i(p)=\prod_{j<i} I(y_j)^{n^6/2}
 \prod_{v,j<i}\ell_{n^6}\left(1/\left|y_{j,v}\prod_{a\le j}s_{va}\right|\right).
$$
These are exactly the weights from BesselSystem.HasBandLimits, finHeadWeight and frequencyGain. Let $d_\infty$ be the Bessel degree. Assume
$$
 d_\infty\Theta^f \prod_v R_v^K\le b^{-7kf}. \tag{2}
$$
See Mass §3 for the stronger estimate on the proposed rebase.

**Theorem.** For $U\subseteq A$, and any positive semidefinite matrices $W_a$ on the alphabet with diagonal at most one,
$$
\begin{aligned}
 &\sum_{t\in U}\sum_{p,q\in A^{n-1}} J_n((p,t),(q,t))\prod_{a<n-1}W_a(p_a,q_a)\\
 &\qquad\le\left(\prod_{i<n}c_i\right)
 \left(E_0+d_\infty^{-1}b^{-6.99kf}\right). \tag{3}
\end{aligned}
$$
All entries in the formula are embedded as above. The left side is real and nonnegative. Taking every matrix to be all ones gives the required global sieve with its literal main term. For application $E_0=e(1+b^{-10})^f/d_\infty$ where $e$ is the finite system's bottom bound. The product weighting also permits a separate mask at each pivot by taking rank-one matrices.

## 3. Uniform control of the two error terms

A nonzero dual frequency indexed by $y$ at pivot $i$ has $|C_v|=2\pi/(|\varpi_v|s_{vi})$, so $|C_v|^{-1}=|\kappa_v|s_{vi}/g\le R_v$. For unequal rational entries $a,a'$ use $y=(a^{-1}-{a'}^{-1})/g$ and $C_v=g/s_{vi}$. Then $|C_v|^{-1}\le R_v$ as well. This latter use needs only one summand of (1). Since $R_v\le b^{46n}$, the sum of frequency bounds in the first case, and each individual bound in the second case, are at most
$$
 \epsilon=d_\infty^{-1} b^{f(-7k+2001n^9+92n+1)} . \tag{4}
$$
For the head bound use the injective transformation from entries to successive products. On its support all those products are globally integral, so $D(y_j)=1$. Extending the sums to independent integral variables and using (1) with inverse scales at most $N^n$ gives
$$
 \sum_{p\in A^i}\Lambda_i(p)\le
   [75^f N^{nf(n^6+2)}]^i
   \le b^{181 n^9 f}.
$$
Indeed $i\le n$ and $n+60n^3(n^6+2)\le181n^9$. Each $s_{vi}\le b^{46n}$. Therefore
$$
 \left(\sum_{p\in A^i}\Lambda_i(p)\right)^2
 \le \Gamma\prod_{a<i}c_a,\qquad \Gamma=b^{455n^9 f},
 \tag{5}
$$
since the reciprocal of the scale product is at most $b^{93n^2 f}$. No alphabet cardinality occurs.

## 4. Proof of the one-sided summation

Write $F_i(z)$ for the sum over two prefixes of length $i$ of the common-entry kernel $J_{i+1}$ with the entry $z$ in position $i$, weighted by the product of the first $i$ matrices. This is nonnegative. At top depth this is the Schur product theorem. Descending, the corresponding positive matrix at the next depth can be integrated with a common tail entry. Its quadratic forms remain nonnegative. Fatou applied successively to those nonnegative quadratic forms also gives lower semicontinuity at the rational sample points. For a varying unit entry, continuity at top holds for each fixed collection of the integrated tail entries in the full-measure unit locus. This proves the claimed lower semicontinuity without a dominating function for the varying entry.

The diagonal image of $\mathcal O_T$ in $\mathbb C^f\times\prod_{w\in T}E_w$ has covolume $(d_E/2)^f$. Indeed one reduces the finite coordinates to integral rings by the Chinese remainder theorem with denominators, and then uses an ordinary fundamental parallelotope for $\mathcal O_E$ in the complex embeddings. Scaling the complex coordinates by $s_{vi}$ gives inverse covolume $c_i$. For the pairing use $\mathrm{wave}(z)=\exp(z-\bar z)$ at infinity and $\psi_f(-z/\varpi)$ on the finite side, with the finite character normalized as in Setup. The annihilator is indexed by $y\in\mathcal O_T$ with coordinates $((2\pi i y_v/(\varpi_v s_{vi}))_v,(y_w)_{w\in T})$. To see exhaustiveness, extend a character trivially outside $T$. The extension kills the diagonal field after choosing the components off $T$ if and only if it annihilates the projected lattice. More explicitly the full additive adeles are the sum of the diagonal field and the subgroup with coordinates integral off $T$, by approximation. A character on that subgroup trivial on its intersection with the field extends by 1 on the field. The standard additive adele duality identifies its parameter with a field element. The conductor after division by the different generator is the integral ring, forcing that element to be integral outside $T$. Undoing the real scaling gives the stated list.

Periodize $F_i$ over this lattice. The periodization is integrable on the compact quotient. Its Fourier coefficients are $c_i$ times the common-entry transforms. The nonconstant coefficients have absolutely summable moduli by (4), (5) and $|W_a|\le1$. The Fourier series hence defines a continuous representative by uniqueness for integrable functions on compact abelian groups. A finite partial sum of translates is bounded by the representative almost everywhere. At the origin, for any finite list of unit sample points, lower semicontinuity of that partial sum and continuity of the representative give the same inequality, by approaching through the full-measure set. The zero term of the Fourier series is the preceding kernel sum multiplied by $c_i$.

Inductively claim that the sum of $F_i$ over a subset of the alphabet embedded at $i$ is at most
$$
 \left(\prod_{a\le i}c_a\right)(E_0+(2i+1)\Gamma\epsilon).
$$
At $i=0$ the zero frequency is bounded by $c_0 E_0$ and all others together cost at most $c_0\Gamma\epsilon$. At $i>0$ the nonzero frequencies cost at most $\Gamma\epsilon\prod_{a\le i}c_a$ by (5). In the zero term separate the equal and unequal entries at $i-1$. The unequal terms together cost at most another $\Gamma\epsilon\prod_{a\le i}c_a$ by (4) and (5) at length $i$. For the equal terms $W_{i-1}(t,t)\le1$ multiplies a nonnegative preceding sum for each $t$. Drop that factor and use the induction bound at $i-1$ on the whole alphabet. This proves the claim.

Finally $(2n-1)\Gamma\epsilon\le d_\infty^{-1} b^{-6.99kf}$ because $2n-1\le b^2$, $2456n^9+92n+3\le0.01k$. This proves (3). For $k,f$ here $6.99kf\ge6kf+10$. With coefficient 12 in (2) the same calculation allows **11.99** in place of 6.99.

## 5. What the argument removes

For the unweighted application this establishes the global summation and its sharp main coefficient given the real and finite kernel systems. Replacing the sum by an absolute sum of orbital entries would invalidate the positivity step. The finite packet and limiting procedures still need the exact local systems, their bottom values, and the original frame and coset identities. This chapter does not assert that every positive kernel meets the Fourier or off-diagonal bounds. The source's lower local inputs and the reference normalizations in Mass remain explicit.
