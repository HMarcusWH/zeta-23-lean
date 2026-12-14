# Actual column classes from a lattice Gaussian

This note supplies the free classes, representative changes, short spanning vectors and number of classes used in Transfer. It is a paper proof for the standard positive definite hermitian spaces of the column construction. It does not concern indefinite spaces in other constructions. The source definitions are the Alpöge / Claude / Anthropic arithmetic, upstream lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0. Compare [MassBasic](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Lib/Adelic/Transference/MassBasic.lean#L81-L112), [ClassCountBound](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Core/ClassCountBound.lean#L15-L41), [ChosenPlaceLevels](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/ChosenPlaceLevels.lean#L48-L77) and [ColumnDefs](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Columns/ColumnDefs.lean#L47-L76). We use the two-matrix class encoding of that source. Fourier inversion and a Gaussian covering estimate give a direct proof with a smaller bound.

Let $E=\mathbf Q(\sqrt{-d},\zeta_{N_1})$, $[E:\mathbf Q]=2f$, $c=N_1d$, $\mathcal O=\mathcal O_E$, and $n\ge1$ the rank. Use $A^*$ for conjugate transpose. Let $z$ be a finite adelic unitary matrix, $z^*z=I$, and write
$$
 \Lambda_z=E^n\cap z\widehat{\mathcal O}^{\,n},\qquad R=6cfn.
$$
We will find $Y\in\mathrm{GL}_n(E)$ with columns in $\Lambda_z$ having **trace norm** at most $R$, and bound the number of maximal compact classes by $(1+2R^3)^{4fn^2}$. These bounds fit the source estimates with $6c(fn)^2$.

## 1. Dual lattice and separation

The scalar trace dual $\mathcal O^\vee$ satisfies $c\mathcal O^\vee\subset\mathcal O$. Indeed $E\subset F=\mathbf Q(\zeta_c)$. For the quadratic generator use the Gauss sum $\gamma=\sum_{a\bmod d}\chi_d(a)\zeta_d^a$. Its conjugate is $-\gamma$ since $d\equiv3\bmod4$, and $\gamma\bar\gamma=d$ by writing $a=tb$ in the double sum and summing $b\ne0$ first. Thus $\gamma^2=-d$. Now take $u\in\mathcal O^\vee$. The numbers $\operatorname{Tr}_{F/\mathbf Q}(u\zeta_c^j)$ are integers, since $\operatorname{Tr}_{F/E}(\zeta_c^j)\in\mathcal O$. Sum against $\zeta_c^{-j}$ for $0\le j<c$. Only the identity embedding of $F$ survives, giving $cu$ as an algebraic integer.

This also gives $1\le\operatorname{rootDisc}(E)\le c$. Indeed the absolute discriminant is the index $[\mathcal O^\vee:\mathcal O]$ by the trace matrix on an integral basis, and $\mathcal O^\vee\subset c^{-1}\mathcal O$ gives the bound $c^{2f}$ for this index.

Equip the real space $E^n\otimes_\mathbf Q\mathbf R$ with inner product $\operatorname{Tr}_{E/\mathbf Q}(x^*y)$ extended bilinearly. Each conjugate coordinate has absolute value at most the resulting norm. The lattice $\Lambda_z$ is full, since it lies between $a\mathcal O^n$ and $a^{-1}\mathcal O^n$ for some nonzero integer $a$. Its completions are $z\widehat{\mathcal O}^{\,n}$ by the Chinese remainder theorem on the finite quotient between these two bounds. It is therefore hermitian self-dual. This can be seen locally by applying $z^{-1}$ and using self-duality of the standard integral coordinates, then intersecting back with $E^n$.

A vector $y$ in the Euclidean dual of $\Lambda_z$ belongs to $E^n$, by solving the system of its integral pairings on a rational basis with nonsingular rational Gram matrix. Since $\Lambda_z$ is closed under $\mathcal O$, one has $x^*y\in\mathcal O^\vee$ for every $x\in\Lambda_z$. Thus $cy\in\Lambda_z$ by hermitian self-duality. For nonzero $y$, $\|cy\|^2$ is a positive integer. The dual minimum is at least $1/c$.

## 2. A covering bound

Put $r=2fn$, $s=c\sqrt r$. For any lattice $\Lambda$ as in §1 consider
$$
 G_s(t)=\sum_{x\in\Lambda}\exp(-\pi\|t-x\|^2/s^2)
 =\frac{s^r}{\operatorname{vol}(\mathbf R^r/\Lambda)}
   \sum_{u\in\Lambda^\vee}\exp(-\pi s^2\|u\|^2)\exp(2\pi i\langle u,t\rangle).
$$
For the equality integrate the periodization against each character over a fundamental domain, then translate out to the whole space. The one-variable transform of $\exp(-\pi x^2)$ follows by differentiation under the integral and integration by parts, with value 1 at zero from the squared integral in polar coordinates. The two series converge absolutely, locally uniformly by lattice packing, so Fourier uniqueness gives the displayed identity.

The number of dual vectors with $j/c\le\|u\|<(j+1)/c$ is at most $(2j+3)^r$ by packing open balls of radius $1/(2c)$. The entire nonconstant absolute coefficient sum, after removing the prefactor, is at most
$$
 \sum_{j\ge1}(2j+3)^r e^{-\pi r j^2}
 \le\sum_{j\ge1}(5e^{-\pi})^{rj}<1/10.
$$
Use $2j+3\le5^j$, $5e^{-\pi}<1/4$ and $r\ge2$. The same holds at $\sqrt2s$. If all lattice points were farther than $s\sqrt r$ from $t$, each summand would give
$$
 G_s(t)\le e^{-\pi r/2}G_{\sqrt2s}(t).
$$
This contradicts $9/10>(11/10)2^{r/2}e^{-\pi r/2}$. Thus the covering radius is at most $cr$.

Vectors of length at most $3cr$ span the real space. Otherwise choose a vector of length $2cr$ orthogonal to their span. Its nearest lattice point has length at most $3cr$ and distance at most $cr$, impossible. The $E$-span of these short vectors is then $E^n$, giving the required $Y$. For $n=1$, $z=1$ the covering estimate also lets us represent any finite adele modulo $\widehat{\mathcal O}$ by an element of $E$ of norm at most $2cf$. First choose any representative by clearing denominators and applying the Chinese remainder theorem, then subtract an element of $\mathcal O$.

## 3. Counting classes

Put $A=z^{-1}Y$. Apply the scalar approximation of §2 entrywise to $A^{-1}$ to obtain $X\in M_n(E)$ congruent to it modulo integral finite matrices, with each conjugate entry bounded by $2cf$. Record
$$
 G=Y^*Y,\qquad J=GX.
$$
Both are integral over $\mathcal O$ since $G=A^*A$ at finite places and $AX$ is integral. Entries of $G$ have absolute values at most $R^2$ by Cauchy–Schwarz. Those of $J$ have absolute values at most $nR^2(2cf)\le R^3$.

Equal records recover the same $X$. For two such records, $Y_1Y_2^{-1}$ is rational unitary, and $A_1 A_2^{-1}$ is integral by replacing $A_2^{-1}$ with $X$ modulo integral entries. Interchange the indices to get its inverse integral. As $A_1 A_2^{-1}=z_1^{-1}Y_1Y_2^{-1}z_2$, the two representatives are in the same class. Distinct algebraic integers differ by at least 1 in the maximum over complex embeddings, by the field norm. Packing radius-$1/2$ balls for this norm in real dimension $2f$ bounds the count of records by $(1+2R^3)^{4fn^2}$ as claimed. At any level containing the principal congruence of an integer $M>0$ the additional factor is at most $M^{2fn^2}$ by counting matrices modulo $M$. For the column stages $M=g_0g_1N$ suffices by the level congruences. These bounds fit Gauge §6 directly.

## 4. Freeness and representative changes

The chosen level is contained in the integral maximal compact and is the identity modulo a chosen place over an odd split prime $g_i$ unramified in $E$. The stage levels are contained in it. The rational stabilizer of any class preserves $\Lambda_z$ and the positive definite trace metric. It is finite, since each basis vector has finitely many possible images. At a chosen place conjugate it into the group of matrices congruent to the identity. This local group has no nontrivial torsion. For a matrix $I+T$, with the minimum valuation of the entries of $T$ equal to $a\ge1$, taking a power prime to $g_i$ leaves this minimum unchanged in the difference from $I$. Taking the $g_i$-th power raises it by exactly one, by the binomial expansion and $g_i>2$. Thus the stabilizer is trivial. The free class evaluation and class integral used in Gauge follow by extending values by rational equivariance and right level invariance and assigning volume one to a level coset in the normalized integral.

For the simultaneous finite-place changes of representatives the rational unitary group is dense in any finite product of its rational-prime local groups. For each desired local unitary matrix first perturb by a scalar $(1+t\sqrt{-d})/(1-t\sqrt{-d})$, with $t$ arbitrarily small in $\mathbf Q_p$, so that $I+U$ is invertible. This excludes finitely many scalar roots in each field component. The Cayley map $U\mapsto(I-U)(I+U)^{-1}$ takes these matrices to skew-hermitian matrices and is inverted by the same formula where defined. Skew-hermitian matrices form a rational vector space, in which simultaneous approximation follows coordinatewise from the Chinese remainder theorem after clearing denominators. Invert back in the open locus to obtain the desired rational unitary multiplier. In particular the open conditions on the representative $z$ in Transfer §4 and on the chosen integral marked chart are available.

These arguments use the actual standard definite spaces, the stated rank, field and congruence data, basic lattice and Fourier facts, and the classical number field operations above. They replace the four corresponding sources of input on this branch. Other uses of general transference, reduction theory or class formulas elsewhere in the construction require separate checks.
