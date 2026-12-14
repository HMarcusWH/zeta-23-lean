# I19 to S34 · Which representations need attachment?

12 December 2026 · Paper proof and source audit for [PR #333, d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic). In paths below N means Zeta23Arithmetic/New and L means Zeta23Arithmetic/Lib. The arithmetic source credits Alpöge / Claude / Anthropic, via lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207.

**Result.** For the actual column family one first test lattice and one cocycle suffice for each fixed integral family, simultaneously for every block, modulus and place. There is an exact formula for the total block loss as a difference of two sums of truncated elementary divisors. This gives a second test for the loss, independent of the long-gap argument. The rational crystalline frames of the three local extensions follow from the constituent comparison, including the filtered decomposition at every Frobenius iterate. Only the constituents require automorphic attachment. There is an explicit obstruction to replacing the integral comparison by equivariant integral splitting.

The final sections track the common twist and the tested Hecke projection. Deep lower inputs are identified in §8. The argument is relative to those inputs. It does not certify the imported arithmetic library.

## 1. One fixed lattice replaces all the source graphs

Write $G=G_E$ and $O$ for a sufficiently large finite coefficient DVR at $p$, with fraction field $K$, uniformizer $\pi$, $e_O=v_\pi(p)$, and $R_N=O/\pi^N$, $N=e_O m$. Work with a **fixed** finite list $u_x$ of integral forms of the attached representations used in N/Selmer/RibetElement, including the distinguished column chosen there. Let $T$ be a block, with action $\rho$. Write
\[
 A_0=\prod_x\operatorname{End}_O(U_x),\qquad
 b(g)=(u_x(g)-1)_x,\qquad
 D_0=\operatorname{span}_O\{b(g):g\in G\}\subset A_0.
\]
Use **left multiplication** by $u(g)$ on $A_0$. Then $b(gh)=b(g)+g b(h)$. Thus $D_0$ is stable and finite free. It has the subspace topology since a continuous injection from a compact module into a Hausdorff one is an embedding. In particular $b$ is continuous as a $D_0$-valued map.

There is a canonical isomorphism
\[
 \operatorname{Hom}_{O[G]}(D_0,T/\pi^N T)
 \ \xrightarrow{\ F\mapsto F b\ }\
 \mathrm{obeyingCocycles}(u,\rho,p^m).                         \tag{1}
\]
Indeed the defining relations on the right in N/Selmer/BlocksAndCocycles, lines 24–28, are all finite scalar relations among the $b(g)$. They give the unique linear map $F$, and the cocycle identity gives $F(g b(h))=\rho(g)F(b(h))$. The converse follows by substitution. In particular even the functions initially allowed to be discontinuous in that definition are continuous. In (1) one reduces $D_0$ itself modulo $\pi^N$. Its image in $A_0/\pi^N A_0$ can be smaller.

**Rational splitting on the actual family.** The trace nondegeneracy in IsColumn implies semisimplicity over $K$. In the finite-dimensional image algebra spanned by the $u_x(g)$ for a single $x$, a radical element $a$ satisfies $\operatorname{tr}(a u_x(g))=0$ for every $g$ since the radical is a nilpotent ideal. After extending coefficients the trace condition on the attached representation forces $a=0$. Thus the algebra is semisimple. The left module $A_{0,K}$ is a direct sum of copies of the $U_{x,K}$. Choose a $G$-linear retraction $r:A_{0,K}\to D_{0,K}$ and set $d=r(1)$. Then
\[
                       b(g)=g d-d.                              \tag{2}
\]
This choice precedes the local tests. It uses no integral semisimplicity. Equation (2) puts $b|_{G_v}$ in $Z_f(D_0)$ for every $v\mid p$ by the witness $1\otimes d$. If $d$ can be chosen in $\pi^{-s}D_0$, every $\pi^s F b$ is the reduction of an integral coboundary, by lifting $F(\pi^s d)$ arbitrarily into $T$. The least such $s$ can be used.

Here and below $Z_f(V)$ means the integral **cocycles** $a$ for which $1\otimes a(g)=g y-y$ in $B_{\rm cris}\otimes_{\mathbb Z_p}V$ for all $g$ in the decomposition group. This agrees with L/PadicHodge/Crystalline/Defs. It is stronger than asking for a splitting on an unspecified open subgroup.

There is also a local proof when only potential crystallinity of $A_0$ is available. If $1\in D_{0,K}$ take $d=1$. Otherwise $D_{0,K}+K1$ is a subrepresentation with trivial quotient $K$. On an open normal subgroup making $A_0$ crystalline, this subrepresentation is crystalline by stability under subobjects. Its fixed periods span, hence lift $1$ in the trivial quotient over the period ring. To see the last step, work over $\mathbb Q_p$ with a basis of $K$. The images of fixed generators have entries in the fixed field of $B_{\rm cris}$ and have full rank after scalar extension, hence already over that field. Average a fixed lift over the finite quotient of the decomposition group. Subtract the resulting invariant lift from $1$. This gives the required witness in $B_{\rm cris}\otimes D_0$ for the whole decomposition group, with no rational $G$-splitting asserted in this variant.

## 2. Exact simultaneous loss and a sharp failure of integral splitting

Set $W=\operatorname{Hom}_O(D_0,T)$, with the usual conjugation action. Define two finite row modules in $W^\vee$.

* $A$ is generated by the coordinates of $gF-F$ as $g$ runs over $G$.
* $B$ is generated by the coordinates of $\sum_g q_g F(b(g))$, with $v\mid p$ and $(q_g)_{g\in G_v}$ ranging over all finitely supported matrix relations annihilating $Z_f(T|_{G_v})$.

Both admit finite sets of generating rows since $O$ is Noetherian. There is no proposed degree cutoff for finding those rows. Use the same letters for matrices of generators. By (1), the admissible source is $\ker A$ modulo $\pi^N$, meaning the kernel **taken after reduction**. By N/Selmer/DeterminantBound, lines 43–68, the part satisfying all required local relations is the kernel of the stacked matrix $C=\binom AB$ after reduction. Over $K$ these two kernels agree by (2). In detail an integral equivariant $F$ sends $b$ to a rational coboundary with integral values, hence to $Z_f$ everywhere, and any $K$-linear equivariant $F$ can have denominators cleared.

Let $a_1\le\cdots\le a_q$ and $c_1\le\cdots\le c_q$ be the valuations of the nonzero Smith entries of $A$ and $C$, respectively. Then
\[
 \boxed{\quad\mathrm{blockLoss}(T,u,m)
 =\sum_{i=1}^{q}\big(\min(N,a_i)-\min(N,c_i)\big).\quad}          \tag{3}
\]
For either matrix the length of the kernel over $R_N$ is $N(\operatorname{rank}W-q)$ plus the sum of the truncated valuations. Subtract. The quotient by the rows of $A$ surjects onto the quotient by the rows of $C$. Its torsion surjects onto the target torsion because the row modules have the same saturation. Comparing dimensions of successive $\pi$-layers of these torsion modules gives $c_i\le a_i$ termwise. Thus (3) increases weakly, stabilizing at $\sum_i(a_i-c_i)$. Equivalently the stable value is the length of the row module of $C$ modulo that of $A$. For $q=0$ use zero.

In fact the defect module at precision $N$ is dual over $R_N$ to the quotient of the two row images inside $W^\vee/\pi^N$. This follows from the perfect evaluation pairing over $R_N$ and double annihilation, checked in Smith bases. It is killed by $\pi^s$ from §1, and is a quotient of
\[
 \frac{(W/\pi^N)^G}{\operatorname{im}(W^G)}
       \simeq H^1_{\rm cont}(G,W)[\pi^N].                       \tag{4}
\]
The connecting cocycle of $\bar F$ is $(gF-F)/\pi^N$ for a linear lift. Conversely a cocycle killed in cohomology by $\pi^N$ yields such a lift by writing its multiple as a coboundary. This proves (4) directly. In particular
\[
 \mathrm{blockLoss}\le \sum_{i=1}^q \min(N,a_i,s).
\]
Indeed the source of the quotient in (4) has elementary lengths $\min(N,a_i)$, and the quotient factors through reduction by $\pi^s$. These bounds count **all** places over $p$ together. For the normalized length divide by $e_O$. They can be used in a minimum with the source estimate. No uniform bound on the needed elementary divisors is inferred here. Changing the family with $m$ need not preserve monotonicity across families.

For completeness the relations in $B$ detect actual reductions of $Z_f$ in this setting. The module $Z_f\subset\operatorname{Map}(G_v,T)$ is saturated by division of a period witness by $\pi$, and is finite free by the local rank theorem. The coordinate evaluations therefore separate $Z_f/\pi$ and a finite selection is a basis of its dual modulo $\pi$. The same coordinates form a basis of the integral dual by Nakayama. Express every other evaluation in this basis. The resulting relations can each be put in one row of a matrix relation as in L/General/Algebra/FittingDuality. Consequently every function obeying the relations modulo $\pi^N$ is obtained by lifting its selected coordinates and evaluating an element of $Z_f$. This also covers rank zero. Formula (3) itself only needs the relation definition.

**Example with crystalline constituents.** Let $p$ be odd, $G=G_{\mathbb Q_p}$, $O=\mathbb Z_p$, $u=1\oplus\chi^{1-p}$ and $T=1$, with $\chi$ cyclotomic. Then $D_0=p O E_{22}$ since the cyclotomic image of inertia contains $1+p$ and $(1+p)^{1-p}-1$ has valuation one. The inertia assertion follows, for example, by total ramification of the cyclotomic tower from the Eisenstein polynomials $\Phi_{p^j}(1+X)$. In the indicated basis the cocycle is $(\chi^{1-p}-1)/p$. At every $m\ge1$ mapping the basis to $p^{m-1}$ gives an equivariant map modulo $p^m$ and produces a cocycle nonzero on inertia. For trivial coefficients the finite local cocycles have rank one by the crystalline rank formula. They contain the unramified $\mathbb Z_p$-valued cocycle sending arithmetic Frobenius to one. Indeed solve $(\varphi-1)y=1$ in $W(\overline{\mathbb F}_p)$ by successive Artin–Schreier lifting modulo powers of $p$ and use this unramified period in $B_{\rm cris}$, extending from powers of Frobenius by continuity. Thus every finite local cocycle vanishes on inertia. One evaluation there witnesses failure of a relation. Here $a_1=1,c_1=0$ and the defect is exactly one for every $m\ge1$. This is a local model, with no claim that it realizes the full apt global data. It rules out a zero-loss argument from crystallinity or trace semisimplicity alone.


## 3. From eigenforms to the common local class

Fix $(p,\iota)$ with $\iota:\mathbb C\simeq\overline{\mathbb Q}_p$, an apt tuple of row rank $r$ and rank difference $t$, and a finite patching level as in N/Selmer/BaseLevelOfLabel. The following lower comparisons are used explicitly.

1. For the standard unitary eigenforms use spherical attachment, the product-label local comparison and the algebraic Hecke character comparison. The first includes existence, trace nondegeneracy and the good-place assertion for **every** attached representation. The second includes potential crystallinity and the weight jumps above $p$, finite inertia elsewhere and the labelled annihilators. Use conjugate self-duality to transport to conjugate places. See L/GaloisRep/Main/AttachedDefs, SphericalAllRanks and L/GaloisRep/LocalGlobal/LabelCompatibility. The property Attached alone records continuity, trace nondegeneracy, openness and Frobenius approximation. It does not contain the bad-place comparison.
2. Use the actual parahoric and eigenform identifications of N/Selmer/RowsExist and BaseLevelOfLabel. A good eigensystem on $W_m$ has a nonzero component under some good tuple idempotent. Nonvanishing of that component forces each local factor to act nontrivially. Its chosen-place type gives the product label there. On the enlarged level the extra trivial block contributes $(X-1)^t$ before normalizing the column, with the other factor chosen so that the resulting normalized labels are
\[
           \operatorname{twistedLabel}_i(c)(X)\,(X-1)^t.
\]
At the new twist primes the two characters in the parahoric type give roots $1,\psi(s)$ after normalization. The inertia action is finite there since these primes avoid $p$. Semisimplicity of a finite-order operator in characteristic zero gives $(u_x(s)-1)(u_x(s)-\psi(s))=0$, including when the two roots coincide. The label argument requires the actual parahoric types.
3. For the row attached to the untwisted eigensystem use the inverse avatar normalization of N/Selmer/RowsExist, lines 37–68. If $J$ denotes the untwisted jumps its new jumps at $\sigma$ are
\[
 J_\sigma-\left((r-t)/2-\operatorname{cmSign}(\sigma)
                    \operatorname{weight}(\operatorname{mk}\sigma)\right).
\]
Here $r,t$ are odd. Use the actual weight calculation IsRowType of that source. The column normalization is chiOneInv, distinct from the varying finite-order character $\psi$. At a chosen place it scales roots by its own character. The good-place Hodge shift is additive since tensoring by a character shifts all graded lines by its jump.

One reduction of the first input is useful. Suppose a rank $n$ system has two attached, normalized odd-rank lifts with auxiliary sums of characters $C_0,C_1$ whose constituents are pairwise disjoint across the two lists. Use the two unramified theta identities of L/GaloisRep/Main/SphericalAllRanks. Taking the trace coefficient and passing along the common Frobenius filter gives
\[
              \rho_0\oplus C_1\simeq \rho_1\oplus C_0
\]
by semisimplicity and character independence. Each constituent of $C_i$ must occur with its full multiplicity in $\rho_i$. Cancellation leaves the same honest representation in both, of rank $n$. Cancelling the monic auxiliary factor preserves the approximation bound on coefficients over a nonarchimedean field by multiplicativity of the Gauss norm. Good-place comparison and jumps descend to the summand, with multiplicities subtracted. If $P R_i$ kills the good-place operator for both $i$ and $(R_0,R_1)=1$ there, Bézout gives $P$ as an annihilator. This reduces general spherical attachment to the odd-rank comparison, the two lift identities and separation of the two strings. It does not supply the odd-rank theorem.

**Rows before twists.** The unramified theta identity at the split good places gives the trace after normalization by comparing the linear term in the reciprocal polynomial. The linear coefficient of a product of constant-one factors is the sum of those coefficients. Frobenius approximation, avatar compatibility and uniqueness of limits along the common filter at each $g$ then give, for every lift of that eigensystem,
\[
 \operatorname{tr}u_x(g)=\psi(g)\operatorname{tr}R_x(g)
                              +\sum_{j=0}^{t-1}\chi(g)^{-j}.      \tag{5}
\]
The row $R_x$ is defined by the original untwisted representation, so the same row works before the finite-order twist is selected. This identity concerns the lift subset of the spectrum. Other columns at the patched level still enter $D_0$.

For clarity, the primitive label input at a chosen place away from $p$ supplies a tame eigenvalue whose $q_v$-orbit has length $r$ even after removing the $p$-primary parts. Such a place can be chosen from the two distinct level primes. The orbit fills rank $r$. Its roots have pairwise unit differences, so the Lagrange projectors onto the eigenlines are integral in every stable lattice after enlarging $O$ once. Frobenius cycles the corresponding rank-one direct summands by unit maps. Products of projectors and Frobenius powers give all matrix units in a suitable integral basis. Its $r$-th power is scalar, since the product of those $r$ units is unchanged by cyclic permutation. The tame power giving the large-order scalar uses the separate primitive order condition of N/Selmer/LabelledColumns, lines 75–136. For the other old places, if a tame generator has no eigenvalue $1$ and each root $y$ satisfies $y^{q_v^d-1}=1$, then $v_p(1-y)\le v_p(q_v^d-1)$ by evaluating $(X^{q_v^d-1}-1)/(X-1)$ at $1$ after factoring out $X-y$. The source divisibility by the chosen group order gives the determinant bound by $r\cdot\mathrm{crudeUnit}$. This explains which information is needed in addition to the Hodge data.

Semisimplicity and (5) now identify every lift column rationally with the row twist plus string. Transport the direct-sum lattice of the chosen row and standard characters **into the distinguished column** by this isomorphism. The procedure chooses an integral lattice in a rational representation. It makes no claim that an arbitrary previously chosen lattice splits. This is the choice made in N/Selmer/RibetElement, lines 152–175. Use this same choice in (1)–(3).

At $v\mid p$ the auxiliary and patching primes are absent. Away from the old primes $g_i$ all columns are crystalline by spherical comparison. Above $p=g_i$ they are potentially crystalline by product-label comparison. In either case all have the same normalized jumps at each coefficient embedding by the common weight. Their support $U$ is the support of the distinguished column, hence the union of the twisted row jumps and $0,\ldots,t-1$ by (5). The twist is trivial on $G_v$ by §6. The test lattice $Y=D_0|_{G_v}$ is contained in the sum of column copies via matrix columns. Therefore it has jump support contained in $U$ and inherits the same potential crystallinity and inertial annihilators. The same holds for any block $T$ of the distinguished column. This uses stability under subobjects, or the rational equivariant projections in §1 and the direct summands just chosen. The Tate dual $L=T^\vee(1)$ has jumps $-u-1$ and inverse inertial type. This is the sign convention of L/PadicHodge/Crystalline/PairingDefs.

**Old local type and one chart.** At $p=g_i$ the place is split over $\mathbb Q_p$ in the source datum. Fix one inertia element $s$. By the common label, all its period-side eigenvalues occur in a fixed list of at most $r+t$ numbers $y$ satisfying $y^{p^a-1}=1$ for some $1\le a\le D.r$. The list may depend on $s$. Potential crystallinity gives a finite inertia action on the potentially crystalline periods, so multiplicities of roots in annihilators can be discarded. Put
\[
 r_0=D.r,\qquad h_0=(D.r+D.t)D.r,\qquad
 e=\operatorname{lcm}_{1\le a\le r_0}(p^a-1),\quad f=r_0!.
\]
Both $X^e-1$ and the product of the $\mathbb Z_p$-minimal polynomials of the listed roots annihilate the action. Each root lies in the unramified degree-$a$ field by Teichmüller lifting, so the latter degree is at most $h_0$. This recovers both clauses of IsTameType. Wild inertia dies since its finite image is a $p$-group of exponent dividing $e$. The tame inertia kernel contains the $e$-th powers. Since $e\mid p^f-1$, adjoining an $e$-th root of $p$ over the unramified degree-$f$ extension kills the remaining inertia. The source size assumption implies $p>r_0$, so $p\nmid ef$. The good criterion L/PadicHodge/Crystalline/GoodCriterion gives crystallinity on this common chart. For inverse types use $s^{-1}$, and for tensor-duals use the polynomial with roots the products of the two appropriate inverse root lists, with degrees bounded by $h_0^2$ by taking products over all roots of the two degree-$h_0$ polynomials. Its coefficients are integral and Galois invariant. These assertions are on the potential period module. Vanishing monodromy is furnished by potential crystallinity, never deduced just from a polynomial for the semisimplified inertia action.

## 4. All three rational periods, including the third map

Use the completion and Kummer chart of §3 in the tame case and the ordinary Kummer chart of N/Selmer/OnePlaceDefect otherwise. Write $H$ for its open subgroup on which the constituents are crystalline. In N/Lift/ExponentTheorems the universal side of a lattice $V$ has trivial quotient $C=Z_f(V)$, finite free over $O$, and $\alpha:C\to Z_f(V)$ the identity. More generally use any finite free trivial $C$ and linear $\alpha$. The extension $E_\alpha=V\oplus C$ has action
\[
                   g(v,c)=(gv+\alpha(c)(g),c).
\]
Choose period witnesses for the images of one $O$-basis of $C$ and extend $O$-linearly to $z:C\to B_{\rm cris}\otimes_{\mathbb Z_p}V$. For $P_V$ an invertible invariant period matrix over $H$ in a $\mathbb Z_p$-basis, let $Z$ be the columns of $z$ on a $\mathbb Z_p$-basis. Then
\[
 P_{E_\alpha}=\begin{pmatrix}P_V&-Z\\0&I\end{pmatrix},
 \qquad
 P_{E_\alpha}^{-1}=\begin{pmatrix}P_V^{-1}&P_V^{-1}Z\\0&I\end{pmatrix}. \tag{6}
\]
Invariance follows from $gz-z=\alpha$. This also proves exactness for projection to the trivial quotient on rational periods. With $V=Y$ and $V=L$ these are the first two matrices. Formula (6) works for every local lattice in the quantified class. To bound the actual block one can restrict the first quotient to $O$ and $\alpha(1)=b$, using (2). To use the literal universal theorem keep $C=Z_f(Y)$ and evaluate at $b$.

For (1), lift $F$ linearly to $\widetilde F:D_0\to T$. Pair evaluation with $L$ to obtain $\lambda\in M=(Y\otimes_O L)^\vee(1)$, canonically identified with $\operatorname{Hom}_O(Y,T)$. Set
\[
             a_3(g)=(g\lambda-\lambda)/p^m\in M .
\]
This is integral by equivariance modulo $p^m$ and has period witness $\lambda/p^m$. Thus the third extension uses $V=M$, $C=O$ and $\alpha(1)=a_3$. Its period matrix is given by (6) using that witness. The same construction applies to the abstract Pairing of L/PadicHodge/Herr/GaloisLattices by its defining relation. The equivariant map
\[
     (v,o)\longmapsto(p^m v+o\lambda,o)
\]
identifies the integral extension with the sublattice $w\equiv o\lambda\bmod p^m M$ of $M\oplus O$. Projection to $w$ is exactly thirdPairing. Its comparison with the split lattice has cokernel $M/p^m M$. The class of $a_3$ is the connecting obstruction in (4), restricted locally. Rational splitting alone does not remove that obstruction.

At each coefficient embedding the extension jumps are the jumps of $V$ with $\operatorname{rank}_O C$ additional zeros. Indeed restriction of Hodge–Tate forms to $V$ has kernel the forms on $C$, so each multiplicity is at most the sum. Summing and using the full-rank Hodge decomposition of §5 forces equality termwise. The third kernel jumps are $-u-u'-1$ for the jumps of $Y,L$ at the **same embedding**, by taking tensor products of the weight bases and dualizing. Thus the letter sets after grouping embeddings are contained in the sets of N/Lift/CupProductBound, including the zero on each trivial quotient. In particular the assigned set still contains zero at an empty letter fibre. For a fixed pairing, both orientations and all four cup tests use the same three extensions, subgroup, lattices, period basis choices and projection maps. A varying pairing can change its third extension. The native quantifier order does not require one third lattice for every pairing.

To pass to block loss, take the perfect $\mathbb Z_p$-pairing by composing evaluation with a generator of $\operatorname{Hom}_{\mathbb Z_p}(O,\mathbb Z_p)$ as an $O$-module, equivalently a generator of the inverse different under trace. For every $F b$ the above pair computes its local cup with $Z_f(L)$ precisely modulo $p^m$. The local duality index lemma L/ClassField/LocalDuality/CrystallineDuality, line 69, also tests the reductions of $Z_f(T)$. These use $Y=T$ with the evaluation pairing and the corresponding cocycle. This second family should be retained when restricting the source tests. Hence the local orthogonal can be defined using just $D_0,b$ with the above pairings and $T,Z_f(T)$ with evaluation, if the only target is this block estimate. The full I19 orthogonal is contained in this restricted one. The local index bound passes to lengths, and taking the sum over places bounds the length for their intersection. In the source the input per block at $v$ is
\[
 [E_v:\mathbb Q_p]\,\operatorname{rank}_O(T)\,
             \mathrm{loss}(D,p)/x_T,\qquad
 x_T=1\ \text{for the row},\quad x_T=D.t\ \text{for each string term}.
\]
Indeed this is the normalized conclusion of N/Selmer/OnePlaceDefect. Summing uses $\sum_{v\mid p}[E_v:\mathbb Q_p]=2D.f$ and $r+t/D.t\le 2r$. The result is $4rD.f\,\mathrm{loss}(D,p)$ without any factor for the number of columns. Formula (3) can replace this estimate whenever it is smaller for the chosen family.


## 5. One filtered decomposition for every Frobenius iterate

Here is a direct proof of the extra filtered hypothesis of I19 §3 from the fixed-field and Tate–Sen facts. Write $K'=\overline{\mathbb Q}_p^H$, $\mathcal D^+=B_{\rm dR}^+$, $\mathcal D=B_{\rm dR}$, and $t_{\rm dR}$ for a period of order one with $g t_{\rm dR}=\chi(g)t_{\rm dR}$. Use
\[
  \mathcal D^H=C_p^H=K',\qquad C_p(j)^H=0\quad(j\ne0)
\]
and the same statements for open subgroups, with their own fixed fields. Let $P$ be any invertible invariant $B_{\rm cris}$-period matrix on the underlying $\mathbb Z_p$-basis. Such a basis for a crystalline constituent follows from Fontaine regularity, L/PadicHodge/Crystalline/RegularityFrobenius, line 88. For the extensions use (6).

On $K'^n$ define $F^k=\{x:Px\in t_{\rm dR}^k(\mathcal D^+)^n\}$. This is an exhaustive separated finite filtration by the entry orders of $P,P^{-1}$ and triviality of the period valuation on $K'^\times$. Choose an adapted basis $x_i$, writing $k_i$ for its filtration degrees and $Y$ for the matrix of its columns. Put $w_i=t_{\rm dR}^{-k_i}Px_i$. In degree $k$ the reductions $\bar w_i$ are independent over $K'$ by the definition of $F^{k+1}$. They satisfy $\rho(g)g\bar w_i=\chi(g)^{-k_i}\bar w_i$.

If the reductions were dependent over $C_p$, take a minimal dependence and normalize one coefficient to one. Apply $g$ and then $\rho(g)$, and renormalize the same coefficient. Uniqueness forces each other nonzero coefficient to transform by the cyclotomic power given by the difference of the two degrees. Tate–Sen forces all degrees in the relation to coincide and then all coefficients lie in $K'$, impossible. Thus $W=(w_i)\in\operatorname{GL}_n(\mathcal D^+)$ and
\[
                         P=W\operatorname{diag}(t_{\rm dR}^{k_i})Y^{-1}.
\]
The rows of $\bar W^{-1}$ satisfy $\lambda_i\rho(g)=\chi(g)^{-k_i}g\lambda_i$. Expanding any other Hodge–Tate form in these rows and applying the same eigenvector argument on an open subgroup shows that the $k_i$ give exactly the jump multiset in the source convention. For finite coefficients one decomposes $C_p\otimes_{\mathbb Q_p}K$ over the embeddings of $K$ after shrinking the subgroup to fix their images. Projection onto these factors commutes with the action there. On a given weight, the fixed vectors in the basis after the twist by that weight are defined over the subgroup fixed field, and the coefficient idempotents act on this fixed space. Taking bases of their images gives the coefficient-wise multiplicities. In particular the underlying weights are their union, with multiplicity. Shrinking does not change the near-one definition of a jump.

Finally $\varphi$ commutes with $H$ and fixes rational matrix entries of $\rho(g)$. Hence $C_j=P^{-1}\varphi^j(P)$ and its inverse are fixed by $H$, so both lie over $K'$ inside $\mathcal D$. For all $j\ge0$,
\[
 \varphi^j P=W\operatorname{diag}(t_{\rm dR}^{k_i})(C_j^{-1}Y)^{-1}. \tag{7}
\]
This gives the **same** left factor and exponents at every iterate. The common symmetric bound $a$ of I19 can be taken from the maxima of the absolute values in the three support sets of §4 together with zero. No choice of a new subgroup, comparison lattice or period basis is needed as $j$ varies.

## 6. The simultaneous twist and its local triviality

Let $M_g=D.\mathrm{chosenGroupOrder}$ and $c_p=v_p(M_g)+2^{-p}$. Write $B_p=\mathrm{rowBudget}(D,p)$. For each pair $(p,\iota)$ collect all $(j,\text{good eigensystem on }W_m)$ and all $(j,\text{rank-one pair for }j)$. The second list uses the auxiliary trivial lift, starting from the trivial rank-one column. These finite lists are taken in disjoint union. The rows from §3 are available before choosing the twist. Use the same precision
\[
                         M=\lfloor D.r\, B_p\rfloor+1
\]
for every row. The rank and scalar inputs to the balanced-row theorem are provided by the chosen labels and the source jump inequalities. In the rank count one uses $\operatorname{rank}Z_f=\operatorname{rank}T+\sum_{\sigma}\#\{u<0\}$ at a completion, with $\sigma$ only over that completion. The conjugate-pair condition bounds the total negative count by $D.f$ times the row rank. Use N/Selmer/RowBalanced for the remaining global balance and off-$p$ estimates, including the two determinants within $10D.f\,r c_p$ for a rank-$r$ row.

The substantial existence input in N/Selmer/TwistTheorem, line 111, is simultaneous in a finite family of balanced rows **and** a finite family of value functions. Use the value functions for all ramified pairs with both signs, the common chosen place away from $p$ and its tame generator, and the bounds $c=\eta=c_p$ in that theorem. The dependence on $\iota$ includes the values. Its output is one set $Q$ and one character $\psi$ such that each $1\le j\le D.m$ has

* the auxiliary condition for $\psi^j$ with total tame-generator loss at most $c_p$,
* normalized Selmer length at precision $M$ at most $(10D.f\,r+1)c_p$ per row after the scalar normalization,
* ratio inverse norm at most $\exp(9 c_p\log p)$, using $8c+\eta=9c_p$ and the value identity of N/Selmer/TwistForRows.

The family theorem initially transports old relations to the enlarged coefficients. To justify this transport precisely, use the definition IsFromU1 in L/ClassField/Places/SelmerDefs, line 64. Write $S$ for the places over $p$. On the Artin image the character is $\eta_0(x/\bar x)$, with $\eta_0$ trivial on ideles which are units off the conjugate closure of $S$ and congruent to one at the prescribed auxiliary primes there. For $v\mid p$ and **any** local $x_v\in E_v^\times$, extend by one elsewhere. Its ratio with its conjugate is supported on $v,\bar v$, hence satisfies both conditions, even when $x_v$ is a uniformizer. Density of the local Artin image in the abelianization and local constancy give
\[
                       \psi^j|_{G_v}=1\qquad(v\mid p).            \tag{8}
\]
At old places away from $p$ only inertia triviality is needed and follows by the same argument with local units. Formula (8) identifies the restricted action with the original action after scalar extension. Any enlarged-coefficient crystalline cocycle, evaluated under any $O$-linear coordinate functional on $O'$, is an old crystalline cocycle by applying that functional to its period witness. Thus the original matrix relations still hold on enlarged-coefficient crystalline cocycles, as is needed for the inclusion of the new Selmer module into the module bounded by the family theorem.

Every summand in the total auxiliary tame loss is finite. Thus every selected prime is still ramified for each specified power. Local reciprocity converts $\psi$ to the inverse avatar of one tame character and converts its powers compatibly. This gives one $D.\mathrm{MFoldTwist}$ for $(p,\iota)$. In particular the choices for the good lift, its rank-one comparisons and both signs cannot be made separately. The actual definition in N/Selmer/FitTwists, line 264, permits a different twist at a different $(p,\iota)$.

## 7. From the patching operator to the tested Hecke projection

Fix one such power and write $Z$ for the range of the good lift or the rank-one line. Use its spanning set $\mathcal A$ of lifted eigenvectors in apt tuple ranges, and the self-adjoint tuple projectors $P_c$ with mutually orthogonal ranges. For the good lift these lie under $D.e_0$ and for the line one uses the tuple with label $X-1$. The spanning and level identities are the inputs used at the end of N/Selmer/FitTwistsExist. Fix a nonzero $a\in\mathcal A$ of label $c$ and eigensystem $\xi$.

The lower operator input can be stated independently of the determinant bound. Use the tied-prime Ribet estimate in N/Selmer/RibetElement, line 130, and the patched diagonal operator of N/Patching/OnePrimeTie, line 198. Here are the support and precision details explaining how it applies.

* On the finite base spectrum let $\mathcal S$ consist of systems whose normalized attached representation has eigenvalue $1$ at every group element. Each lift satisfies this condition by the $j=0$ term of the string in (5), since $t>0$. For every system outside $\mathcal S$ a finite linear combination of $u(g)-1$ is invertible, already for one $g$. In the affine Ribet normalizer add a variable linear combination multiplied by its prescribed nonzero power of $p$. The determinant for each such system is a nonzero polynomial by the top coefficient in that direction. Their product is nonzero and can be made nonzero simultaneously on the integer grid by successive univariate specialization. This perturbation is made at the source precision, before any choice of the final tied-prime precision.
* Write $b_x$ for the resulting determinants. An integral polynomial $P$ vanishing on the $b_x$ for base systems outside $\mathcal S$, with $P(0)\ne0$, is obtained by multiplying $X-b_x$ there, using stable lattices. The empty product is one. The bound required for the prime precision $\nu$ involves divisibility of $2(\dim u)!\,(P(0)M_g^2)^{|J|+1}$ into $p^\nu$. This is possible after the index set $J$ of the prime triangle is fixed. The primes themselves are then chosen at this precision.
* For the residual systems relevant at $\xi$ with $P(b_x)\ne0$ the string criterion applies. The residual Hecke condition implies congruence of the normalized characteristic polynomials, since their coefficients belong to the integral Hecke algebra and one can subtract the scalar value at $x$. At the chosen Frobenii the row factor has unit value at one by the scalar-avoidance choice of the prime triangle. The full string and the integral complementary factors evaluated to one are supplied by N/Selmer/HeckeString, lines 60–99. Products of those complementary factors handle a finite set of systems at once. These statements use the split spherical comparison and the unitary string theorem. The tie relations, block losses, $M>D.r\,B_p$, and the simultaneous Selmer bounds are precisely the inputs used for the Ribet element.
* Consequently the lower operator theorem gives a diagonal operator $\Delta_a$ with eigenvalue $s_a(\xi)$ satisfying $v_p(M_g^3\iota(s_a(\xi)))\le r B_p$. It makes $d M_g\Delta_a y$ integral whenever $y$ is supported on the lift subset of the base spectrum, $d l$ is integral there for an integer $d$, and $y,l$ agree on every component for which $P(b_x)\ne0$. This is the restricted support assertion of the lower theorem. It does not assert integrality of a bare spectral projector.

Let $y'_b$ be one of the tested right forms in DenominatorLe. Use $y=P_c\operatorname{pr}_Z y'_b$ and $l=P_c y'_b$ in the smooth realization. The lift span is stable under every tuple projector since the spanning vectors are eigenvectors with eigenvalues zero or one. Self-adjointness gives commutation with $\operatorname{pr}_Z$. Thus $l-y\in\operatorname{im}P_c\cap Z^\perp$. At a split good prime $w$ off the levels and $p$, the string criterion makes every base system in $\mathcal S$ lie in $\ker H_w(X_w)$ at the stated test value. The component of $l-y$ supported in $\mathcal S$ remains in $\operatorname{im}P_c\cap Z^\perp$ by simultaneous Hecke reduction on the base spectrum. Equivalently one can decompose this invariant intersection first into its simultaneous eigenspaces. It lies in the tested subspace
\[
             \operatorname{im}e_0\cap\ker H_w(X_w)\cap Z^\perp.
\]
It is therefore orthogonal to $y'_b$, hence to $l$ by self-adjointness and to $y$ by the intersection. Its squared norm is zero. This proves exactly the agreement needed above, since $P(b_x)\ne0$ implies $x\in\mathcal S$ for base systems.

The finite-group character formula for $P_c$ clears its denominator by $M_g$ since the group order divides $M_g$ and character values are algebraic integers. Thus take $d=M_g$. The lower operator gives integrality of $M_g^2\Delta_a y$. The integral pairing with any allowed left form $y_i$ costs one further $M_g$ by the class-automorphism divisibility. With $G_a=\Delta_a P_c$ on $Z$ and $\lambda_a(v)$ its eigenvalue on each spanning vector, the resulting two inequalities are
\[
 |M_g^3 \iota\langle y_i,G_a\operatorname{pr}_Z y'_b\rangle|_p\le1,\qquad
 |M_g^3\iota\lambda_a(a)|_p\ge\exp(-r B_p\log p).                 \tag{9}
\]
The left forms are integral at every place above $p$ as required by the source pairing theorem. This use of integrality and the test condition is essential.

**Determinant step.** Choose a basis $a_j$ from $\mathcal A$, $d_Z=\dim Z$. Write $U_{ij}=\iota\langle y_i,a_j\rangle$ and let $V$ consist of the $\iota$-images of the coordinates of the projected right forms in this basis. For every $i$ the matrix $U\,\mathrm{diag}(M_g^3\iota\lambda_{a_i}(a_j))\,V$ is integral by (9). For each $j$ divide the linear form $\sum_i z_i M_g^3\iota\lambda_{a_i}(a_j)$ by one of its coefficients of maximum norm. Its reduction is nonzero. The residue field of $\overline{\mathbb Q}_p$ is infinite, so choose the same integral $z_i$ avoiding the finite union of zero sets. The corresponding diagonal entries have norms at least $\exp(-r B_p\log p)$ by (9), while the linear combination of the integral matrices is integral. Taking its determinant proves
\[
        |\det(UV)|_p\le \exp(d_Z r B_p\log p),
\]
including the empty determinant. This is DenominatorLe for $\gamma_p=B_p\log p$ with no factor for the number of tuple ranges or powers.


## 8. Summation, scope and remaining lower inputs

The same $\gamma_p$ works for every $\iota$ and every power. The remaining size check reduces to rational integers. Put $H=D.h_2$, $B=D.b_1$, $g_*=D.\mathrm{gProd}$, $f_*=D.f$, $m_*=D.m$, $k_*=D.k$ and let $X_*$ be the positive integer controlling the odd class-group lengths in N/Selmer/RibetElement, line 44. L/Cyclotomic/OddSha/OddShaBound, line 77, gives $1\le X_*\le 2^{4(N_{\rm cyc}+D.t+3)^{27}} h_E$ here with $N_{\rm cyc}$ denoting the input cyclotomic conductor and $h_E$ the class number. Write
\[
 A=(2B)!\left(\prod_{\max(0,B-30H^3)<i\le B+30H^3}i\right)^{H^3}.
\]
For every finite set of primes the two costs are bounded above by
\[
 \begin{split}
 \sum c_p\log p&\le \log M_g+2,\\
 \sum B_p\log p&\le H^{27}(\log M_g+2+\log X_*)\\
 &\quad +4\cdot10^6 f_*\,\frac{m_*}{k_*}
                        (B\log g_*+\log A).
 \end{split}                                                     \tag{10}
\]
Indeed $\sum_{n\ge1} n2^{-n}=2$, $\log p\le p$, and $\sum v_p(n)\log p\le\log n$ for positive integers. This proves (10) directly from rowBudget and N/Selmer/DeterminantBound, lines 80–88. A sufficient bound for $\log A$ is $2B\log(2B)+60H^6\log(B+30H^3)$. With the class-number, discriminant and scale estimates of N/Selmer/FitTwistsExist, lines 50–70, the second right side using the source estimates is within $D.B_0$, and $9(\log M_g+2)\le D.x^{999}$. These last arithmetic size estimates are retained here. The ratio estimate then gives HeightLe by its finite-prime definition. Coprimality follows because the auxiliary primes avoid $p$. Together with §7 this gives all three fields of IsFitFamily, conditional on the specified lower results.

**What the calculation discharges.** Given the constituent comparison and actual parahoric and lift identifications, there is no further global realization problem for the three test extensions. Equations (1)–(7) identify the actual test objects, their rational and filtered periods and a simultaneous alternative loss calculation. Equation (8) proves the necessary decomposition-group triviality from the precise auxiliary character condition. Equations (9)–(10) show how the restricted diagonal operator, the integral comparison and the uniform costs enter the tested determinant and the fit.

**What it retains.** Independent verification of the full result would still require the odd-rank automorphic attachment and local product-label and avatar comparisons, theta identities, primitive-label and weight inputs, Fontaine regularity and Tate–Sen facts, the integral and cup estimates of I19 and its referee follow-up or a sufficiently small independent Smith estimate, local duality and the global balanced-row and simultaneous character construction. It also retains the prime triangle, the tied-prime Ribet and patching operator estimates, the unitary string theorem, the integral class pairing, and the final arithmetic size estimates. These have specific source implementations. They are not reproved in full here. The Smith formula gives no automatic smallness for changing spectra. The nonzero example in §2 shows why discarding that issue would change the argument.

**Finite checks.** The accompanying Attachment_checks.py passed 9,844 scalar cocycle checks for (1) with scalar loss tests for (3), 1,440 coupled matrix and precision checks for (3), and 48 cyclotomic valuation checks for the example. These are finite checks of the algebra. They give no numerical evidence for the deep comparison inputs.
