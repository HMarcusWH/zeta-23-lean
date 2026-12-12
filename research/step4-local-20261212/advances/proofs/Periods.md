# I19 and S34 · Cup products, simultaneous twists and tested denominators

**Scope.** These are paper proofs. They use the definitions of the attributed arithmetic port of Alpöge, Claude and Anthropic in `Zeta23Arithmetic/New` at d50f2d213. Paths below are relative to that directory. The precise hypotheses are essential. In particular this gives an independent deduction of the simultaneous twist theorem from balanced rows and the interpolation and insertion laws. It does not construct the automorphic rows or establish those laws. The projection at the end is a tested determinant.

The main reductions are these.

* Only a **signed sum** of three of the four Witt pairing errors needs to be small. For the actual loss only the fixed source cocycle and the given block modulus need be tested.
* A split auxiliary prime can be selected on one specified coset using class field theory. Polarizing the conjugate equality on that coset bounds the complete dual Selmer group. No assumption of density in the whole Galois group is needed.
* A harmonic sum gives a conductor cutoff for simultaneous cyclotomic evaluation. It is independent of every interpolation and determinant degree, except for the separately bounded monic avoidance tests. This order of quantifiers is necessary since the prime set depends on the conductor.
* A density argument for residue coefficients in a finite determinant is unnecessary. One can bound the tested determinant directly by the multiplicative Gauss norm.

Use a coefficient DVR \(O\) finite over \(\mathbb Z_p\), uniformizer \(\pi\), fraction field \(K\), \(e=v_\pi(p)\) and \(v=v_\pi/e\). Unless indicated, \(\lambda\) denotes ordinary \(O\)-length. Thus \(\lambda/e\) is the normalized length. At every scalar extension these conventions use the **new** \(e\).

## 1. A two-condition cup criterion

This supplies the implication needed in `Lift/CupProductBound.lean`. Write \(H\) for the open chart subgroup of a local Galois group \(G\), of index prime to \(p\). Keep the very same lattices \(Y,L\), modulus \(p^m\) and equivariant mod-\(p^m\) pairing of the problem. Include \(p^{e_3}\) in that pairing, denoted \([\, ,\,]\). Put \(a=p^{e_1}\alpha(c)\), \(b=p^{e_2}\alpha'(c')\), where the cocycles are integral and continuous. Take the first components \(v_0,u_0,v'_0\) of any three Witt lifts \(x,w,x'\) over \(p^{e_1}c,p^{e_1}c,p^{e_2}c'\). Let \(F\) be Witt Frobenius, trivial on the lattice. Define
\[
 A_g=a_g+(g-1)v_0,\quad A'_g=a_g+(g-1)u_0,\quad
 B_g=b_g+(g-1)v'_0,\quad B_F=(F-1)v'_0 .
\]
Work additively in \(M=W_m(C^\flat)(1)\). Write \(S\) for the image of \(W(\mathfrak m^\flat)(1)\). It is an additive stable subgroup. No multiplication of a negligible term by an arbitrary Witt scalar will be used. Assume
\[
 [A_g,gB_h]\in S,\qquad
 [u_0-v_0,B_g]-[A'_g,gB_F]+[Fv_0-u_0,FB_g]\in S                    \tag{1}
\]
for \(g,h\in H\). Then the continuous mod-\(p^m\) cup of \(a,b\) with this scaled pairing bounds, and the same holds with any larger total exponent.

Indeed \(F-1\) is surjective on \(M\), with kernel \(\mathbb Z/p^m(1)\). On \(S\) it is bijective. Modulo \(p\) these assertions are Artin–Schreier over the algebraically closed tilt, and on its maximal ideal the inverse is \(x\mapsto-\sum_{i\ge0}x^{p^i}\). Lift successively through the finite \(p\)-adic layers using perfection. The ideal has each such layer equal to the maximal ideal by the Teichmüller expansion. Consequently \((M/S)^{F=1}=\mathbb Z/p^m(1)\), with the constants embedded injectively.

Use the inhomogeneous differential \(\partial k(g,h)=gk_h-k_{gh}+k_g\). Define
\[
 D_g=[v_0,B_g]-[a_g,gv'_0],\qquad (F-1)y=[u_0,B_F].
\]
The two identities needed are
\[
 \partial D(g,h)=[A_g,gB_h]-[a_g,gb_h],
\]
\[
 (F-1)D_g-(g-1)[u_0,B_F]=
 [u_0-v_0,B_g]-[A'_g,gB_F]+[Fv_0-u_0,FB_g].
\]
For the first identity expand both cocycle equations. The two contributions are \([(g-1)v_0,gB_h]\) and \([a_g,g(h-1)v'_0]\). For the second use \(FB_g-B_g=(g-1)B_F\) and insert \(u_0\) between \(Fv_0\) and \(v_0\). Thus \((g-1)y-D_g\) modulo \(S\) takes constant values and its differential is the required cup. This cochain is continuous. The finite Witt coordinates vary continuously for the valuation topology, \(S\) is open in this topology, and the action on the finite lattice coefficients is continuous. Restriction followed by corestriction multiplies the class by the index, a unit modulo \(p^m\). The conclusion on \(G\) follows. Mapping the constants to roots of unity gives the requested multiplicative coboundary.

The four separate safety tests in the port imply (1), including exactly the sign of the middle term. A stronger possible improvement follows from the same calculation. If the second expression in (1), modulo \(S\), equals \((g-1)z\) for a single \(z\in M/S\), replace \(y\) by \(y+\widetilde z\) where \((F-1)\widetilde z=z\bmod S\). The first test and the conclusion are unchanged.

## 2. Which cups suffice for the actual loss

Fix the integral column representations \(u_x\) at this prime and coefficient level. In their product of endomorphism modules with left multiplication action put
\[
 D=\operatorname{span}_O\{d_g=(u_x(g)-1)_x\}.
\]
Suppose the rational column representations are semisimple, as in the trace argument of the Attachment chapter. Then a \(G_E\)-linear retraction onto \(D_K\) sends the tuple of identities to \(d\) with \(d_g=gd-d\). The span is integral and free, and its finite relation equations identify every obeying cocycle modulo \(p^m\) with \(g\mapsto Fd_g\) for an equivariant \(F:D\to T/p^mT\). Indeed the relations give an \(O\)-linear map and the cocycle law forces equivariance on every generator. In particular only the restrictions of this one **global** space of maps are needed at each place.

For a finite extension \(K_v/\mathbb Q_p\) at \(v\mid p\), let \(T^\dagger=\operatorname{Hom}_O(T,O(1))\), \(r=\mathrm{rk}\,T\). Use ordinary local Tate duality and the [Bloch–Kato dimension and rational orthogonality theorems](https://people.brandeis.edu/~jbellaic/BKHawaii4.pdf) for the de Rham pair \(T_K,T^\dagger_K\). A generator of \(\operatorname{Hom}_{\mathbb Z_p}(O,\mathbb Z_p)\) over \(O\) induces a perfect pairing modulo \(p^m\) by the inverse different. It avoids any loss from a nonperfect integral trace pairing. Let \(C_v(T)\) be the image of the integral finite cocycles \(Z_f(T)\) in \(H^1(K_v,T/p^mT)\).

**Claim.** \(C_v(T)\) and \(C_v(T^\dagger)\) are exact annihilators. To see the integral precision, \(Z_f(T)\) has rank \(r+t_v(T)\), where \(t_v\) is the sum of the negative jump multiplicities with the local embedding convention. Rational finite cocycles become integral after a denominator by compactness, and saturation follows by dividing the period witness. Thus the reduced cocycles have length \(em(r+t_v(T))\). They contain all reduced coboundaries. Subtracting these gives
\[
 \lambda C_v(T)=em\, t_v(T)+\lambda H^0(K_v,T/p^mT).
\]
The paired \(t_v\)'s sum to \(r[K_v:\mathbb Q_p]\) since the jumps correspond by \(u\leftrightarrow-u-1\). The sums of these two lengths therefore equal the length of the ambient \(H^1\) by local Euler characteristic and Tate duality. Rational orthogonality descends integrally since \(H^2(K_v,\mathbb Z_p(1))\simeq\mathbb Z_p\) is torsion-free. This proves the claim, even with residual invariants.

The equations in `Selmer/DeterminantBound.lean` cut out precisely those local cocycles with class in \(C_v(T)\). Indeed the reduced evaluations on \(Z_f(T)/\pi\) separate points by saturation. Pick a basis of evaluations in the dual modulo \(\pi\) and lift it to a basis of the integral dual. Every remaining evaluation is an integral combination. The associated relations are among the prescribed matrix relations, so any solution lifts by lifting its chosen coordinates. Coboundaries are already included.

Let \(U\) denote the module of the maps \(F\) above. Pair it with \(\bigoplus_{v\mid p}Z_f(T^\dagger)\) by the sum of the local invariants of \((Fd)\cup c'_v\), where \(Fd\) here means the cocycle \(Fd_g\). Taking the other entries zero tests individual places. Consequently the loss **equals the length of the image of this pairing on either side**. Indeed the left radical gives the defining relations by the claim, and the two finite quotients by the radicals are Pontryagin duals. This is a joint image, so summing place by place can overcharge.

For an integral lift \(\widetilde F\) of \(F\), the third cocycle \((g\widetilde F-\widetilde F)/p^m\) is integral and rationally a coboundary. This produces the precise third lattice required by (1). If (1) holds at total exponent \(k_v\) on a submodule \(V_v\subseteq Z_f(T^\dagger)\) for these pairings, then a sufficient upper bound in normalized length is
\[
 \sum_{v\mid p}\left(\frac{\lambda(Z_f(T^\dagger)/V_v)}e+
 \min(m,k_v)\,[r+t_v(T^\dagger)]\right).                         \tag{2}
\]
This follows by killing \(p^{\min(m,k_v)}V_v\) in the right pairing and counting the quotient. One can instead use a different submodule for each **block**. One cannot charge only the largest individual test loss without a common submodule for all \(F\) of that block.

In particular it suffices to attain at every place the right summand of (2) at most \([K_v:\mathbb Q_p]r\,\mathrm{loss}(D_{\mathrm{data}},p)/x\) with \(x=1\) for the row and \(x=D_{\mathrm{data}}.t\) for a Tate block. Summing gives at most \(2f(r_{\mathrm{row}}+t/D_{\mathrm{data}}.t)\mathrm{loss}\le4fr_{\mathrm{row}}\mathrm{loss}\) for the actual blocks since the Tate count \(t\le D_{\mathrm{data}}.t\) and \(r_{\mathrm{row}}\ge1\). This verifies the arithmetic passage in `Selmer/RibetElement.lean` given the restricted local tests. It does **not** prove the requisite small pairings on the sparse, tame and few-low-jump ranges. The obstruction is constructing the lifts in (1) at these costs, including the zero-cost case.


## 3. Simultaneous selection from the actual balanced-row hypotheses

We now give the arithmetic argument in `Selmer/Corepresentable.lean`, `Selmer/TiltingLemma.lean` and `Selmer/TwistTheorem.lean` without invoking the simultaneous twist conclusion. Use a totally imaginary CM number field \(E\) with \(f\) complex places, \(G=G_E\), and \(c\) the conjugation automorphism of \(G\). Put \(g^{-c}=(cg)^{-1}\). The symbol \(\chi\) denotes the cyclotomic character. Write \(S\subseteq S_0\) for the finite sets of old places with \(S\) containing all places over \(p\), as in the fitted-row application. Choose \(z\) in inertia over \(S_0\) away from \(p\).

For each of finitely many rows take a positive rank \(n\), a representation \(\rho\) over \(O\) unramified off \(S\), locally constant modulo \(p^M\), and integral linear cocycle equations \(L\) obeyed by all coboundaries. Assume the integral span of the representation matrices is the full matrix algebra, and the residue field has more than \(4n+2\) elements. For each row suppose there are
\[
 \rho(\gamma)=\rho(\gamma^{-c})=sI,\quad s\pm1\in O^\times,
 \qquad \rho(g_*)=\alpha I,\qquad \rho(g_*^{-c})=\alpha' I
\]
with \(\gamma\) inertial at \(S\) away from \(p\). Set \(\Delta=\alpha-\chi(cg_*)\alpha'\). For \(1\le a\le eM\) put \(T=(O/\pi^a)^n\). Let \(Z_v\) be the shortest, over choices of decomposition group above \(v\), of the spaces of restrictions of global cocycles satisfying \(L\) without ramification restrictions. Assume
\[
 \sum_{v\in S}\lambda Z_v+n v_\pi(\Delta)
 \le (|S|+f)\lambda T+\beta.                                   \tag{3}
\]
This is the length portion of `IsBalanced`. The scalar condition forces \(\Delta\ne0\) when the upper bounds are finite and \(n>0\).

**Local check of (3).** At a crystalline place the calculation in §2 bounds the local cocycle length by \(a(n+t_v)\), using \(\pi^a\) in place of \(p^m\) throughout the evaluation argument. Away from \(p\), assume as for the old tame rows that the action factors through tame inertia. A continuous cocycle restricts to zero on wild inertia because this inertia is pro-residue-characteristic and the target is \(p\)-primary. A cocycle is determined by its values on tame inertia and Frobenius. Evaluation at the tame generator has image length at most \(\lambda T\). Its kernel injects under Frobenius evaluation into \(T^I\), by the conjugation relation, hence has length at most \(v_\pi\det(\rho(\sigma)-1)\) for any \(\sigma\in I\) by Smith reduction. Thus the sum of these old determinant valuations plus \(nv_\pi(\Delta)\) suffices for \(\beta\) if \(\sum_{v\mid p} t_v\le fn\). The latter follows from the labeled conjugate-pair count. Residual scalar inertia, integral span and a numerical upper bound on the old valuations must come from the row itself.

### 3.1. Realizing the allowed coset

Fix any required conductor exponent \(N\ge1\). The following prime construction uses the ordinary Chebotarev theorem, class field theory, the finiteness of the ideal class group and the \(S\)-unit theorem. Let \(R\) be a finite conjugation-stable forbidden set containing the primes over \(p\). Let \(A\subset R\) be a conjugation-stable set containing those primes, at which the new character must be trivial. Let \(w\) be in the closed normal subgroup generated by inertia over \(R\setminus A\). One may find a fresh degree-one prime \(P\) of \(E\), \(P\ne\bar P\), and an additive character \(h_P:G\to\mathbb Z/p^N\) such that

* its norm is \(1\bmod p^N\), and an arithmetic Frobenius \(F_P\) is in a prescribed open neighborhood of \(w\),
* \(h_P\) is anticyclotomic, factors through \(x/\bar x\) under Artin reciprocity, is trivial on decomposition groups over \(A\) and unramified outside \(P,\bar P\),
* \(h_P(\tau_P)=1\) at a tame generator, and \(h_P(F_P)=0\).

Here the norm in the first item is the prime norm. Enlarge \(A\) to a set \(A'\) by primes outside \(R\) and their conjugates generating the ideal class group. Such primes exist by the ordinary ideal-class prime theorem, or one may take prime factors of class representatives coprime to \(R\). Choose generators of the \(A'\)-units and adjoin their \(p^N\)-th roots and \(\mu_{p^N}\). This Kummer extension is unramified at each prime in \(R\setminus A\), since the units are local units there and \(p\) is invertible. Hence \(w\) fixes it. Choose a finite Galois quotient imposing both this splitting and the specified open condition, and realize the conjugacy class of \(w\) by Chebotarev, choosing the place upstairs to obtain the desired representative. Degree \(>1\) primes have density zero. Excluding finitely many underlying ramified rational primes makes \(P\ne\bar P\).

Represent each idele class by units outside \(A'\), possible by the choice of the class generators. Read its \(P\)-residue by a surjection of the cyclic residue group to \(\mathbb Z/p^N\), normalized on the local Artin preimage of \(\tau_P\). This is well-defined because \(A'\)-units are \(p^N\)-powers in that residue field by splitting. It is continuous since the representative subgroup is open. Apply it to \(x/\bar x\). These operations give the character and the asserted triviality, since \(A'\) is conjugation-stable. Changing \(F_P\) by a power of inertia kills its \(h_P\)-value while preserving the original neighborhood, as \(P\) was taken unramified in the chosen finite quotient.

Start with a helper \(P_0\) near \(z\), with all slopes zero. When there is already a finite set \(J\) including \(P_0\), use \(R\) containing \(S_0,\bar S_0,J,\bar J\) and the places over \(p\), and take \(A\) to consist of the places over \(p\) and all pairs from \(J\setminus\{P_0\}\). For the selected row let \(H\) be the closed normal subgroup generated by the commutators \([g,\gamma]\) and \([g,c\gamma]\) for all \(g\in G\). It is stable under \(c\), killed by every character, and both \(\rho\) and \(\rho\circ c\) are trivial on it. Put \(z_0=\tau_{P_0}\). Every element of \(z_0H\) lies in the prescribed normal subgroup, and both it and its conjugate act trivially on the row and through \(\chi\). At every new prime we can therefore prescribe:
\[
 h_{P_0}(F_P)=1,\quad h_{P'}(F_P)=0\quad(P'\in J\setminus\{P_0\}),\quad
 \rho(F_P)=\rho(F_P^{-c})=I\bmod p^M,
\]
together with any finite collection of locally constant values at the chosen point and its conjugate. The new character vanishes on all previous nonhelper decomposition groups. In particular older Frobenius prescriptions remain valid. No prescription at the helper is needed for the new character.

### 3.2. The dual Selmer group on this coset

Impose the ties \(y(\tau_v)=t_v y(F_v)\) and \(y(\tau_v^{-c})=t_v y(F_v^{-c})\) at all \(v\in J\). Nonzero slopes are allowed only at Frobenii trivial on the row modulo \(p^M\) in both orientations. Let \(X\) be the continuous cocycles unramified outside \(S\cup J\cup\bar J\) satisfying the ties, \(L\), and \(y(\gamma)=0\). Call a fresh admissible pair undetecting if the two Frobenius evaluations of **every** \(y\in X\) are the two tame evaluations of some cocycle obeying the old conditions with ramification relaxed at that pair.

**Claim.** If \(X\) contains a cocycle \(y\) with a unit coordinate somewhere, and every admissible fresh pair is undetecting, then \(\lambda X\le\beta\).

At each finite prime in \(S\cup J\cup\bar J\) take as local condition the image in \(H^1\) of the restricted globally defined cocycles obeying \(L\) and the old ties with no ramification restrictions. Omit the equation at \(\gamma\). Use a minimizing place for (3) at each old prime, and the indicated places at the ties. At each new place the restriction is determined by its Frobenius value, so the cocycle length is at most \(\lambda T\). All coboundaries obey the ties and \(L\). Thus the local length in \(H^1\) minus the invariant length is exactly the restricted cocycle length minus \(\lambda T\). Elsewhere take the unramified condition. Denote the resulting dual Selmer group for \(T^*=\operatorname{Hom}(T,\mu_{p^M})\) by \(W\).

Both global invariant groups vanish by the scalar \(\gamma\), using \(\chi(\gamma)=1\). Also \(X\) injects into the primal Selmer group since a coboundary zero at \(\gamma\) is zero. The finite-module Greenberg–Wiles formula gives
\[
 \lambda X\le\lambda W+\sum_{v\in S}\lambda Z_v-(|S|+f)\lambda T.  \tag{4}
\]
Here is the count behind this use of duality. For the finite set of allowed places including infinity, the Poitou–Tate exact sequence with local quotients has terms in order given by the primal Selmer group, global \(H^1(T)\), the sum of the local \(H^1\) quotients, the Pontryagin dual of \(W\), global \(H^2(T)\), and the sum of local \(H^2(T)\), with zero ends by the global invariants. This follows by taking the inverse image of the local conditions in the usual nine-term sequence and dualizing the corresponding restrictions. Global Euler characteristic contributes \(+f\lambda T\) to \(\lambda H^1-\lambda H^2\). The finite local Euler characteristics contribute \(-2f\lambda T\) in the sum of the opposite differences after the local invariants are removed. Thus the net term is \(-f\lambda T\). This computation works also at \(p=2\) since all infinite places are complex. References for the standard duality inputs are [Milne, Arithmetic Duality Theorems, I §§2, 4 and 5, especially 4.10 and 5.1](https://www.jmilne.org/math/Books/adt1.pdf).

Put \(U=\ker(\rho\bmod p^M)\cap\ker(\rho\circ c\bmod p^M)\cap\ker(\chi\bmod p^M)\). The restriction of \(W\) to \(U\) is injective into additive homomorphisms \(x:U\to T^*\). Indeed a class restricting trivially descends to \(G/U\). In this quotient \(\gamma\) is central, and acts as \(s^{-1}\) on \(T^*\). Subtract a coboundary to set the cocycle to zero at \(\gamma\), then commute each element past \(\gamma\) to obtain zero everywhere. We identify the values of the dual with additive characters using one fixed primitive \(p^M\)-th root. Hence
\[
 x(kbk^{-1})(m)=x(b)(\chi(k)\rho(k)^{-1}m),\qquad
 y(kbk^{-1})=\rho(k)y(b),\qquad b\in U.
\]

For each \(w\in z_0H\) choose a prime as in §3.1 reading the given \(x,y\) at \(w,cw\), and choose the relaxed cocycle furnished by the undetecting hypothesis. Multiply it by any \(t\in O\). Global reciprocity for its cup with \(x\) leaves only the two new places. At a new place the dual is unramified and the two actions are trivial there modulo the given precision. The local invariant is the dual Frobenius value evaluated on the other cocycle's tame value, up to a common sign with the standard choice of generator. Indeed subtract an unramified cocycle to make the tame class a multiple of the Kummer class of a uniformizer, and use local reciprocity for an unramified character against a uniformizer. The unramified-unramified cup is zero. Use \((c\tau_P)^{-1}\) as tame generator at the conjugate place, since conjugation inverts the chosen root of unity. The inverse-conjugate Frobenius evaluation equals \(-y(cF_P)\) there. Thus for every \(t\)
\[
 x(w)(t y(w))=x(cw)(t y(cw)).                                     \tag{5}
\]
If the initial tame generator differs from the Kummer-normalized one by a unit power the same factor occurs on both sides. This is the step that requires an actual admissible Frobenius and the conjugate pairing.

Take \(\tau=[g_0,\gamma]\) where \(y(g_0)\) has a unit entry. Then \(y(\tau)=(1-s)y(g_0)\) has a unit entry. Polarize (5) at \(z_0bd,z_0b,z_0d,z_0\), for \(b,d\in H\). Since both functions are additive on \(U\), putting \(A=x(b)(t y(d))\), \(B=x(d)(t y(b))\), and \(C,D\) their conjugate-argument versions, yields \(A+B=C+D\). Replace \(b\) by \(\gamma b\gamma^{-1}\). The four expressions become \(A(s^{-1}t),B(st),C(st),D(s^{-1}t)\), respectively. Subtract the original identity at \(st\). Because \(s^{-1}-s\) is a unit we get \(A(t)=D(t)\) for every \(t\). This calculation never treats an arbitrary additive character as \(O\)-linear with values in \(\mathbb Q/\mathbb Z\).

Set \(d=k\tau k^{-1}\). We obtain
\[
 x(b)(t\rho(k)y(\tau))
   =x(c\tau)(t\chi(ck)\rho(ck)^{-1}y(cb)).                        \tag{6}
\]
The left arguments span \(T\) since \(y(\tau)\) is primitive and the matrices span integrally. Thus \(x(c\tau)\) determines \(x|_H\), and then all of \(x|_U\) by evaluating at \([u,\gamma]\) for \(u\in U\), since \(1-s^{-1}\) is a unit. Finally set \(b=c\tau\) and compare (6) at \(kg_*\) with (6) at \(k\) with \(t\) multiplied by \(\chi(cg_*)\alpha'\). Subtracting gives \(x(c\tau)(\Delta\,t\rho(k)y(\tau))=0\). So evaluation injects \(W\) into the additive dual of \(T/\Delta T\). Its length is at most \(n\min(a,v_\pi(\Delta))\). Equations (3)–(4) prove the claim.


### 3.3. Shortening all the rows before choosing the conductor

For two maps \(A,B:Y\to(O/\pi^a)^q\) on a finite module,
\[
 \lambda\ker(tA-B)\le\lambda(\ker A\cap B^{-1}AY)                  \tag{7}
\]
outside at most \(q\) residue classes of \(t\). Indeed take \(Z=\sum_{s\in O}\ker(sA-B)\). Then \(BZ\subseteq AZ\). Choose at most \(q\) generators of \(AZ\) by lifting this submodule to the free rank-\(q\) lattice and using Smith reduction. Lift the generators to \(z_i\in Z\) and express \(Bz_i\) in them by a matrix \(C\). Off the roots of \(\det(tI-C)\) modulo \(\pi\), the map \(tA-B\) takes \(Z\) onto \(AZ\). Its kernel on \(Y\) is contained in \(Z\), hence has length \(\lambda(Z\cap\ker A)\), proving (7).

Induct on \(a\), starting with just the helper at depth zero. Given lengths \(\le\beta_i\) for all rows at depth \(a-1\), if a row exceeds its bound at \(a\), it has a cocycle with a unit entry somewhere. Otherwise dividing every value by \(\pi\) embeds it into the previous-depth module. By §3.2 some admissible pair detects it. Let \(Y\) be that row's relaxed module, \(A\) evaluation at the two new tame generators, and \(B\) evaluation at the two Frobenii in the paired orientations. Then \(\ker A\) is exactly the old module by tame generation. Detection means \(B(\ker A)\not\subseteq AY\). Apply (7) at both depths, choosing one unit \(t\) outside both lists, possible since the residue field has more than \(4n+2\) elements. Impose slope \(t^{-1}\) on this row and zero on the others. The current length strictly decreases, the previous length does not increase and all other rows are unchanged.

The number of primes is bounded independently of \(N\). For example start with \(J_0(0)=1\), and at depth \(a\) add to \(J_0(a-1)\) the sum over rows of their unconstrained-outside-\(S\) lengths at depth \(a\) with ramification allowed only in \(S\), plus \(2a J_0(a-1)\sum_i n_i\). This bounds the initial sum at that depth by evaluation at all tame pairs. These lengths are finite by finiteness of finite-module cocycles unramified off a fixed set, also seen by the finite quotient argument below. Each insertion decreases the integer sum by at least one. Write \(J_*=J_0(eM)\). All nonhelper slopes have been chosen before the character values. The helper has slope zero for removing it at the trivial point.

## 4. A conductor bound independent of the fitting degree

Normalize \(v(p)=1\), with \(v(0)=+\infty\). For nonzero integral univariate polynomials \(f_i\), suppose at some points of valuation at least \(r>0\) they have valuations at most \(B_i\), respectively. The points can be different. For any \(\delta>0\) put \(a_n=1/\varphi(p^n)\) and choose \(n_0\ge1\) with \(a_{n_0}\le r\). It suffices to take
\[
 \sum_{n=n_0}^{N}\frac{\delta}{n+\delta}>\sum_i B_i              \tag{8}
\]
to find a \(p^N\)-th root \(\zeta\) with \(v(f_i(\zeta-1))\le B_i+\delta\) simultaneously.

To prove this, factor over an algebraic closure, and write \(f=b\prod_j(X-\alpha_j)\). Its valuation at Gauss radius \(p^{-r}\) is
\[
 g_f(r)=v(b)+\sum_j\min(r,v(\alpha_j))
       =g_f(0)+\sum_{v(\alpha_j)>0}\min(r,v(\alpha_j)).
\]
The product formula here follows by normalizing each factor and reducing, or by the multiplicative Gauss norm at rational radii followed by continuity. Integrality gives \(g_f(0)\ge0\). The assumed evaluation implies \(g_{f_i}(r)\le B_i\). Each \(x=\zeta-1\) with \(\zeta\) primitive of level \(n\) has valuation \(a_n\), from the cyclotomic polynomial at one. Thus \(v(f_i(x))\) exceeds \(g_{f_i}(a_n)\) only by contributions \(v(x-\alpha)-a_n\) from roots with \(v(\alpha)=a_n\).

For each such \(\alpha\) choose a closest \(x_0\) in this finite layer. All other \(x\) satisfy \(v(x-\alpha)\le v(x-x_0)\). The sum over the layer of the excess truncated individually at \(\delta\) is at most \(\delta+n\), since the sum of \(v(x-x_0)\) over the other points is bounded by the value for **all** \(p^n\)-th roots, namely \(v(p^n)=n\) by differentiation. If every point of the layer fails one of the tests, the total truncated excess must be at least \(\delta\varphi(p^n)\). Hence the roots of valuation \(a_n\), across all polynomials and counted with multiplicity, consume at least \(\delta/(n+\delta)\) of the combined Gauss valuation budget at \(r\). Distinct layers use disjoint roots. Summing contradicts (8).

**Several variables and powers.** For finitely many integral \(F_i\) in at most \(q\) variables, assume \(v(F_i(u_i))\le B_i\) and \(v(u_{ij}-1)\ge1/A\), with \(A\ge1\). Prescribe \(1\le d_i\le m\). Let \(D_\nu\) be monic univariate tests of total degree \(\le L\). A single tuple of \(p^N\)-th roots \(\zeta_j\) can be found with
\[
 v(F_i((\zeta_j^{d_i})_j))\le B_i+\eta,\qquad
 v(D_\nu(\zeta_j))\le\eta\quad\text{for all }\nu,j.                \tag{9}
\]
For \(q>0\) take \(\delta=\eta/(2q+2)\) and \(0<r\le\min(1/(Am),\delta/(L+1))\). Replace the coordinates successively. At the next coordinate substitute \((1+X)^{d_i}\) into each polynomial, retaining that test's own unused coordinates. A \(d_i\)-th root of \(u_{ij}\) lies within valuation \(1/(A d_i)\) of one in the sense \(v(x-1)\ge1/(A d_i)\), by factoring \(1-u_{ij}\). Thus the Gauss valuation at \(r\) is at most the current bound. Append the single test \(\prod_\nu D_\nu(1+X)\) of Gauss valuation \(\le Lr\) by monicity. The preceding proof used only those Gauss bounds. Choose \(N\) by (8) with right side \(\sum_i(B_i+q\delta)+Lr\). This pays \(\delta\) per coordinate and \(\le Lr+\delta\le\eta\) for the product, hence for each integral factor. The case \(q=0\) is immediate. The same proof allows negative specified powers on units by multiplying each substituted Laurent polynomial by a sufficiently high monomial, which is a unit at the points in question.

**Why the bound matters.** Direct avoidance with an unspecified conductor depending on the degrees of the \(F_i\) would be circular. Even the single integral polynomial \((1+X)^{p^N}-1\) kills every point of levels \(\le N\). The bound in (8) uses the **evaluation** budgets. It does not assert one prescribed primitive level is always good.

## 5. From ties to one actual twist

### 5.1. Universal relation matrices

Let \(h_j\) denote the auxiliary characters. For a tuple \(X\) use the matrix function \(\rho_X(g)=\rho(g)\prod_j X_j^{[h_j(g)]}\), with exponents reduced to \([0,p^N)\). At a noncharacter point the cocycle equations are simply linear relations on the function values. For row \(i\), the matrix always includes the equations \(L_i\) and the normalization \(c(\gamma_i)=0\), as in the conclusion of `Selmer/TwistTheorem.lean`. They are kept throughout the tied and untied specializations. Dropping ties only deletes the corresponding auxiliary-prime equations. There is a common finite list of coordinates supporting them modulo \(p^M\) over all finite DVR extensions. In fact choose an open normal subgroup \(U_0\) trivializing the prescribed character exponents and the original action modulo \(p^M\). On \(U_0\) every continuous solution is additive and unramified away from the finite allowed set. There are finitely many continuous homomorphisms from \(U_0\) to \(\mathbb Z/p^M\) unramified outside the places above that set, by Hermite–Minkowski and bounded degree with bounded local discriminants, or by the finite ray class group and the open subgroup of local \(p^M\)-th powers. Their common kernel contains an open normal subgroup \(V\) of \(G\). Since additive characters to \(\mathbb Z/p^M\) separate each finite \(p^M\)-torsion module, all solutions vanish on \(V\). They are constant on cosets using the cocycle equation. Imposing all equations on a function on \(G/V\) thus suffices.

Over the polynomial ring in the coordinates take the row span of these equations and \(p^M I\). It is finitely generated by Noetherianity. If there are \(d\) unknowns, at any fixed point select a \(d\times d\) minor of smallest valuation. Smith normal form shows its valuation equals the solution length there, measured with the same normalization. Indeed the diagonal entries divide \(p^M\) after specialization. Its determinant polynomial bounds the solution length from above at **every** other point and over all further coefficient extensions. This is valid for both tied and untied matrices. After the final root specialization, fix a finite DVR containing all its coefficients and roots. The same selected minor works over every larger coefficient DVR via the fixed inclusion. Both its integral valuation and the ramification index multiply by the relative ramification index, so the normalized upper length bound is unchanged. No uniform bound on the matrix size is required.

### 5.2. Removing the ties

At a nonhelper prime choose the line
\[
 y_{P_0}=u,\qquad y_j=1+t_j(u-1)\quad(j\ne P_0),\qquad u^{p^k}=1
\]
for the row's own slopes. If \(N\ge k+2M\), then \(y_j^{p^{k+M}}\equiv1\bmod p^M\). Indeed modulo \(p\) the \(p^k\)-power is one by the binomial theorem and each further \(p\)-power gains at least one \(p\). Hence the line defines a genuine character at the precision of the linear system. The associated affine cocycle action of tame inertia has exponent dividing \(p^{k+2M}\), since its linear part has exponent dividing \(p^{k+M}\) and translations are killed by \(p^M\). Wild inertia acts trivially. As the prime norm is \(1\bmod p^N\), Frobenius and tame generator commute in that affine action. For \(F,\tau\) in either paired orientation the equality on translations reads
\[
 (u\rho(F)-I)c(\tau)=(y_j-1)c(F).
\]
If \(t_j\ne0\) then \(\rho(F)\equiv I\) and otherwise \(y_j=1\). In either case \((u\rho(F)-I)(c(\tau)-t_j c(F))=0\). The length cost of dropping the tie is therefore at most \(v\det(u\rho(F)-I)\) after normalization. For the inverse-conjugate pair the commuting assertion still holds since it holds before inversion. At the trivial point one can first drop only the helper tie, with the analogous two determinant costs at \(u=1\).

### 5.3. The two specializations and their order

Include any finite number of value families \(V_b(I,\psi)\) satisfying the actual `IsFamily` conditions. They have nonzero \(V_b(\varnothing,1)\), integral finite character interpolation on auxiliary sets, and insertion cost at most \(8c'\) at a fresh prime if \(v(1-\nu_{bt}(F)\psi(F)^{\pm1})\le c'\) for the named unit characters. Suppose \(v(1-\nu_{bt}(z))\le c\). Each \(\nu_{bt}\) is continuous by `IsFamily`. Intersect the finitely many open neighborhoods \(v(\nu_{bt}(F)-\nu_{bt}(z))>c\). On this intersection the ultrametric inequality gives \(v(1-\nu_{bt}(F))=v(1-\nu_{bt}(z))\le c\) for every test. Shrink the helper neighborhood further to preserve the two original determinant valuations for all rows. This last assertion uses continuity of the integral row representations in the actual application. For rows specified only modulo \(p^M\), matching matrices to that precision permits using the original matrices at \(z,z^{-c}\) in the kernel bound. Set
\[
 B_i=\beta_i/e+\sum_{\epsilon=1,-c}v\det(\rho_i(z^\epsilon)-I),\qquad
 B_b=v(V_b(\varnothing,1))+8c.
\]
Assume all are finite and choose \(\delta>0\) with \((8J_*+2)\delta<\eta\).

1. Choose \(k\) by (9) with tolerance \(\delta\), one variable, power one, base point one and budgets \(B_i,B_b\). For the monic tests allow, per nonhelper, both characteristic polynomials of inverse Frobenius matrices for every row and the scalar linear factors for all \(\nu_{bt}\) in both orientations of the exponent. The total degree is bounded using \(J_*\), independent of the primes.
2. Before constructing the pencil choose \(N\ge k+2M\) by (9) with \(A=p^k\), at most \(J_*\) variables, every power \(1,\ldots,m\) as a separate test, budgets \(B_i+(8J_*+1)\delta,B_b+(8J_*+1)\delta\), and monic tests \(X^d-1\) for \(1\le d\le m\). Now construct the pencil at this \(N\) by §3.
3. At the trivial point drop only the helper tie, costing at most the two determinant terms already in \(B_i\). For each row select the sharp polynomial of §5.1 with the remaining ties, and restrict it to that row's line. For a value family use its interpolation on the singleton helper with the character given by \(u\) there. Its value at \(u=1\) has valuation at most \(B_b\) by the insertion law. Apply the first cutoff to all these tests at once. We get a common \(u\), though the slopes on the test lines differ. For each nonhelper the monic tests bound both determinant costs by \(\delta\) each because the Frobenius matrices are invertible over \(O\). They bound both scalar insertion factors by \(\delta\) as well, since these factors differ from the linear tests by units.
4. On each row line drop all remaining ties using §5.2, paying at most \(2J_*\delta\). Select an **untied** sharp determinant polynomial at that point. On each value line take all nonhelper coordinates one, so this datum is a genuine character supported at the helper. Expand its interpolation set to all of \(J\) at cost at most \(8J_*\delta\) by successive insertions, since its Frobenius value at each fresh place is \(u\). These give the bounds required by the second cutoff, with the first specialization allowance \(\delta\) included. The line coordinates satisfy \(v(y_j-1)\ge1/p^k\).
5. Apply the second cutoff simultaneously. For the resulting tuple define \(\psi(g)=\prod_j\zeta_j^{[h_j(g)]}\). At every power \(1\le d\le m\) the normalized untied lengths are at most \(B_i+\eta\) and the valuations of the value families at most \(B_b+\eta\). Each tame value has \(v(\zeta_j^d-1)\le\delta\), giving total cost at most \(J_*\delta<\eta\). Hence every listed prime remains ramified for each tested power. The character is anticyclotomic, trivial on all decomposition groups over \(p\), and unramified away from the new pairs. All polynomial evaluations and roots can be taken in one finite coefficient extension since there are finitely many and the cutoff is independent of that extension.

In the fitted-row application take the disjoint union of all terminal good-row and rank-one systems at all stages **before** constructing the pencil. The depth is \(M=\lfloor D.r\,\mathrm{rowBudget}_p\rfloor+1\), and \(c=\eta=v_p(D.\mathrm{chosenGroupOrder})+2^{-p}\). The row bound \(B_i\le10fn_i c\) gives \((10fn_i+1)c\), and the ratio cost is \(9c\). At \(p\) the old crystalline relations remain valid on the enlarged lattice since the character is trivial there. Each \(O\)-coordinate functional on \(O'\) takes an enlarged crystalline period witness to an old one, so the old relations vanish after every coordinate projection. Thus imposing all the enlarged crystalline equations can only decrease the bounded length. This proves the simultaneous selection step from the stated lower inputs at each \((p,\iota)\).


## 6. Projection and mixed determinant estimates

### 6.1. A Gauss-norm version of the tested projection

Take the actual lift cut \(Z\), its basis \(a_j\) selected among spanning lifts, \(d_Z=\dim Z\), allowed left forms \(u_a\) and right forms \(w_b\). For the fixed identification \(\iota\), put \(U_{aj}=\iota\langle u_a,a_j\rangle\) and \(V_{jb}\) the embedded coordinates of \(\operatorname{pr}_Z w_b\). Let \(C_i\) be a finite list of clearing operators on this cut. The following two conditions suffice, even for simultaneous upper triangular operators in place of simultaneous diagonal ones.

* Each \(UC_iV\) has integral entries. In the application \(C_i\) already includes \(\mathrm{chosenGroupOrder}^3\).
* For every position \(j\) some \(i\) has \(v((C_i)_{jj})\le b_j\).

The matrix \(\sum_i X_iUC_iV\) is integral coefficientwise. Its determinant is
\[
 \det(UV)\prod_{j=1}^{d_Z}\sum_i X_i(C_i)_{jj}.
\]
The coefficient maximum norm is multiplicative by reduction over a valuation ring. Hence
\[
 -v(\det(UV))\le\sum_j\min_i v((C_i)_{jj})\le\sum_j b_j .         \tag{10}
\]
There is no loss for repeated eigenvalues, small finite residue fields or the number of tuple ranges. The zero determinant is harmless and the empty determinant is one. When \(b_j=r\,\mathrm{rowBudget}_p\) this gives exactly the tested bound in `Selmer/DenominatorBound.lean`. More generally it suffices to bound the sum of the diagonal minima. The only simultaneous structure required is a stable full flag over the coefficient field. Without it, determinant cancellation can invalidate the assertion. For example a single matrix with all entries one has unit diagonal but rank one.

For the comparison table, let \(g\) be the actual comparison map, \(h\) its Weyl scaling, and assume the integral Fock columns \(f_\alpha\) satisfy the exact coordinate property that \(\langle f_\alpha,\xi\rangle\) is \(h\) times the corresponding dual coordinate with the prescribed conjugation convention. Suppose \(g^*|_Z\) is injective and the columns span the source. Then the restrictions of \(F_\alpha(z)=\langle gf_\alpha,z\rangle\) span \(Z^*\). Select a largest \(\iota\)-adic minor of full size, and take its dual basis \(z_b\). Cramer's rule makes **all** \(F_\alpha(z_b)\) integral. Thus \(hg^*z_b\) meets the dual coordinate conditions. If the integral comparison sends these tables into integral forms at the target, and the member vanishing condition holds for \(hgg^* z_b\), these vectors are allowed right tests. If the \(gf_\alpha\) are integral at every required identification, the selected ones are allowed left tests. In these bases the matrix of \(h\operatorname{pr}_Zgg^*|_Z\) is the very tested pairing matrix in (10). This proves the compression passage on the hypotheses of Companion pp. 521 and 540. The sources \(g,f_\alpha\), support of the clearing operators and vanishing input are genuine additional requirements.

### 6.2. A joint local test for the S34 numerical conclusion

Here \(d=n+k\) denotes the dimension of the completed family, \(k\) the number appended. Use **one** ordered basis of the source and the actual Gram matrices \(G_\theta,G_1\) at the fitted and untwisted lifts. Suppose \(\det G_1\ne0\) and \(|\sigma\det G_1|\le\exp(V+k\beta)\) for every complex automorphism. This is obtained from the two conjugated squared-volume bounds by the exterior-power Cauchy–Schwarz inequality applied to the two conjugated families, at \(\sigma\) and \(\mathrm{conj}\circ\sigma\circ\mathrm{conj}\). It does not require that \(\sigma\) commute with conjugation.

At \(\iota\) put \(j=\iota\) in the coefficient field and \(j'=j\circ\mathrm{conj}\). Let \(D_\gamma=\mathrm{diag}(I_n,\gamma_\iota I_k)\) and form
\[
 M_\iota=j(\overline{D_\gamma}G_{\theta_\iota}D_\gamma^t).
\]
Choose any two invertible matrices \(A,B\) over the local coefficient field, with \(v(\det A)+v(\det B)=b\). No simultaneous integral frame is required for this numerical test. If real bounds \(h_{ij}\) satisfy \(v((AM_\iota B)_{ij})\ge-h_{ij}\), omitting zero entries, set
\[
 C_p(\iota)=\left(b+\max_{\sigma\in S_d}\sum_i h_{i,\sigma(i)}\right)\log p.              \tag{11}
\]
Only permutations supported on nonzero entries enter the maximum. If the determinant vanishes the local **upper** test (11) holds with cost zero, even when there is no supported permutation. This convention is confined to (11). Negative \(h_{ij}\) account for verified divisibility. The determinant expansion gives \(\log|\det M_\iota|_p\le C_p(\iota)\). Any majorants \(C_p\) valid for every \(\iota\) with \(\sum_{p\in T}C_p\le C\) on every finite prime set suffice. This explicitly allows an asymmetric distribution of costs between the two embeddings.

For example, after clearing \(n-r\) rows and \(n-r'\) columns, suppose in the mixed table all entries between cleared positions are integral, entries from each uncleared side cost at most \(h\), and the doubly uncleared block also costs at most \(h\). If its cleared-by-cleared block is divisible by \(p^s\), only \(r+r'\) positions in any permutation can meet the exceptional rows or columns, so the charge beyond \(b\) is at most \((r+r')h-(d-r-r')_+s\) for \(h,s\ge0\). One may take \(s=0\) and allow \(2h\) on the doubly uncleared block by counting those positions twice. Gains require actual pairing divisibility on the same table. The diagonal example \(\mathrm{diag}(p^{-h},p^h)\) has unit determinant and shows that charging every negative position independently can lose the entire first cost.

For the rest of the comparison require \(\gamma_\iota\ne0\) and \(\det G_{\theta_\iota}\ne0\) at **every** selected identification. These are supplied respectively by the nonzero period ratios and by injectivity of each fitted lift chain on the common basis, or by its nonzero reciprocal volume factorization. The untwisted determinant is already assumed nonzero. Let \(Z_\iota=\det G_{\theta_\iota}/\det G_1\). Suppose the inverse-square family \(|\gamma_\iota|^{-2}\) has height at most \(g\) in the sense of `Heights/Heights.lean`. The common nonzero factor \(\det G_1\) and (11) witness the height bound \(V+k\beta+C\) for \(Z_\iota|\gamma_\iota|^{2k}\) since \(\det M_\iota=j(\det G_{\theta_\iota}|\gamma_\iota|^{2k})\). Multiplying by the inverse square to power \(k\) gives height \(V+C+k(\beta+g)\) for \(Z_\iota\). This product rule follows just by multiplying the two common factors and adding the prime bounds.

If the individual lift and volume comparison gives height \(2d(L-H)+dg/2\) for the **same** \(Z_\iota^{-2}\), multiplication by \(Z_\iota^2\) yields
\[
 d(H-L-g/4)\le V+C+k(\beta+g).                                   \tag{12}
\]
Here the pointwise products \(|\gamma_\iota|^{2k}|\gamma_\iota|^{-2k}=1\) and \(Z_\iota^2Z_\iota^{-2}=1\) use the preceding nonvanishing assumptions. In particular the convention \(0^{-1}=0\) in Lean cannot supply the product-one identity at a zero. A common factor for the constant family one is algebraic, as a transcendental number can be sent by automorphisms to transcendental numbers of arbitrarily large modulus by extending transcendence bases. The ordinary number-field product formula then proves nonnegativity by averaging the archimedean and \(p\)-adic bounds over embeddings of its number field, which extend to the allowed identifications. It suffices to include the finite prime support of that factor in the eventual initial prime segments.

For \(V=n(H-R+L)\) with \(R=m\,\mathrm{remainder}\), (12) reads
\[
 nR\le(n+d)L+dg/4+C+k(\beta+g-H).                               \tag{13}
\]
For \(n\ge.999d\), \(g/4\le.0001L\), \(k(\beta+g-H)\le.0001dL\), the numerical target \(R\le2.01L\) follows as soon as \(C\le.008dL\), since \(1+1.0082/.999<2.01\). The original symmetric schedule gives \(C=2\delta\) from its clearing matrices. Thus the joint test permits over \(1.9\) times the schedule \(2\delta\le.00406dL\) of S34 §6. The proof of (12)–(13) needs only two conjugate tests at the **selected** twist. The original universal `IndexLe` interface and S34 joint witnesses impose stronger quantifiers and do not follow from (11) alone.

## 7. Audit and outstanding work

| Passage | Deduction here | Inputs still required on the selected data |
|---|---|---|
| I19 cup | Equations (1)–(2) reduce actual loss to restricted signed pairing tests | Small-cost Witt lifts and enough simultaneous finite classes for the three jump regimes, or equivalent Smith bounds |
| Row balance | Old local length from tame determinants and crystalline ranks in §3 | Automorphic attachment, integral span and scalars, labeled jumps, numerical determinant bounds |
| Simultaneous twist | §§3–5 prove the selection from balanced hypotheses for all rows, powers, and both value signs | Finite interpolation, unit characters, insertion law, and the old costs |
| Tested denominator | Equation (10) and the maximal-minor argument | Prime triangle and odd-class estimate, Ribet coefficient, patching operator integrality and support, comparison table, vanishing |
| S34 | Equations (11)–(13) give an alternative sufficient test and an explicit budget | Actual mixed entries or original index bound, archimedean estimates, identical twist family, nonzero reciprocal factorization |

There is no conclusion here about unconditional RH or GRH. The proofs use the stated ordinary background theorems, and have not undergone Lean kernel checking. The finite diagnostics in the accompanying Python file test algebraic identities and bounds only.
