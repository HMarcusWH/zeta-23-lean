# Finite cuts and the physical seesaw

## Scope

This gives the existential seesaw and its good data on the lower inputs below. It explains how to preserve the **literal** $\mathrm{scaledInclusion}$ in Transfer. It is a paper proof using substantial arithmetic. The source is the Alpöge / Claude / Anthropic development at lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0. In particular the finite cut and paired evaluation strategy comes from [SeesawTheorem](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/SeesawTheorem.lean) and [GoodDatumExists](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/GoodDatumExists.lean). The proof below uses a direct product of finite orbit sections and an explicit compact stabilizer quotient. It does not use either assembled proof of the global identity or of the existence of the good datum.

Fix the admissible datum. Put $m=2(\varrho+1)$, $g=g_0g_1$, $B=g^{f n_m^2}=\mathrm{cutBound}$, and $q=\vartheta.\mathrm{levelNorm}$ for a twist with finite place set $Q$. In this chapter $q$ is a conductor. For all stages use the project spaces $Y_i,X_i$, the actual gradings, $J_i=\mathrm{levelY}(\vartheta,i)$ and $K_i=\mathrm{columnLevel}(i)$. In particular $J_i$ fixes the reductions at the chosen places and at $Q$, and $q$ is prime to $gN$. The goal is
$$
 \exists c\in\mathbf C^\times\quad
 \forall\vartheta\quad\exists\Psi\ {\mathrm{good}}\quad
 \forall\phi\in\mathrm{ramifiedColumns},\quad
 \iota_\vartheta(\mathrm{poincare}(c\phi))=B^\Psi_\mu(\phi).           \tag{1}
$$
Here good means the actual [ChainValuation conditions](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Columns/ChainValuation.lean#L266-L287). In particular all coefficients are integral at every embedding over primes not dividing $q$, despite allowing translation denominators at $N$.

## 1. Stage inputs and the finite orbits

Write $P_i$ for the unfolded function indexed by the earlier arguments $(\xi_j,y_j)_{j<i}$, with $\xi_j$ archimedean and $y_j$ finite. Thus $P_0$ is the Poincaré sum over the rational Bessel subgroup, and
$$
 P_{i+1}(h)=\int_{[B_i]}P_i(r t_i)
              \operatorname{constTermAtT}_i(r t_i,h)\,dr,\qquad
 t_i=(\xi_i,y_i).
$$
Here $[B_i]$ denotes the adelic Bessel subgroup modulo its rational points. Write $S_i$ for the group of its finite adelic components, generally noncompact. Use the Poincaré normal form, the genericity and support calculation for a single step, and the one-step unfolding identity with absolute integrability. Concretely, the following are the local and analytic inputs used for the reduction.

1. For the initial Poincaré sum the rational points can be unfolded to the rational Bessel subgroup, when paired against the adjoint lift. Nonzero support meets $K(g)$ after left multiplication by $S_0$. Here $K(g)$ denotes the chosen reduction kernel on $Y_0$. These follow from the cut Poincaré sum and its absolute convergence, as in [BesselGeneric](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/BesselGeneric.lean#L48-L79). In the unfolding, both the rational and rational-Bessel quotients integrate the same sum of cut terms over the full group.
2. At $0<i<m$, for a ramified input and $y_0\in K(g)$, a nonzero value of $P_i$ implies the adapted string valuations of its finite argument equal the baseline off $Q\cup\bar Q$ and differ by at most $i$ there. The baseline is the string of the identity. We retain the near-lines implication in [UnfoldingStages](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/UnfoldingStages.lean#L78-L120) and the equal-lines orbit criterion of [EqualLinesOrbit](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/EqualLinesOrbit.lean#L89-L119). The latter uses integral Witt extension. These are geometric, including the use of ramification at the odd steps.
3. Pairing $P_i$ on $[B_i]$ at $t_i$ with the reverse theta integral of a rapid test form on $Y_{i+1}$ gives the integral of $P_{i+1}$ times that form on $B_{i+1}(\mathrm{rat})\backslash U(Y_{i+1})(\mathbf A)$. This is the [one-step period identity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Lib/Weil/Periods/UnfoldingStep.lean#L362-L374). Use also the theta adjunction with the actual level index and the preservation of the test spaces by the adjoint arrows.

For $i=0$ take $A_0=K(g)$. Otherwise take $A_i$ the maximal compact fixing the standard lattice of $Y_i$ in finite frame coordinates. Write $S=S_i,\ J=J_i,\ A=A_i,\ H=S\cap A$. Always $J\subset A$ and the inclusion of $K_i$ is contained in $H$ by the graded lattice formula and the row congruence at the level.

For $i>0$ only finitely many arrays of string valuations in item 2 occur. For each realized one choose a representative $x$ and replace its components off $Q\cup\bar Q$ by the identity. This is a unitary finite adelic element since the place set is closed under conjugation. Adapted valuation data depend only on the component in question. Thus all required points are contained in finitely many $SxA$ by the equal-lines criterion. At $i=0$ use just $x=1$ by item 1. As $J$ is open, each of these double cosets contains finitely many $S$-orbits in the set of right-$J$ classes. In each such orbit choose one representative $uJ$ with $u\in xA$. Take $T_i$ to be the union of the finite $HuJ/J$ over these representatives, one per orbit. Every representative of every element of $T_i$ is integral outside the primes of $q$, and for $i=0$ is in $K(g)$. The choices precede $\phi$ and the archimedean variables.

For $t$ in a selected orbit let $d_i(t)$ be the number of cosets $sH$ with $s^{-1}t\in T_i$. It is constant along the $S$-orbit. At $uJ$ it equals
$$
 [S\cap uJu^{-1}: S\cap uJu^{-1}\cap A].
$$
Indeed $s^{-1}uJ=huJ$ for some $h\in H$ precisely when $sh$ stabilizes $uJ$. For $i=0$ this index is one. For $i>0$ all components of $uJu^{-1}$ are integral off $Q\cup\bar Q$. On $Q$ the group $J$ is contained in the first principal congruence group and the conjugate places are determined by unitarity. Hence the projection of $S\cap uJu^{-1}$ at these places lies in a product of conjugates of principal congruence groups. Each has a filtration with successive additive residue matrix quotients, so every finite quotient of the projected compact subgroup by an open normal subgroup has order divisible only by primes dividing $q$. The kernel of this projection already lies in $A$. Taking the normal core of the open stabilizer in the projection gives
$$
 d_i(t)\mid q^j\qquad\text{for some }j.
$$
This avoids any assumption that the stabilizer in the index formula itself is normal. If $Q$ is empty then $T_i\subset K_{0,i}/J_i$ for the maximal compact $K_{0,i}$. Counting reductions at the chosen places gives $|T_i|\le g^{f(\#Y_i)^2}\le B$ since the rank $\#Y_i$ is at most $n_m$.


## 2. Integrating a finite orbit section

Use Haar measure of $H$ equal to one on $S$ and volume one of $K_{0,i}$ in the finite ambient group. On the finite components put
$$
 \psi_i(y)=1_{T_i}(yJ_i)/d_i(yJ_i)
$$
with value zero off $T_i$. Counting the selected cosets gives
$\int_{S_i}\psi_i(s^{-1}y)\,ds=1$ throughout the required support. In this formula the integral is zero on missed orbits. Take the compatible archimedean cutoff for the left Bessel action, including any fixed change of Haar normalization. More explicitly take a nonnegative cutoff $\beta$ for the full action, normalized by $\int_{B_i(\mathbf A)}\beta(r^{-1}t)\,dr=1$. Put $\alpha_i(\xi)=\int_{S_i}\beta(\xi,s)\,ds$ in product measures. Integrating first in the finite variable shows $\alpha_i$ is an archimedean cutoff. These choices depend only on the grading and $A_i$. This uses the quotient integration convention and existence of a cutoff for a closed subgroup acting by translations, as in [IntegralAsCosetSum](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/IntegralAsCosetSum.lean#L68-L112).

Let $F$ be integrable on the rational Bessel quotient with support as in §1. Suppose its Bessel period at $(\xi,y)$, for $yJ_i\in T_i$, is
$$
 [K_{0,i}:J_i]\,a(\xi)b(yJ_i).
$$
Insert the product cutoff $\alpha_i\psi_i$ in quotient integration in stages. The finite integral on each coset contributes $[K_{0,i}:J_i]^{-1}$, so
$$
 \int_{B_i(\mathrm{rat})\backslash U(Y_i)(\mathbf A)} F
   = \left(\int \alpha_i(\xi)a(\xi)\,d\xi\right)
     \sum_{t\in T_i}d_i(t)^{-1} b(t).                                  \tag{2}
$$
Absolute convergence of the inserted integral follows by applying the same unfolding to $|F|$ and the nonnegative cutoff. If all $b(t)$ vanish, take the right side to be zero regardless of the archimedean factor. If any $b(t)$ is nonzero its coset has positive measure and the archimedean integral exists. Equivalently assign value zero to a nonintegrable archimedean factor, which can occur only when the entire finite functional at those parameters vanishes. The common factor of (2) is independent of the twist if $a$ is. The factor $[K_{0,i}:J_i]$ in the period is exactly the multiplier in [liftY](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/GradingsOfY.lean#L91-L116).

## 3. Evaluations on the definite chain

Let $U_j(y)$ be the finite datum of the inclusion matrix at stage $j$, translated by the twisted pair action at $(y_j,y_{j+1})$. Set $y_m=1$ and write
$$
 W(y)=\bigotimes_{i<m/2}\operatorname{pairEvalY}_i
                 (\operatorname{arrowProduct}(U_{2i}(y),U_{2i+1}(y))).
$$
Let $L_\phi(W)$ denote the paired lifting through the definite $X_j$ on this tensor with initial column $\phi$, and $R$ the restriction to $Y_m$ expressed as an automorphic form. We use the primitive double constant-term formula, the zero-term evaluation, the theta lift coefficient identity for each definite arrow, and the final branching pairing. These are substantial. Compare [DoubleLiftValue](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/DoubleLiftValue.lean#L28-L82), the pair definitions in [GradingsOfY](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/GradingsOfY.lean#L201-L231), and [DegreeBounds](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Filling/DegreeBounds.lean#L19-L46).

Here is the composition. At stage zero the Bessel normal form on the embedded definite group, with $y_0\in K(g)$, is a matrix coefficient of the column with functional depending on the real argument. The central shift in $\mathrm{columnCoords}$ cancels the scale inverse in the normal form. Suppose this assertion holds after $2i$ steps at every real translate of the next evaluation. Insert the definitions of the next two $P$'s. The two constant terms integrate by the double constant-term identity to a definite two-group integral against a triple theta kernel. Its finite zero term is precisely $\operatorname{pairEvalY}_i$ on the two moved data, under the arrow tensor identification. The remaining real datum and the scalar depend only on the real variables. Integrating a pure polynomial tensor first against the initial coefficient and then over the middle group applies the two definite theta coefficient identities in succession. This yields a new functional applied to the double lift. Finite tensors follow by linearity. For the real datum use continuity and density of polynomial vectors in the real model, as in the two-lift coefficient identity. The space of possible functionals has finite dimension and its image as functions of **all** the finite data, twists, columns and terminal group elements is closed in the topology of pointwise convergence. Hence the new functional is still common to all these parameters. This proves the assertion by induction, including the last pair with the block inclusion.

At the last stage, pairing with the conjugate of a test form $\Xi$ integrates this coefficient to
$$
 a_m(\xi_0,\ldots,\xi_{m-1})\,\langle\Xi,R L_\phi(W(y))\rangle .
$$
Indeed the terminal group is definite, the block period is the integral branching functional times a scalar depending on the real coefficient, and conversion of the definite class integral to the Petersson product gives the assertion with the restriction normalization. This is the one final map of DegreeBounds above.

Now apply (2) in reverse order, starting at $i=m-1$. At stage $i$ the test form is the reverse lift of the next one times $[K_{0,i}:J_i]$. By the one-step unfolding identity its period against $P_i$ is that multiplier times the next integral. Consequently, if the next integral has the stated separated form, (2) replaces its archimedean factor by the corresponding integral in $\xi_i$ and its finite tensor by the weighted sum in $y_iJ_i$. The remaining $P_i$ does not depend on these or later parameters. At $i=0$ every selected $y_0$ is in $K(g)$ as required. The initial rational unfolding and transposition of the lifts then give, by equality against every $\Xi$,
$$
 \mathrm{liftChainY}_\vartheta(\mathrm{poincare}(\phi))
     =a\,R L_\phi(W_\vartheta),\qquad
 W_\vartheta=\sum_{y\in\prod_{i<m}T_i}
             \left(\prod_{i<m}d_i(y_i)^{-1}\right)W(y).               \tag{3}
$$
The scalar $a$ is common to all twists and all $\phi$. No division by $a$ has occurred. The archimedean factors at each step can be used as integrals of scalar-valued functions in the earlier variables. If starting with an abstract simultaneous functional, its image is determined by finitely many test evaluations by finite dimensionality, which gives a measurable choice from the actual pointwise integrals. The zero convention after (2) is measurable by truncation.

The tensor $W(y)$ is independent of coset representatives because each $J_i$ acts trivially on the inclusion datum by reduction. The pair evaluation intertwines the action of the included definite groups, by its finite zero-term identity. Each $K_i$ with $i<m$ therefore acts on the sum (3) by permuting $T_i$ through $H_i$ and preserving $d_i$. The endpoint $K_m$ is held at the identity. Thus $W_\vartheta$ is jointly invariant. Notice that the coefficient denominator in (3) is supported on $q$ by §1. For $Q=\varnothing$ the total absolute sum at every conjugate is at most $B^m$.


## 4. Coefficients and the good data

Write $\beta=\overline{\pi_G}$, so $(\beta)$ is supported at the chosen places and has norm $g^f$. The following lower finite model inputs are used. The named inclusion datum has the primitive additive Fourier expansion. Movement of a vacuum by the finite Weil action uses its vacuum expansion with multiplier $\Delta_f$, whose squared absolute value is the relative lattice index. The multiplier and character valuations are units above primes at which the arguments are integral invertible. The single-pair evaluation is admissible on the weighted translation lattice, in the sense of [AdmissibleEvaluation](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/AdmissibleEvaluation.lean#L71-L83), applied to the actual pairs as in [GoodDatumExists lines 28–46](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/GoodDatumExists.lean#L28-L46). In particular the single-pair input has a constant independent of $q$ and of the moved translation. This is a local geometric hypothesis about the pair, preceding any global tensor sum.

For each selected $y$ expand the two moved data of one pair. First a delta function at the inclusion matrix is the mean of its additive characters weighted by the inverse values at that matrix. Each character names a vacuum translate up to a root of unity. For an arrow of coordinate count $h=\#Y_j\#Y_{j+1}\le n_m^2$ the denominator is the $h$-th power of the residue cardinality for the modulus of the chosen places and $Q$. Its prime-to-$q$ part divides $(g^f)^h\mid B$. The translates have $\bar\beta$ times their coordinates integral off the primes of $q$ by the split naming formula. At $Q=\varnothing$ the total ordinary absolute sum is one under every conjugation. Moving any such term by the finite pair matrix $u$ produces translates $u(x+v)$ with $v$ integral and coefficients equal to $\Delta_f(u)/|\Delta_f(u)|^2$ times phases for a choice of lattice cosets. Since $u$ is integral invertible away from $q$, the support condition persists, the multiplier fraction is integral away from $q$ and no new denominator is charged. When $Q=\varnothing$ the lattice is unchanged, and the multiplier is one. Determinant characters contribute units off $q$ and have ordinary conjugate modulus one in the empty case. These facts are exactly the local vacuum and character formulas used in [MovedVacuumComb](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/MovedVacuumComb.lean#L16-L43).

Under the arrow product the first translation becomes its conjugate transpose times the integral norm-minus-one factor with the prescribed sign, and the second stays unchanged, with only a root-of-unity phase. This gives the two weights $\beta,\bar\beta$ in the single-pair input. Applying that input costs an additional denominator dividing
$$
 (g^f)^{(n_{2i}+n_{2i+2})n_{2i+1}}\mid B^2
$$
and total ordinary coefficient sum at most one for $Q=\varnothing$, after extracting its common scalar. The outputs are the translate sums $\tau_N(v\otimes v')$ of two vacua with translations admissible off $q$. Absorb conversion from the unscaled vacua to the project's nonzero $\mathrm{intVacuum}$ in the common scalar. Here each vacuum is scaled by $\mathrm{vacuumScale}$ to the power of the corresponding hom-space dimension, independent of all twists and translations.

Multiplying gives denominator dividing $B^4$ per pair, hence $D_*=B^{2m}$ over all pairs. Thus for a single common $C_*$ independent of twist the sum (3) has the expansion
$$
 W_\vartheta=C_*\sum_t r_\vartheta(t)\,\mathrm{reducedVacuum}(t),
 \qquad D_* r_\vartheta(t)\in\mathrm{integralAway}(q),\qquad
 \sum_t|\sigma r_\vartheta(t)|\le B^m\quad(Q=\varnothing).            \tag{4}
$$
In this formula $\mathrm{reducedVacuum}(t)$ is the tensor of the $\tau_N$ applied to the actual normalized translated vacua. All tuples before $\tau_N$ are admissible off $q$, including at $N$. The integer denominator is common, so collecting identical tuples preserves divisibility and can only reduce the ordinary bound.

Take $c=D_* /(a C_*)$ if $a C_*\ne0$, and $c=1$ otherwise. Then $c$ is nonzero and $caW_\vartheta$ is a combination of reduced vacua with coefficients integral away from $q$ and ordinary sum at most $B^{3m}$ when $Q=\varnothing$. In the zero case take the zero combination. This step requires no separate nonvanishing theorem on the period.

Expand each $\tau_N$ as the prescribed sum over $y$ at the places dividing $\pi$. Each summand is a pair of finite Heisenberg translations supported there, with denominators at most $N$. Composition with earlier translations costs only roots of unity. Hence the final tuple coefficients $\Psi$ are integral away from $q$, the translations are admissible off $qN$, and the ordinary sum for empty $Q$ is at most
$$
 B^{3m} N^{f n_m m/2}\le\exp(x^{60}).
$$
For the inequality use $f\le x^{12}$, $n_m\le x^6$, $m\le x$, $\log g\le22L$, $\log N\le30mL$, $L\le x^{1/100}$. All sums are finite. Forgetting the pair parentheses identifies the tensor of this expanded combination with $caW_\vartheta$, so joint invariance follows from §3.

For the last good-datum clause, let $\Pi$ project each of the two neighboring vacuum factors onto the prescribed local boxes at the places of $\pi$. On the pre-expansion tuples, integral at these places and their conjugates, this projection fixes the original data. Moreover
$$
 (\Pi\otimes\Pi)\,\tau_N(v\otimes v')=v\otimes v'.
$$
In fact the box indicator of a shift by a residue vector divided by $N$ vanishes unless that residue vector is zero. The surviving term has coefficient one. This proves $\tau_N(\Pi\otimes\Pi)$ fixes each reduced pair, hence the tensor of these maps fixes the entire combination. Applying the paired chain to this equality gives the paired expansion at $N$ on the same $\Psi$. Multilinearity of lifting gives the unpaired chain on the other side. This proves exactly the good-datum conditions, including the paired equality for every input column.

Finally (3) gives equality of the chain on $\mathrm{poincare}(c\phi)$ with $R$ of the definite chain for $\Psi$. Converting the terminal form back to its algebraic realization gives (1), with $B^\Psi_\mu$ containing the restriction scalar of the actual definition.

## 5. Which scalar is used in the physical family

Equation (1) is the proposition whose existential choice defines the scale in [scaledInclusion](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean#L116-L125). The subsequent transfer works for **any chosen witness of that proposition**, using only its specification and nonvanishing. There is no assertion that the scalar displayed in §4 is equal to a separately chosen witness. For a formal replacement one would state the new proof at exactly the same existential predicate. Proof irrelevance identifies the proofs and hence the applications of the same choice operation to those proofs. This observation does not remove a structural edge to an old proof in an existing declaration. The declaration and its use would need a source-level check, including the type and definition of the physical map.

This is a deduction on the stated local and geometric sources. In particular it retains the near-lines and integral Witt machinery, genericity and absolute period unfolding, the theta arrow and double constant-term identities, branching pairing, finite Weil and character normalizations, the single-pair evaluation and the field and level data. The near-lines argument itself uses the two-step coefficient identity, which follows from the definite calculation before the cuts and does not require the global seesaw. No global proof-object exclusion or net compression claim follows from this paper reorganization.


## 6. A smaller input for the single-pair estimate

The following reduction of §4 uses the integral frame conditions of [AdmissibleEvaluation](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/AdmissibleEvaluation.lean#L168-L234). Write $P$ for the split places selected by $\pi$, with $\pi\bar\pi=N$, $\epsilon\bar\epsilon=-1$ for the integral flip unit, and $e,e'$ for the last axes on the two output blocks. Repeat the matrices below over the middle index. At $P$ and $\bar P$ respectively put
$$
 \gamma_P=\begin{pmatrix}\pi&\epsilon(\pi-1)\\0&1\end{pmatrix},\qquad
 \gamma_{\bar P}=\begin{pmatrix}\bar\pi^{-1}&0\\
             \bar\epsilon(\bar\pi^{-1}-1)&1\end{pmatrix}.
$$
Use the identity elsewhere. These matrices are conjugate inverse transposes. For $x=\gamma z$ with $z$ an integral basis vector, put $b=(1-\pi^{-1})\epsilon z_{e'}$ at $P$, $b=\pi^{-1}(\bar\pi^{-1}-1)z_e$ at $\bar P$ and zero elsewhere. Direct subtraction gives
$$
 \bar\pi x\text{ integral},\qquad
 \pi^{-1}x_e\equiv b,\qquad
 \pi^{-1}x_{e'}\equiv\bar\epsilon b\pmod{\widehat{\mathcal O}} .
$$
These are exactly the neighbor columns of the split chart. The idele $\delta$ in that construction equals one above $N$, so $\delta b=b$.

Let $I,K$ denote the nondegenerate and isotropic frame inclusions and $U=\gamma\operatorname{diag}(\kappa)$, with $\kappa_j\in\{1,\delta\}$, $\delta\bar\delta=1$. The retained frame properties are
$$
 B'=IU+KC'\text{ integral},\quad
 {B'}^* T_{\mathrm{stack}}=0,\quad
 {B'}^*(\mathrm{weightedTranslations}(q,d_{\mathrm{in}}))
 \subset\mathrm{weightedTranslations}(q,d\kappa).
$$
Here $T_{\mathrm{stack}}$ is the fixed translation before the finite zero term and $d_{\mathrm{in}},d$ give the two block weights $\beta,\bar\beta$ on the respective spaces. The first property uses integrality of the images of the neighbor columns in the outer graded lattices and the middle degree-zero rows in the even string lattice. The second uses vanishing of the string map on the middle degree-zero summand. For the third the chart has $B'_{ij}(\bar w)=0$ whenever the valuations of $d_{{\mathrm{in}},i}$ and $d_j\kappa_j$ at $w$ differ. Apply integrality term by term. Also $d_j\kappa_j$ and $\bar\beta\kappa_j$ are integral.

Use the primitive finite zero-term identity of [EdgePair](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/EdgePair.lean#L58-L82). The zero term of the vacuum translated by $y+T_{\mathrm{stack}}$ is
$$
 \zeta C_0\,\omega(U)\rho_0({B'}^*y)v_0
$$
with $\zeta$ zero or a root of unity, $C_0$ common and $v_0$ the standard output vacuum. First expand movement by $\operatorname{diag}(\kappa)$ in the finite vacuum formula. In $h=(n_{2i}+n_{2i+2})n_{2i+1}$ coordinates its relative index $J$ divides $(g^f)^h$. Indeed the kernel of reduction modulo $\bar\beta$ maps into the standard lattice since $\kappa_j\bar\beta$ is integral. Thus the quotient by the intersection with the inverse image of the lattice has order dividing the order of the reduction space. Extract the common multiplier, leaving $J$ terms of coefficients phases divided by $J$. Their translations have weights $d$ by the chart conditions. In particular every term is integral at $N$ since $(q,N)=1$ and the weights are units there.

In the split naming coordinates on $\bar P$, movement by $\gamma$ takes the vacuum box to the box of $\gamma_{\bar P}$ times a common scalar. Its lattice on each copy is exactly
$$
 \mathcal O_{\bar w}^2+
 \mathcal O_{\bar w}\bar\pi^{-1}(1,\bar\epsilon)^t
 \qquad(\bar w\in\bar P).
$$
Indeed adding $\bar\epsilon$ times the second column to the first gives the indicated generator, and these columns also span the standard lattice inside their image. The box is the disjoint sum of translated standard boxes with shifts along $(\epsilon,-1)^t$ indexed by residues divided by $N$. The choice of sign merely reindexes the sum. The shifts are supported only on $\bar P$, so the semicharacter cross factors vanish in the additive exponent. Under the arrow product the first shift $-y/N$ becomes $\epsilon\overline{y/N}$ and the second is $-\overline{y/N}$. Thus the box sum is exactly $\tau_N$ on the two factors, by the primitive split naming and flip formulas. At other places $\gamma$ acts trivially. Undoing the flip on the preceding translations gives two translations with weight $\bar\beta$, up to phases. This proves the claimed single-pair allowance, with common scalar, denominator dividing $B^2$ and ordinary coefficient sum at most one. The residue sum itself is inside $\tau_N$ and is charged only when expanded at the end of §4.

In this version the single-pair allowance can thus be replaced by the displayed frame properties and the underlying finite model identities. The construction of the graded frame and the Weil model still enters.
