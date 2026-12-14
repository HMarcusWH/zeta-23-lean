# Ordinary one-jet bound by a local mean on the moved lattice

## 1. Statement and lower inputs

This proves the operator estimate used in Gauge §6 from the cyclic CM-generator input and the standard Heisenberg model. The uniform estimate after arbitrary finite movement comes from an $L^2$ mean on a complex torus. It avoids a separated Gaussian sum, a global theorem intertwining conjugation with the Weil action, and an a priori supremum bound after movement.

The reference is the Alpöge / Claude / Anthropic arithmetic port, `HMarcusWH/zeta-23-lean` at `d50f2d2131e7ea8579773dffb3b2b1ada46a4101`. Paths are relative to `Zeta23Arithmetic`. Use the notation of Marked §5. Put $J=N_1$, $f=[E:K]\le J$, $h=nn'$ for an arrow of ranks $n,n'$ and $D=fh$. Use $L_f=\widehat{\mathcal O}_E^h$, $r(\gamma)=\sqrt{2\pi/\sqrt d}\,\Phi(\gamma)$, and $a(\gamma)=\alpha^{-1}\gamma$ in the finite adeles. Here $d$ is the fixed quadratic conductor. The Fock function of a finite vector $v$ is written $F_v$. Its invariant absolute value is
$$
 H_v(z)=|F_v(z)|\exp(-\|z\|^2/2).
$$
A translation $\rho(a(\gamma))$ carries $F_v$ to $\mathcal U_{-r(\gamma)}F_v$, up to a phase, so its invariant absolute value is translated by $-r(\gamma)$. Every finite vector has an open finite-adelic stabilizer and is a real vacuum, with entire $F_v$. These are the standard model conventions of `Lib/Weil/Construction/FockThetaFunctions` and `Lib/Weil/Fock/EntireTheta`. The jet $T_s v$ is the Taylor series of $F_v(sz)$.

We retain the following lower source assertions.

1. For the normalized vacuum $v_0=\mathrm{vacuumScale}^h\mathrm{vac}$, all $\sigma\in\operatorname{Aut}(\mathbb C/K)$ and finite $x$,
$$
 |\sigma(F_{\rho(x)v_0}(0))|\le M_0=\exp(C J^2h).
 \tag{1}
$$
This is the rank-one assertion in `New/Curve/ConjugateGenerator.exists_isJetConjugate_generator` multiplied over the coordinates, as in `New/Curve/IntegralVacuum.norm_intVacuum_le`.
2. The other assertion of the same generator lemma gives a nonzero cyclic vector $v_*$ with $F_{v_*}(0)=1$. For each such $\sigma$ there are a finite vector $v_*'$, an adele $\beta$ acting by the same scalar on the $h$ coordinates, and $t$ with $|t|^2=1/\Omega$, $\Omega=\mathrm{bigOmega}(s)$, such that
$$
 \sigma(T_{\mathrm{per}}\rho(x)v_*)=T_t\rho(\beta x)v_*'
 \quad\text{for all finite }x.
 \tag{2}
$$
Here and below the fixed permutation of places in `IsJetConjugate` is suppressed by reindexing. The symbol $\mathrm{per}$ is `jetScale`. Neither (1) nor (2) includes a bound on a moved vacuum.
3. We use the finite translation law
$\rho(x)\rho(y)=\psi_0(\bar y\cdot x/2)\rho(x+y)$,
the self-duality of the integral lattice for $\psi_0$, the normalized vacuum expansion (16) of Marked, and covariance of finite translations under unitary movement. Compare `Lib/Weil/Construction/FiniteHeisenberg`, `FiniteVacuum` and `Projections`. All translations in this note are in the finite factor. Normalizing a translation changes it only by a root of unity.

**Result.** For a single finite translate of $v_0$ moved by a finite unitary element, let $G$ denote its Taylor series at scale $c\,\mathrm{per}$. Include also the determinant characters of the project pair action. Put $u=\log(|\sigma c|^2/\Omega)$ with $c\ne0$. Let $\lambda_{\tau i}=\sum_{i<a<n'}\kappa_\tau(a)$ for $0\le i<n$, with the ranks fitting as in Gauge. For every integer $L\ge1$ the ordinary conjugate Schur jet has squared operator norm in the Weyl metrics bounded by the exponential of
$$
 2c_0(Jh+1)^2+2D\log(2L+2)
 +\sum_{\tau,i}\left(\frac{\lambda_{\tau i}}{L}
      +\log(\lambda_{\tau i}!)+u\lambda_{\tau i}\right),
 \tag{3}
$$
where $c_0=\mathrm{Parameters.c}\ge C+2d+6$ by `New/Data/AdmissibleData`. Thus $L=a+1$ gives the actual single-arrow cost of Gauge §6. The estimate holds for every complex field automorphism. If $\sigma$ induces the other embedding of $K$, compose it with complex conjugation on the output. The resulting automorphism fixes $K$ and the ordinary norms are unchanged since the Weyl Gram matrices are real.

## 2. Passing from a cyclic orbit to the translated vectors

The scale $t$ is nonzero by positivity of $\Omega$. The map $v\mapsto T_t v$ on the finite part is injective. Indeed a zero Taylor series gives zero entire function. Rational translations then force all finite translates to have zero entire function by density of $a(E^h)$ and local constancy in the finite variable. Evaluation on the real and finite components determines the original section. Therefore (2) defines an additive $\sigma$-semilinear map $A$ on the whole finite part by sending $\rho(x)v_*$ to $\rho(\beta x)v_*'$. A linear dependence maps to zero by applying (2) to its Taylor series. We have
$$
 \sigma(T_{\mathrm{per}}v)=T_t Av,\qquad
 A\rho(x)=\rho(\beta x)A .
 \tag{4}
$$
For the second identity we must check the central phases. For $h\ge1$ choose $y$ with a single sufficiently divisible positive integer in its first coordinate, so $\rho(y)$ fixes $v_*$ and $\rho(\beta y)$ fixes $v_*'$. Compare (2) at $x+y$ and $x$. Both vectors are nonzero and the translation law gives
$$
 \sigma\psi_0(z)=\psi_0(\bar\beta\beta z)
 \quad\text{for every finite adele }z,
 \tag{5}
$$
since $z=\bar y\cdot x/2$ ranges over all finite adeles. This proves (4) on the generators. Taking annihilators of $\widehat{\mathcal O}_E$ in (5) shows $\bar\beta\beta$ is a finite integral unit at every place. Indeed its inverse image of the integral lattice under multiplication is the integral lattice, which forces valuation zero componentwise. Thus $\beta$ is an idele, with inverse $\bar\beta/(\bar\beta\beta)$. For $h=0$ the assertion is scalar and requires no $\beta$.

It follows already that $H_{Av_0}(z)\le M_0$ everywhere. Evaluate at $z=-r(\gamma)$ by translation, choosing $x$ with $\beta x=a(\gamma)$. Equations (1) and (4) give the bound there, and these real vectors are dense by rational approximation in an embedding basis. This uses continuity only of the transformed entire function.

## 3. Orthogonality after movement

For a compact open finite lattice $U$ commensurable with $L_f$, put
$$
 \Lambda_U=\{r(\gamma):a(\gamma)\in U\}.
$$
These are mutually commensurable full real lattices by clearing denominators and applying the Chinese remainder theorem. The function $H_v$ is periodic under the lattice of any compact open stabilizer of $v$. More generally the same holds when each shift acts by a scalar of absolute value one. On finite vectors define the squared mean norm by averaging $H_v^2$ on any such period torus and use polarization for mixed means. This is well-defined by common refinement, since integrating a periodic function over a finite cover multiplies integral and volume by the same factor. Every finite translation preserves the mean norm. It suffices to realize that translation by a rational one on each of finitely many vectors using density and their open stabilizers. The Gaussian factor makes the squared absolute value transform by ordinary translation. In particular vectors with different unitary eigencharacters for a common translation are orthogonal.

Write $w=Av_0$. For any finite $x,x'$ incongruent modulo $L_f$, the two vectors $\rho(\beta x)w$ and $\rho(\beta x')w$ are orthogonal in this mean. Indeed the integral translations $\rho(y)$ act on $v_0$ by roots of unity, since the finite semicharacter uses only $\psi_0$ and every finite adele has a positive integer multiple in the kernel of that character. Applying (4) transports them to $\rho(\beta y)$ on $w$. The ratio of their eigenvalues on the two translates is, up to inversion, $\sigma\psi_0(\bar y\cdot(x-x'))$ by the commutator and (5), using $\psi_0(\bar z)=\psi_0(-z)$ as in the pinned FiniteHeisenberg file. Some $y\in L_f$ makes this different from one by self-duality.

Now let $g$ be an arbitrary finite unitary movement, $D_g=L_f\cap g^{-1}L_f$, $m_g=[L_f:D_g]$. The projection proof of (16) in Marked applies here for arbitrary $g$. Its local integrality condition at $p$ was used solely for the subsequent $p$-unit conclusion. Absorbing the roots of unity relating normalized and unnormalized translations gives
$$
 A\omega(g)v_0
 =\frac{\sigma\Delta(g)}{m_g}
 \sum_{y\in L_f/D_g}\epsilon_y\rho(\beta gy)w,\qquad |\epsilon_y|=1.
$$
Here $|\sigma\Delta(g)|^2=m_g$. In fact if $\lambda L_f=D_g$ then $\Delta(g)=\chi_{\mathrm{fin}}(\det\lambda)$. Take a power $l$ principal in ideals, generated by $b$ with $|N_{E/\mathbb Q}b|=m_g^l$. The infinite-type formula of Marked §5 expresses $\Delta(g)^l$ as $\prod_\tau\Phi_\tau(\bar b)$ up to a root of unity. Squaring the ordinary modulus after $\sigma$ gives the full norm, as the embeddings above the fixed quadratic embedding are permuted. By orthogonality the squared mean of the sum after scaling is therefore exactly that of $w$, bounded by $M_0^2$. The same mean bound holds after any finite translation by (4). In the pair action the two determinant characters have conjugates of absolute value one. To verify this, take a power of the unitary determinant idele principal in ideals as before. Its generator $b$ has $b\bar b$ a unit in the totally real subfield. Replacing the square of the generator by $b/\bar b$ leaves the squared ideal unchanged and gives norm one under conjugation. The integer-weight formula on this principal ideal has modulus one at every embedding, including after $\sigma$. Compact factors contribute only roots of unity.

## 4. A pointwise estimate independent of the index

For $v=A\rho(x)\omega(g)v_0$, the absolute function $H_v$ has periods $\Lambda_{\beta g L_f}$ by (4), covariance, and the unit commutation phases scalar on the original vacuum. This lattice has covolume $\pi^D$ for ordinary Lebesgue measure. Indeed $\Lambda_{L_f}$ has that covolume by the unimodularity of $\operatorname{Im}B/\pi$ in Marked §5. Replacing $L_f$ by $\beta g L_f$ preserves the product of the finite local volumes since $\bar\beta\beta$ is a unit and $g$ is unitary. Norms on paired places cancel, and are one at fixed places. The ratio of the two indices over the common intersection is the same at the finite and real lattices by simultaneous approximation, proving the volume assertion.

Every nonzero period has squared norm at least $2\pi/\sqrt d$. For $a(\gamma)=\beta g y$ with $y\in L_f$,
$$
 \sum_c\bar\gamma_c\gamma_c\in\mathfrak D_{E/K}^{-1}
$$
since the finite expression is $\bar\alpha\alpha\,\bar\beta\beta\,\bar y\cdot y$. Its relative trace is a positive real element of $\mathcal O_K$, hence a positive integer. Multiplication by $2\pi/\sqrt d$ gives the squared norm as claimed.

Take $R^2=\pi/(4\sqrt d)$. An open ball of radius $R$ embeds in the period torus. Apply the mean inequality at zero to the entire function $\mathcal U_z F_v$. The Gaussian on the ball costs at most $\exp(R^2)$ in the squared estimate. Since the ball volume is $\pi^D R^{2D}/D!$, we obtain
$$
 H_v(z)\le M_0 e^{R^2/2}\sqrt{D!}\,R^{-D}
 \le \exp\big(c_0(Jh+1)^2\big)=M.
 \tag{6}
$$
For the last inequality use $D\le Jh$, $\log D!\le D^2$ for $D\ge1$, $\log(1/R)\le d+1$, $R^2\le1$ and the stated bound on $c_0$. The estimate uses $J^2h\le(Jh+1)^2$. Thus no growth in the arbitrary index $m_g$ remains. Moving a finite translate through the unitary action is allowed by covariance, so this covers either order.



## 5. From the local mean to both jet estimates

Let $P$ denote the permutation of places in (2), either way round as required by the reindexing. Put $s'=t\,\sigma(c)$, so $|s'|^2=e^u$. By (4), after a scalar of absolute value one, $\sigma G$ is the Taylor series of $F_v(s'Pz)$ for the vector in §4. This statement concerns coefficients. No automorphism has been applied to an analytic limit.

For any polynomial $Q$ in the $D$ entries we have, up to that same scalar,
$$
 Q(\partial)(\sigma G)(0)
 =\int_{\mathbb C^D}
 F_v(Pz)Q(s'\bar z)e^{-\|z\|^2}\,\frac{dV(z)}{\pi^D}.
 \tag{7}
$$
Absolute convergence follows from (6). Integrate first in the angular variables on each product of circles. There the entire series converges uniformly, and a monomial of $Q$ only keeps the identical multi-index. The radial integrals supply the product of the factorials of its exponents. This gives exactly the project convention for `jet`.

Suppose first $L\ge0$, $A\ge0$, and $|Q(y)|\le A e^{w+LR}$ whenever $\|y\|^2\le e^u(2L+2)R$. In (7) take $R=\|z\|^2/(2L+2)$. The resulting Gaussian exponent including (6) is $-\|z\|^2/(2L+2)$. Consequently
$$
 |Q(\partial)(\sigma G)(0)|\le M (2L+2)^D A e^w.
 \tag{8}
$$
For the conjugate of a polynomial jet use the coefficientwise conjugate $\sigma Q$ in this argument. The variable change $y=\sigma z$ in the hypothesis of `New/Rows/MemberKernels.norm_jet_le_of_isAdmissibleComb` is surjective.

For the Schur jet take unit vectors $\xi$ in the source and $\eta$ in the dual target for the Weyl metrics. Put $Q(y)=\eta S_\kappa(y)\xi$. The coefficients defining the rectangular Schur matrix are integral. Thus the left side in (7) is the corresponding coefficient of the conjugate Schur jet by the definition of `schurJet`, or `dotProduct_schurJet_mulVec`.

Here is the finite-dimensional estimate needed for $Q$. Use the algebraic Gram identity from `Lib/Adelic/CuspForms/DeltaForms.PolyRep.schur_conjTranspose_weylGram_schur`,
$$
 S_\kappa(y)^*G_{n'}S_\kappa(y)
 =\prod_\tau\det(y_\tau^* y_\tau)^{d_\tau}
 G_n S_\kappa(y^*y),
 \qquad d_\tau=
 \begin{cases}
 \kappa_\tau(n)&n<n',\\
 0&n=n'.
 \end{cases}
$$
Here $G_n,G_{n'}$ are the Weyl Gram matrices. This is the one rectangular Gram identity retained from the algebraic representation theory. For each $\tau$ let $\rho_{\tau i}$ be the decreasingly ordered eigenvalues of $z_\tau^*z_\tau$. For $y=s'\bar z$ those eigenvalues are multiplied by $e^u$. Square unitary changes act isometrically by the square case of the identity. After diagonalization the Schur matrix on the right is diagonal in the tableau basis, with eigenvalues given by multiplying the diagonal variables in each column. Each column of height $a$ has distinct labels and contributes at most the product of the first $a$ entries. The determinant adds $d_\tau$ columns of full height. There are no intermediate heights $n<a<n'$ by `FitsRanks`. The endomorphism is self-adjoint in the Gram metric by the identity, so its largest eigenvalue bounds its quadratic form, even if the tableau basis is not orthonormal. We obtain
$$
 |Q(s'\bar z)|^2\le\prod_{\tau,i}(e^u\rho_{\tau i})^{\lambda_{\tau i}},
 \qquad \sum_{\tau,i}\rho_{\tau i}=\|z\|^2.
$$
For $L\ge1$ and any nonnegative integer $r$, the exponential series at $x=\rho L/(L+1)$ gives
$$
 \rho^r\le r!(1+1/L)^r e^x\le r!\exp(r/L+x).
$$
Hence (8) applies with $A=1$ and
$$
 2w=\sum_{\tau,i}
 \left(\log(\lambda_{\tau i}!)+\lambda_{\tau i}/L+u\lambda_{\tau i}\right).
$$
Taking the supremum over the two unit vectors and squaring proves (3). All arguments include degree zero using $0^0=1$. In dimension zero the integral means evaluation at zero.

For a finite combination of translated vacua with coefficients $b_i$ satisfying $\sum_i|\sigma b_i|\le B$, the triangle inequality inserts $B$ in (8) and $B^2$ in the squared estimate (3). This is exactly the ordinary coefficient hypothesis in `New/Seesaw/AdmissibleComb`. The remaining integrality clauses there are unused.

## 6. Scope of the proof

The derivation proves the two ordinary estimates of `Parameters.norm_jet_le_of_isAdmissibleComb` for the project pair action at nonzero scale, conditional on the explicit lower inputs in §1 and the algebraic Gram identity in §5. In particular it uses neither the semilinear **Weil** intertwining assertion in `New/Curve/ConjugatesOfJets` nor the result in `MemberKernels` as a premise. The elementary semilinear **translation** identity (4) suffices because the transformed finite expansion is orthogonal on a common period torus. The lower CM conjugation and normalization theorem (1)–(2), the standard model, its finite vacuum coefficient, and the Gram identity still have to be supplied if one requires independence from the pinned arithmetic source. This note proves no nonordinary bound and makes no Lean build claim.
