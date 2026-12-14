# The two parity grounds at a high cutoff

## 1. Statement

Use the canonical zero sum and the native pole-neutral spaces of Schur §1. The source definitions are [BoundaryFlatFiniteSpace](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/BoundaryFlatFiniteSpace.lean), [CanonicalPoleNeutralCarrier](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/CanonicalPoleNeutralCarrier.lean) and [BoundaryFlatFiniteWeil](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExceptionalZero/BoundaryFlatFiniteWeil.lean). For aperture $L>0$, degree at most $K$ and parity $\sigma=\pm1$ under $t\mapsto L-t$, take real trigonometric polynomials in the frequencies $2\pi j/L$ with endpoint derivatives of orders $0,1,2$ zero and $F_f(\pm1/2)=0$, where

$$
 F_f(z)=\int_0^L f(t)e^{-zt}\,dt,\qquad
 W(f)=\sum_z m_z F_f(z)\overline{F_f(-\bar z)} .
$$

Here $z=\rho-1/2$ ranges over the distinct centered nontrivial zeta zeros with multiplicities $m_z$. Use the physical $L^2$ norm. Real and complex extrema agree. Indeed the matrix kernel obtained by pairing conjugate zeros is real and is symmetric by the symmetry under negation. Equivalently the form on $f_1+if_2$ is the sum of its values on its real and imaginary parts. The parity and vanishing constraints are invariant under conjugation.

**Hypothesis.** One quadruple $\{p,\bar p,-p,-\bar p\}$, with $p=\delta+i\gamma$, $\delta,\gamma>0$, has multiplicity $m$ at each member. For every other zero $|\Re z|\le b<\delta$. This is a conditional analysis of one possible zero configuration. No existence of such a quadruple is asserted.

Let $E_\sigma(L,K)$ and $U_\sigma(L,K)$ be the bottom and top Rayleigh values. Fix $\eta>0$ and $A\ge1+\eta$. Uniformly for integer $L^{1+\eta}\le K\le L^A$, define

$$
 a_p=\frac{(p-1/2)^2}{2p(p+1/2)^2},\qquad
 B_p=\frac{|p-1/2|^2}{2\delta|p+1/2|^2},\quad
 h_p=\sqrt{B_p^2-|a_p|^2}>0,\qquad
 T(L)=\Re(e^{i\gamma L}a_p).
$$

Then as $L\to\infty$,

$$
 \boxed{\begin{aligned}
 e^{-\delta L}E_\sigma(L,K)
 &=m\left(\sigma T(L)-\sqrt{T(L)^2+h_p^2}\right)+O(L/K),\\
 e^{-\delta L}U_\sigma(L,K)
 &=m\left(\sigma T(L)+\sqrt{T(L)^2+h_p^2}\right)+O(L/K).
 \end{aligned}} \tag{1}
$$

There is precisely one eigenvalue on either side at this scale in each parity. All the remaining eigenvalues after scaling are exponentially small. In particular **both grounds are negative** throughout the late range. The lower parity switches periodically to leading order. Section 5 establishes exact negative ties at a degree held fixed across a short interval, and relative near ties of order $L^{-7}$ for the literal moving cutoff $\lceil L^4\rceil$. Section 6 proves **at least one exact negative tie at that moving degree in every six successive late half-periods**.

## 2. A rank-two approximation in operator norm

Write $\Omega=2\pi K/L$ and $S=\sum_z m_z|z|^{-2}<\infty$. The number of zeros with multiplicity up to modulus $1+2\Omega$ is at most $S(1+2\Omega)^2$. When $|\Re z|\le b$ the individual product of transforms is bounded by $L e^{bL}\|f\|_2^2$, by Cauchy–Schwarz with opposite real exponents. Above that modulus integrate by parts once, using the zero endpoints and $\|f'\|_2\le\Omega\|f\|_2$ by Parseval. The product is bounded by $L e^{bL}\Omega^2 |z|^{-2}\|f\|_2^2$. Thus the scaled remainder has operator norm at most

$$
 S L\big((1+2\Omega)^2+\Omega^2\big)e^{-(\delta-b)L}. \tag{2}
$$

This treats possible resonances on the Fourier band without estimating a singular denominator there.

Parity gives $F_f(-z)=\sigma e^{zL}F_f(z)$. For real $f$ the distinguished contribution is exactly $4m\sigma\Re(e^{pL}F_f(p)^2)$. Embed the parity space isometrically into the real Hilbert space $\mathcal H=L^2(0,\infty)$ by $v(t)=\sqrt2 f(t)$ on $(0,L/2)$ and zero beyond. Denote the image of the constrained space by $Y_{\sigma,L,K}$, and its orthogonal projection by $\Pi$. Complex-valued testing functions are paired with real $v$ by integrating their ordinary product. For $\Re q>0$ put

$$
 H_q(t)=e^{-qt},\qquad
 H_{q,L}^{\sigma}(t)=
 \mathbf1_{(0,L/2)}(t)\big(e^{-qt}+\sigma e^{-q(L-t)}\big).
$$

Then $\sqrt2 F_f(q)=\int vH_{q,L}^\sigma$ exactly. Also $\|H_{q,L}^\sigma-H_q\|_2=O_q(e^{-(\Re q)L/2})$. The parity relation makes one pole constraint sufficient. Put $H=H_{1/2}$, so $\|H\|=1$, and

$$
 u+iw=H_p-\frac{1}{p+1/2}H,\qquad u,w\perp H .
$$

Since $\int v H_{1/2,L}^\sigma=0$, one has uniformly

$$
 \sqrt2 F_f(p)=\langle v,u\rangle+i\langle v,w\rangle+
 O_p\big((e^{-\delta L/2}+e^{-L/4})\|v\|\big).
$$

Combining this with (2) yields on the actual space

$$
 e^{-\delta L}W(f)=
 2m\sigma\Re\left(e^{i\gamma L}
    (\langle v,u\rangle+i\langle v,w\rangle)^2\right)
 +O(e^{-cL})\|v\|^2 \tag{3}
$$

for any sufficiently small $c>0$ depending on the gap and $p$. All constants may depend on $A$ and the zero data. The error is a uniform bound on the self-adjoint operator norm, since the quadratic bound holds for every $v$.

## 3. Restoring the endpoint conditions and the pole

We prove both a rate for the Gram approximation and a stronger rate for changing the cutoff by one. In formulas below $L$ is large and $K/L\to\infty$.

On the half interval use the orthonormal basis $e_j=2L^{-1/2}\cos(2\pi jt/L)$ in the even case and $e_j=2L^{-1/2}\sin(2\pi jt/L)$ in the odd case, $j\ge1$. In the even case also use $e_0=\sqrt{2/L}$. Write $P_K$ for Fourier truncation through $K$ on the half interval, extended by zero. By periodicity and parity only orders $0,2$ need enforcement in the even case and only order $1$ in the odd case. Let $J_+=\{0,2\}$, $J_-=\{1\}$. In the Fourier coordinates take the constraint rows for $s\in J_\sigma$ to be

$$
 R_s(j)=K^{-1/2}d_j(j/K)^s,\qquad
 d_j=1\ (j\ge1),\quad d_0=1/\sqrt2 ,
$$

with $0^0=1$. They are nonzero scalar multiples of the corresponding jet evaluations at zero. Append the pole row $R_H(j)=\int e_j H_{1/2,L}^{\sigma}$. Write $R$ for the resulting matrix. Then $Y_{\sigma,L,K}$ is exactly its kernel in the truncated space.

For $g=H,u,w$ or the reflected pole $H_{1/2,L}^{\sigma}$ the coefficients satisfy

$$
 |g_j|\ll L^{-1/2}\min(1,L/j),\qquad j\ge1,\qquad |g_0|\ll L^{-1/2}
$$

by the $L^1$ norm and by integration by parts on the half interval, including the endpoint terms. It follows that $\|(1-P_K)g\|^2\ll L/K+e^{-cL}$, including the tail of $g$ outside that interval. The jet Gram tends to $(1/(s+t+1))_{s,t\in J_\sigma}$, which is positive definite by independence of the monomials. The pole row has norm tending to one and its pairing with every normalized jet tends to zero. For the latter, the absolute sum bound gives $O(\sqrt{L/K}(1+\log(K/L)))$. Consequently $(RR^t)^{-1}$ is uniformly bounded in both parities.

For $g=u,w$, the jet pairings in fact obey $|\langle R_s,P_Kg\rangle|\ll\sqrt{L/K}$. For $s\ge1$ this follows by summing $K^{-1/2}(j/K)^s\sqrt L/j$. At $s=0$ only cosines occur. Integrating a second time gives $|g_j|\ll L^{-1/2}\min(1,L^2/j^2)$, since the first endpoint sine term is zero and the endpoint derivatives and the integrated second derivative are bounded. The improved bound follows by summing. The pole pairing is $O(L/K+e^{-cL})$ by orthogonality to $H$ and Cauchy–Schwarz on the omitted Fourier tails. Thus

$$
 \Pi g=P_Kg-R^t(RR^t)^{-1}RP_Kg,\qquad
 \|(1-\Pi)g\|^2\ll L/K+e^{-cL}. \tag{4}
$$

Here coefficient vectors are identified with their basis syntheses. The formula corrects all jets and the pole exactly at vanishing norm cost. By orthogonal decomposition the Gram matrix of $(\Pi u,\Pi w)$ differs from that of $(u,w)$ by $O(L/K+e^{-cL})$ entrywise, because the projection errors enter as a product.

For a qualitative density proof one can also start with a fixed smooth compactly supported function on $(0,\infty)$ perpendicular to $H$. Such functions are dense in $H^\perp$ by subtracting a fixed smooth interior bump with nonzero $H$ pairing. For large $L$ reflect the function with the desired parity. Repeated integration by parts bounds its Fourier coefficients by $C_N L^{-1/2}(1+j/L)^{-N}$, so the truncation converges in norm and each jet error tends to zero. Subtract the minimum-norm jet correction using the jet rows above. Finally subtract a multiple of the same truncated and jet-corrected bump to kill the exact reflected pole. Its denominator tends to the nonzero bump pairing, and the correcting multiple tends to zero.

**Adding one harmonic.** Denote the projections at consecutive cutoffs by $\Pi_K,\Pi_{K+1}$. Use the same row scalings as at $K$ on the enlarged space, so its constraint matrix is $(R\mid d)$ with $\|d\|=O(K^{-1/2})$ by the jet formulas and $|(R_H)_{K+1}|\ll\sqrt L/K$. The additional line orthogonal to the old kernel is spanned by

$$
 z=(-R^t(RR^t)^{-1}d,\,1).
$$

For $g=u,w$ its pairing with $z$ is bounded by $|g_{K+1}|+O(\|RP_Kg\|\|d\|)=O(\sqrt L/K)$ in the polynomial range. Since $\|z\|\ge1$, the increment of each Gram entry is $O(L/K^2)$.

## 4. Explicit extrema

Let $G$ be the real Gram matrix of $u,w$ and $G_K$ the one after projection. Direct integration yields

$$
 \int_0^\infty(u+iw)^2=
 \frac1{2p}-\frac1{(p+1/2)^2}=a_p,\qquad
 \int_0^\infty|u+iw|^2=
 \frac1{2\delta}-\frac1{|p+1/2|^2}=B_p .
$$

Thus $\det G=(B_p^2-|a_p|^2)/4=h_p^2/4$. The ratio $|a_p|/B_p=\delta/|p|<1$ proves strict positivity. For $\theta=\gamma L$ put

$$
 M_\theta=
 \begin{pmatrix}
 \cos\theta&-\sin\theta\\
 -\sin\theta&-\cos\theta
 \end{pmatrix}.
$$

Let $X:\mathbb R^2\to Y_{\sigma,L,K}$ have columns $\Pi u,\Pi w$. The leading operator in (3) is $2m\sigma XM_\theta X^t$, whose two nonzero eigenvalues are those of $2m\sigma G_K^{1/2}M_\theta G_K^{1/2}$. Replacing $G_K$ by $G$ gives half trace $m\sigma T(L)$ and determinant $-m^2h_p^2$. The quadratic formula gives (1). Indeed the trace and determinant are smooth in the Gram entries and the discriminant stays bounded away from zero uniformly in phase. The exponentially small perturbation changes any ordered eigenvalue by at most its norm by min–max. This also proves that the two extrema are simple in each parity and every other scaled eigenvalue is $O(e^{-cL})$.

More explicitly, $e^{-\delta L}E_\sigma$ has lower and upper limiting values $-m(B_p+|a_p|)$ and $-m(B_p-|a_p|)$, respectively. The top has lower and upper limiting values $m(B_p-|a_p|)$ and $m(B_p+|a_p|)$. These statements hold for real apertures and any allowed choice of $K(L)$. The phases attaining the endpoints recur arbitrarily late. The signed difference is

$$
 D(L,K):=e^{-\delta L}(E_+(L,K)-E_-(L,K))
       =2m|a_p|\cos(\gamma L+\arg a_p)+O(L/K). \tag{5}
$$

For depths defined as minus the bottom, reverse this sign.

## 5. Exact ties at a fixed degree and near ties at the moving degree

For each sufficiently large positive integer $n$ put

$$
 x_n=(\pi/2+n\pi-\arg a_p)/\gamma,\qquad
 I_n=[x_n-\pi/(2\gamma),x_n+\pi/(2\gamma)].
$$

Choose a single integer $K_n\asymp x_n^4$, for instance $\lceil x_n^4\rceil$, throughout $I_n$. The ground values are continuous in $L$ there. In Fourier coordinates the constraint matrices have continuous entries and constant full row rank by §3. Hence their kernel projections are continuous. For this fixed finite degree the zero sum matrix is continuous on the compact interval. One can use the integration-by-parts bound in §2 on the constrained images, or include the bounded endpoint terms on the full Fourier space, obtaining a uniformly summable tail by $S<\infty$. Compressing and padding by zero preserves the negative bottom. This justifies continuity without a continuous choice of eigenvectors.

At the two endpoints of $I_n$ the signs of $D(L,K_n)$ are opposite by (5), so an **exact tie** occurs in each interval. Both tied values are negative. Every tie in $I_n$ satisfies $L=x_n+O(x_n^{-3})$ by (5) and $|\sin t|\ge2|t|/\pi$ for $|t|\le\pi/2$. In particular both scaled grounds there equal $-mh_p+O(x_n^{-3})$. With these fixed degrees one can bracket at $x_n\pm Cx_n^{-3}$ for a sufficiently large constant $C$, independently of $n$ for a fixed choice of comparison constants in $K_n\asymp x_n^4$.

For the [literal moving degree](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/OriginalDetectorFourierPrerequisites.lean#L26) $N(L)=\lceil L^4\rceil$ the endpoint signs are the same as above, but $L\mapsto D(L,N(L))$ is only piecewise continuous. At a transition $L^4=K$ the value uses $K$ and the right limit uses $K+1$. The last estimate of §3 and the smooth dependence of the two eigenvalues on the Gram entries give

$$
 |D(L,K+1)-D(L,K)|\ll L/K^2+e^{-cL}\ll L^{-7}. \tag{6}
$$

Only finitely many transitions occur per interval. Either the difference vanishes on a piece or a transition bridges zero, including the case of a zero one-sided limit. In the latter case the actual value at the transition is within the jump bound of zero. It follows that every late $I_n$ contains $L_n=x_n+O(x_n^{-3})$ with

$$
 \boxed{e^{-\delta L_n}|E_+(L_n,N(L_n))-E_-(L_n,N(L_n))|
 \ll L_n^{-7}.}
$$

As both scaled depths are uniformly bounded below by a positive constant, this is a relative near tie. The unscaled gap need not tend to zero. The jump estimate alone leaves open whether every crossing could be skipped. The two parities have different first-order corrections, which preclude this possibility.

## 6. Exact moving-degree ties by the first correction

Set $q=L/K$ and $d=u(0)+iw(0)=(p-1/2)/(p+1/2)$, with the values taken from the continuous half-line functions. Write $d_0=(\Re d,\Im d)^t$. We will use the stronger Gram expansion

$$
 G_K=G-q c_\sigma d_0d_0^t+o(q),\qquad
 c_+=9/16,\qquad c_-=4/\pi^2 . \tag{7}
$$

The expansion holds uniformly for the polynomial range of cutoffs. The two losses are computed on the same pair $u,w$.

### 6.1 Fourier tails and jet costs

For either $g=u,w$, use the orthogonal decomposition in (4). The bilinear Gram loss for $g,\tilde g$ equals the omitted-tail pairing plus $(RP_Kg)^t(RR^t)^{-1}RP_K\tilde g$. The pole component of each row evaluation vector is $O(q)$, and the inverse row Gram tends to the block diagonal inverse with the jet matrix of §3 and the scalar one. Thus only the leading jet components of order $\sqrt q$ contribute through the second term.

For the even basis the omitted squared norm is $O(q^3+e^{-cL})$ by the second derivative bound. By absolute convergence of the cosine series at zero,

$$
 R_0P_Kg=\frac{\sqrt L}{2\sqrt K}g(0)+O(q^{3/2}),
 \qquad R_2P_Kg=O(q^{3/2}).
$$

The first error follows by summing $O(L^{3/2}/j^2)$ above $K$ with factor $1/\sqrt K$. The second follows by summing the same bound below $K$ with factor $j^2/K^{5/2}$. The jet Gram limit is $\left(\begin{smallmatrix}1&1/3\\1/3&1/5\end{smallmatrix}\right)$ whose inverse has upper left entry $9/4$. The even loss coefficient is $(9/4)/4$.

For the odd basis, two integrations by parts give

$$
 g_j=\frac{\sqrt L}{\pi j}\big(g(0)-(-1)^jg(L/2)\big)
      +O(L^{3/2}/j^2).
$$

The value at $L/2$ decays exponentially. Since $\sum_{j>K}j^{-2}\sim1/K$, the omitted-tail pairing is $qg(0)\tilde g(0)/\pi^2+o(q)$. The jet evaluation is

$$
 R_1P_Kg=K^{-3/2}\sum_{j=1}^K j g_j
 =\sqrt q\,g(0)/\pi+o(\sqrt q)
$$

since the summed error is $O(q^{3/2}\log(2K))$. The inverse jet Gram tends to $3$, so the odd loss is $(1+3)/\pi^2$. This proves (7).

### 6.2 A missed crossing forces an integer relation

At each $x_n$ put $s_n=\operatorname{sign} T'(x_n)\in\{-1,1\}$. These signs alternate, and $|T'(x_n)|=\gamma|a_p|=\delta h_p$. Work within $L=x_n+O(x_n^{-3})$ and $K\asymp x_n^4$, so $T(L)=O(q)$. The real Gram matrix is specified by its trace $B_p$ and complex combination $a_p=G_{11}-G_{22}+2iG_{12}$. Equation (7) changes these by $-qc_\sigma|d|^2$ and $-qc_\sigma d^2$ respectively, up to $o(q)$. Since $d^2=2pa_p$ and $|d|^2=2\delta B_p$,

$$
 \Re(e^{i\gamma x_n}d^2)=2T'(x_n),\qquad
 B_p|d|^2-\Re(\bar a_p d^2)=2\delta h_p^2 .
$$

Accordingly $4\det G_K=h_p^2-4qc_\sigma\delta h_p^2+o(q)$. The squared trace term inside the square root is $O(q^2)$. Inserting these quantities in the exact two-dimensional eigenvalue formula of §4 yields

$$
 e^{-\delta L}E_\sigma/m
 =\sigma T(L)-h_p+2qc_\sigma(\delta h_p-\sigma T'(x_n))+o(q).
$$

Consequently

$$
 D(L,K)/m=2T'(x_n)\big(L-x_n-2q c_{-s_n}\big)+o(q). \tag{8}
$$

Suppose that the moving degree skips an exact tie in $I_n$. Section 5 then gives a transition point with $L^4=K$ an integer, $L=x_n+O(x_n^{-3})$ and $D(L,K)=O(L^{-7})$. By (8) and $q=L^{-3}$, this forces

$$
 K=x_n^4+8c_{-s_n}+o(1). \tag{9}
$$

The two additive constants alternate between $9/2$ and $32/\pi^2$. If six consecutive half-periods skipped a tie arbitrarily late, take the fifth forward difference across their six integers. It is an integer. The $x_n^4$ term disappears because $x_n$ is affine in $n$. The alternating part has fifth difference of magnitude

$$
 16\left|9/2-32/\pi^2\right|=72-512/\pi^2\in(20,21),
$$

using $3.14<\pi<22/7$. The six errors contribute $o(1)$ in total, a contradiction. This proves the claimed exact moving-degree ties. In particular there are unboundedly many, each with a common strictly negative ground. The statement allows an individual crossing to be missed.

### 6.3 How frequent are the exact ties?

Write $x_n=\alpha n+\beta$, $\alpha=\pi/\gamma>0$. If any nonconstant coefficient of $x_n^4$ is irrational, **the intervals containing an exact moving-degree tie have natural density one**. If all those coefficients are rational, every sufficiently late interval of the parity with additive constant $32/\pi^2$ contains an exact tie. Hence the lower density is at least one half in all cases. These conclusions concern the indices of intervals, without counting how many ties a given interval contains.

For the rational case, $\alpha^4$ and $4\alpha^3\beta$ are rational, so $\beta/\alpha$ is rational and the constant coefficient $\beta^4$ is rational too. The fractional parts of $x_n^4$ then lie in a fixed finite rational grid. Adding the irrational $32/\pi^2$ leaves this grid at positive distance from the integers, contradicting (9) for every sufficiently large skipped interval on that parity.

Here is a short differencing argument for the other case. On each index parity put $P(j)=x_{2j+r}^4+8c_{-s_r}$, $r=0,1$, taking $s_r$ from the alternating rule. This polynomial still has an irrational nonconstant coefficient, since the inverse affine substitution has rational coefficients. For every fixed nonzero integer $h$ the averages of $e^{2\pi i hP(j)}$ tend to zero. To prove this, split into residue classes modulo a common denominator of the rational coefficients above the highest irrational degree. In the new integer variable their nonconstant terms have integer coefficients, so they disappear from the exponential. The remaining leading nonconstant coefficient is irrational. In degree one use the geometric sum. In larger degree write $z_j$ for the unit complex exponential and replace its average by that of $H^{-1}\sum_{l=1}^H z_{j+l}$ at an error $O(H/N)$ over $N$ terms. By Cauchy–Schwarz the squared limiting upper modulus is at most $1/H$, since the off-diagonal correlations are averages with an irrational leading coefficient of degree one less. Let $H$ tend to infinity.

Finally the nonnegative polynomial $H^{-1}|\sum_{l=1}^H e^{2\pi i lP(j)}|^2$ has mean tending to one by those exponential estimates. On skipped indices it is at least $H/2$ eventually for each fixed $H$, by (9). Their upper density is at most $2/H$ on each parity, hence zero. This last step avoids any uniform equidistribution assertion for shrinking targets.

## 7. A finite leading set and the scope of the comparison

Suppose instead that finitely many distinct $p_j=\delta+i\gamma_j$, $\gamma_j>0$, share the largest displacement, with the same strict gap below them. Form $u_j,w_j$ as in §2. Their joint real Gram matrix $G$ is positive definite. Indeed a real relation among these functions would give a complex linear relation among the exponentials with distinct exponents $p_j,\bar p_j,1/2$. Continuity and differentiation at zero give an invertible Vandermonde system. The scaled spectrum away from zero, up to $O(L/K)$, is the spectrum of

$$
 2\sigma G^{1/2}\operatorname{diag}_j(m_j M_{\gamma_j L})G^{1/2}.
$$

The proofs of (2)–(4) apply to this finite list and the positive definite square root is Lipschitz on a compact set bounded away from singularity. For the latter fact solve $A^{1/2}X+XB^{1/2}=A-B$ in the two orthonormal eigenbases with $X=A^{1/2}-B^{1/2}$. The denominators are bounded below uniformly. There is one positive and one negative eigenvalue per quadruple by congruence, uniformly separated from zero by compactness of the phase torus. The matrix formula alone does not force the single-frequency switching law in (5).

The comparison in this paper always uses the same $L$ and the same cutoff in both actual pole-neutral spaces. It concerns the unshifted ground energies. It makes no claim that a tied ground is a first crossing for a prescribed detector shift, that either parity wins on an independently chosen predecessor, or that a fixed-degree tie automatically occurs at the moving degree. The hypothesis on the zeros remains essential to the error estimate (2). These are paper deductions without a Lean verification.
