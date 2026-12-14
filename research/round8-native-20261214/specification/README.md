# Zeta23 — native construction of the Round 8 closure

**Version:** 2026-12-14, native reconstruction specification.  
**Scientific status:** the exact-prefix analytic reduction and theta-to-band argument are written mathematics. The tensor construction is an explicitly attributed, source-complete *formalization work plan*, not a newly reconstructed or kernel-verified proof of its major lemmas. The complete implication below is conditional until those lemmas have native proofs. No RH or Step 4 admission is made.  
**Repository:** HMarcusWH/zeta-23-lean. No repository files were changed in preparing this specification.

## A. Decision and scope

There are three different claims:

1. Native source-specific analytic results: prove the actual repaired source energy and matrix-compression exponent without RH. These are independently useful and can enter a separately qualified supporting scope before the tensor construction is done.
2. A native, attributed reconstruction of the printed tensor comparison route: prove the actual low-level mathematics of the four ERH interfaces in this repository; do not assume them, import a final RH endpoint, or relabel them as native merely because they have local names. This is the intended closure route in this specification.
3. An independent proof that does not use that tensor argument at all. The independent spectral-only supplier remains open; (2) is not evidence that (3) is proved.

Here “native” means that every dependency of the terminal root is a kernel-checked theorem from the pinned standard library or an admitted local proof, with its source provenance. It does not mean that mathematical ideas derived from OpenAI's papers become original Zeta23 discoveries. Do not copy an externally proved final RH term, or import an upstream theorem that is equivalent to RH as an unproved premise.

The complete argument, with every nonclassical dependency marked, is in §§B–F and the two verbatim proof appendices `proofs/01-Exact-Energy-and-Gram.md` and `proofs/02-Theta-Bridge.md`. Section G and `verification/WORK_PACKAGES.json` specify the native build. The original source proofs for the tensor obligations are retained in `sources/` (three supplied PDFs and the pinned Geom TeX source); they are the proof text to reconstruct. This packet does **not** substitute a short summary for a proof of those large theorems. In particular it does not pretend that ERH §§6–20 or ACH A.1 have been independently rederived here. Reproducing all of their arguments in Lean is substantive new work.

### Exact source baseline

Read-only GitHub inspection on 14 December 2026 found:

| Ref | SHA / state |
|---|---|
| PR 333 head | `3dc1cc3f0bceb11f34ac222ca4088a6de350395b`, draft/open |
| PR 340 head | `da429f767bc4bad8d815f7aed2b85982ad15f237`, draft/open |
| PR 340 / PR 333 common ancestor | `600018f35a5da7b1c6d51570ea089be75bc88ec0` |
| PR 340 relative to PR 333 | diverged; 12 commits ahead, 2 behind |
| Historical audited Bridge | `22f55b2e145b5b2c665d023a842163ef700ed67e` |
| Host Lean | `leanprover/lean4:v4.33.0-rc2` |
| Host Mathlib | `51e6992efd06126df61a496bebf8f49482a4e129` |
| Printed external source | `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` |
| Round 8 archive | SHA-256 `44819fe9eb8e542a9920c09bf296e84bc58f7d61fc465463900066bba8b64f45` |

The exact refs are observations, not a claim that CI passed. Use a new isolated research branch and reconcile the two reviewed PR333 successor commits before a combined integration; preserve both histories. Do not rebase or force-push shared PRs. Verify latest refs immediately before integration. Read `AGENTS.md`, `docs/CURRENT_STATE.md`, `docs/AGENT_GUIDE.md`, the active source policies and fixture contracts at that actual checkout. Do not use the historical branch as a substitute for the current one. The full PR340 tree listing returned 10,259 paths, not truncated; this work inspected the relevant files, not all contents of that tree.

## B. Mathematical terminal and separation of dependencies

Use the existing `Zeta23.OPICATerminal.displacement` (supremum of absolute real-part deviations of the actual nontrivial zeta zeros, with 0 adjoined), denoted by $\Delta_\zeta$. By reflection, $\Theta=1/2+\Delta_\zeta$, where $\Theta$ is the supremum of the real parts of nontrivial zeros in the open strip. In Lean, reuse the existing carrier and its conversions; do not introduce a second zero set unless a bidirectional equivalence is proved.

Existing verified-source statements (fresh qualification still required on the eventual integrated revision):

- `Zeta23/OPICATerminal/DisplacementCore.lean`: `displacement_nonneg`, `displacement_le_half`, `displacement_bound`, `exists_right_zero_of_lt_displacement`.
- `Zeta23/Step4Compression/Common/Displacement.lean`: `displacement_zero_iff_stock_rh : displacement = 0 ↔ RiemannHypothesis`.
- `Zeta23/Step4Compression/Native/S5/LongRateComplete.lean`: `long_mobius_quotient_exact_rate` for the *different existing long quotient*, and conditional cofinal/strict-contraction RH receivers. This is not a definition of the new repaired parity energy.

**Terminal proof.** Suppose $\Delta_\zeta>0$. By `exists_right_zero_of_lt_displacement` with $\theta=1/2$, fix $\rho=\beta+i\gamma$ in the actual carrier with $\beta>1/2$. Sections D and E give, at arbitrarily large scales, one regular prime-excess family and one fixed common pair of tensor functionals. Section E's lower construction and upper inequality then contradict one another on the same admissible family. Hence $\Delta_\zeta=0$ by nonnegativity. The existing displacement endpoint gives stock Mathlib RH. Separately, Section C and its full proof appendix give the requested energy upper. This endpoint uses no RH premise. The *current specification* is not a completed native implementation of Section E.

The terminal root must be forbidden from importing an unconditional RH/GRH/ERH theorem from elsewhere, from importing the new upper as a premise, or from making the positivity of a hypothetical displacement an axiom. An RH-dependent supporting lemma can exist as an explicitly conditional theorem but cannot be used to establish RH.

## C. Complete source-specific analytic proof (independent of tensor inputs)

The entire detailed proof is Appendix 01. The following assembly makes all targets and normalization choices explicit.

### C1. Exact source, repair and positivity

For $J=2^n$ with $n\ge1$, define $w_d=\mu(d)$ for $1\le d\le J$. For $J<d\le2J$ set the raw weight to $o\mu(d)$ for odd $d$ and $e\mu(d)$ for even $d$. Add $a_J$ on $(J,3J/2]$ and $b_J$ on $(3J/2,2J]$. Outside $1\le d\le2J$ use zero. Here $o,e$ are fixed real parameters; rational parameters give executable exact weights. In particular preserve the frozen rule $(7/16,25/32)$ and half rule $(1/2,1/2)$.

Let $M(x)=\sum_{1\le d\le x}\mu(d)$, $m_1(x)=\sum_{1\le d\le x}\mu(d)/d$, and $m_o$ the odd restriction of $m_1$. (Use $m_1$ rather than $m$ in the shared proof to avoid conflict with the tensor multiplicity scale.) Since $\mu(2r)=-\mu(r)$ for odd $r$, and is zero for even $r$, the raw totals are

$$P=(1-e)M(J)+oM(2J),\quad L=(1-e)m_1(J)+o m_1(2J)+(e-o)m_o(J)/2.$$

Let $H_A,H_B$ be the reciprocal sums over the two tail halves and $D_J=H_A-H_B$. Pair corresponding denominators. Each difference is at least $1/(6J)$; there are $J/2$ terms, so $D_J\ge1/12$. The termwise comparison $3/(J+k)\ge4/(3J/2+k)$ gives $H_B/D_J\le3$, $H_A/D_J\le4$. Solve

$$S=-2(P+2)/J,\quad a_J=(-L-H_B S)/D_J,\quad b_J=(H_A S+L)/D_J.$$

The exact equations are $\sum_d w_d/d=0$, $\sum_d w_d=-2$. The repair is unique. From Möbius divisor inversion, $x m_1(x)=1+\sum_{d\le x}\mu(d)\{x/d\}$ at integer $x\ge1$, so $|m_1(x)|\le1$ (extend stepwise to real $x$). Iterating the parity identity gives $m_o(x)=\sum_{j\ge0}2^{-j}m_1(x/2^j)$, thus $|m_o|\le2$. The uniform weight bound in Appendix 01 §2 applies, with 49 sufficient for each basis source. This step uses no cancellation hypothesis.

Define

$$R_J(x)=1-\sum_{d=1}^{2J}w_d\lfloor x/d\rfloor,\qquad E_J=\sum_{k=1}^\infty\frac{R_J(k)^2}{k(k+1)}.$$

For $1\le x<J+1$, exact-prefix Möbius inversion gives $R_J(x)=0$. Balance gives $R_J(x)=1+\sum_d w_d\{x/d\}$ for all real $x\ge1$; it is bounded for fixed $J$. Its integer period divides $\operatorname{lcm}(1,\ldots,2J)$. At integer arguments the average fractional part of $k/d$ is $(d-1)/(2d)$, hence the residual has zero mean by both repair equations. The same holds for the continuous periodic extension on unit cells. Positivity and summability of the complete energy are immediate from the bounded residual and $\sum_{k\ge1}1/[k(k+1)]=1$.

### C2. Mellin transform and detector

On each unit cell, integration gives $\int_k^{k+1}x^{-2}dx=1/[k(k+1)]$. Thus the full energy is exactly $\int_1^\infty R_J(x)^2x^{-2}dx$. For $\Re s>1$, absolute summation of the indicators $1_{x\ge md}$ gives

$$\int_1^\infty\lfloor x/d\rfloor x^{-s-1}dx=d^{-s}\zeta(s)/s.$$

Put $W_J(s)=\sum_d w_dd^{-s}$. The left side of the residual Mellin identity is holomorphic on $\Re s>0$ (domination on compact subsets, including logarithmic derivative factors); the right side is holomorphic there after removing the pole of $\zeta(s)W_J(s)$ at 1 using $W_J(1)=0$. Therefore

$$\int_1^\infty R_J(x)x^{-s-1}dx=\frac{1-\zeta(s)W_J(s)}s\quad(\Re s>0),$$

where the product at the removable point 1 is $W'_J(1)$, **not** the junk value of Mathlib's zeta at the pole times zero. State the Lean identity off 1 and prove the removable extension separately.

At a fixed right-hand zero $\rho=\sigma+i\gamma$, $\sigma>1/2$, the integral is $1/\rho$. Its support starts at $J+1$. Cauchy–Schwarz with $R_J(x)/x$ and $x^{-\rho}$ gives

$$\frac1{|\rho|^2}\le E_J\int_{J+1}^\infty x^{-2\sigma}dx=E_J\frac{(J+1)^{1-2\sigma}}{2\sigma-1}.$$

Hence $E_J\ge (2\sigma-1)|\rho|^{-2}(J+1)^{2\sigma-1}$, at every scale. The positive constant depends on this fixed zero. This proves that cofinal subpower energy alone suffices for RH, even before proving a matching upper rate. It does not prove that the subpower supplier exists.

### C3. Full energy upper via uniform-height Perron

For $u\ge0$ set $f_J(u)=e^{-u/2}R_J(e^u)$, zero otherwise. The function is in $L^1\cap L^2$. For the convention $\widehat f(t)=\int f(u)e^{-itu}du$, Plancherel and the preceding Mellin identity give

$$E_J=\frac1{2\pi}\int_{\mathbb R}\frac{|1-\zeta(1/2+it)W_J(1/2+it)|^2}{1/4+t^2}dt.$$

If Mathlib uses $e^{-2\pi i u\xi}$, prove the exact substitution $t=2\pi\xi$; do not absorb the factor into an equality.

For $\Theta<1$ and fixed $\sigma_0>\Theta$, Appendix 01 §4 proves $|1/\zeta(\sigma+it)|\le C(2+|t|)^\eta$ uniformly for $\sigma\ge\sigma_0$ and each $\eta>0$. At large height use the zero-free disk around $3+it$, a holomorphic logarithm normalized by the Euler product, Borel–Carathéodory to bound its logarithm on an inner disk, and Hadamard three circles against the Euler-product disk. The resulting sublinear power of $\log(2+|t|)$ in the logarithm gives an arbitrarily small polynomial loss, not a fixed uncontrolled polynomial exponent. Compact bounded-height regions and absolute convergence handle the rest.

For each requested $\varepsilon>0$, set $r=\min(\varepsilon/4,(1-\Theta)/4,1/8)$, $d=r/4$, $\kappa_0=r/8$, $a_0=\Theta-1/2+d$. At $s=1/2+it$, take the sharp cutoff $X_0=N+1/2$, $U=X_0^2$. The truncated kernel gives

$$S_N(s)=\sum_{j\le N}\mu(j)j^{-s}=\frac1{2\pi i}\int_{1-iU}^{1+iU}\frac{X_0^z}{z\zeta(s+z)}dz+O(X_0\log X_0/U).$$

The error is uniform in $t$, from the kernel bound $\sum j^{-1/2}(X_0/j)\min(1,(U|\log(X_0/j)|)^{-1})$. Off $[X_0/2,2X_0]$ it is $O(X_0/U)$; near the cutoff sum the reciprocal distances, using the half-integer gap. The line shifts to $a_0>0$ in a zero-free region; there is no pole at $z=0$ inside, and $1/\zeta$ is holomorphic at $s+z=1$. The vertical contribution is $O(X_0^{a_0}U^{\kappa_0}(2+|t|)^{\kappa_0}\log X_0)$; horizontal contributions are $O(X_0 U^{\kappa_0-1}(2+|t|)^{\kappa_0})$. The inequality $2+|t+v|\le(2+|t|)(1+|v|)$ is needed for arbitrary $t$. Absorb $\log X_0$ in $X_0^{r/4}$, yielding

$$|S_N(1/2+it)|\ll N^{\Theta-1/2+r}(2+|t|)^{r/8}.$$

For the odd restriction $O_N(s)$ use $S_N=O_N-2^{-s}O_{\lfloor N/2\rfloor}$ and its finite iteration. The loss is the convergent geometric sum $\sum_j2^{-j(\Theta+r)}$. Partial summation at $t=0$ yields $M(N)\ll N^{\Theta+r}$. Since $\Theta+r<1$, the Dirichlet series for $1/\zeta$ converges at 1 and vanishes there; its tail gives $m_1(N)\ll N^{\Theta-1+r}$, likewise $m_o$. The exact repair inverse then gives $|a_J|+|b_J|\ll J^{\Theta-1+r}$. Their Dirichlet polynomials cost at most $O(\sqrt J)$ times these magnitudes. This proves the same bound for the actual full $W_J$, including the two repair blocks.

Use the classical convexity estimate $|\zeta(1/2+it)|\ll (2+|t|)^{1/4+1/16}$. The square of the height factor in the energy integral is at most a constant times $|t|^{-3/2+1/8+r/4}\le |t|^{-43/32}$ for $|t|\ge1$. Thus for every $\varepsilon>0$,

$$E_J\ll_{o,e,\varepsilon,\Theta} J^{2\Theta-1+\varepsilon}.$$

If $\Theta=1$, the coefficient cap and exact prefix instead give $E_J\le (1+2JW)^2/(J+1)=O_{o,e}(J)$. That branch is essential; the reciprocal estimate cannot be invoked in a strip to the right of $\Theta$ and left of 1 in this case.

Combine the upper bound with C2, fixing a zero before the limit and then taking the supremum. If $\Theta=1/2$, $\log(1+E_J)\ge0$ supplies the matching lower rate. The conclusion is the unconditional characterization

$$\lim_{n\to\infty}\frac{\log(1+E_{2^n})}{\log 2^n}=2\Theta-1=2\Delta_\zeta.$$

This characterization is not itself a supplier of the upper rate zero.

### C4. Gram proof and matrix transfer

Use the three repaired sources $(o,e)=(0,0),(1,0),(0,1)$, and define $G_J$ by the infinite weighted sum of outer products of their actual residuals. Define $A_J$ by the exact discrete-period covariance (not by a fitted matrix). For $\alpha=(\alpha_0,\alpha_o,\alpha_e)$ set $\beta=\alpha_0+\alpha_o+\alpha_e$, $u=\alpha_o$, $v=\alpha_e$. The linear residual has constant term $\beta$ and prefix $\beta\mu(d)$; this matters for negative coefficients. Covariance of two centered fractional parts is $(\gcd(d,e)^2-1)/(12de)$. To prove it, condition uniform residues modulo the common period on the common residue mod $g=\gcd(d,e)$. By CRT the two quotient residues are independent conditional on that residue, and the variance of a uniform residue $0,\ldots,g-1$ is $(g^2-1)/12$. The Jordan identity $\sum_{q\mid g}J_2(q)=g^2$ then gives

$$\alpha^\top A_J\alpha=\sum_{q=2}^{2J}\frac{J_2(q)}{12q^2}\left(\sum_{r\le2J/q}w_{rq}/r\right)^2.$$

Here the weights are those of the linear combination. Full proof of the numerical constants appears in Appendix 01 §8: in each half-tail and parity class there are at least $J/64$ squarefree and $J/64$ nonsquarefree indices for $J\ge256$; prove this by removing prime-square multiples and counting multiples of 9 and 4. With $n_0,n_1$ the two counts, the identity

$$\min_c\sum_d(t\mu(d)+c)^2\ge t^2n_0 n_1/(n_0+n_1)\ge Jt^2/1024$$

prevents repair constants from hiding the parity directions. Since $\kappa_q=J_2(q)/(12q^2)>1/24$, this gives $J(u^2+v^2)/12288$. On disjoint odd squarefree pairs $q,2q$ for $2J/3<q\le J$, the cofactor squares combine as

$$(\beta\mu(q)+z/2)^2+3z^2/4=(z+\beta\mu(q)/2)^2+3\beta^2/4.$$

There are at least $J/16$ such pairs, and $\kappa_q>1/16$. This gives $3J\beta^2/1024$. The two estimates share terms: take half their sum, not their sum. The exact coordinate identity in Appendix 01 gives $\|\alpha\|^2\le4(\beta^2+u^2+v^2)$. Therefore $A_J\succeq JI_3/98304$. For the other direction, $|B_q|\le W(1+\log(2J/q))$ and $\int_0^1(1-\log x)^2dx=5$ yield $A_J\preceq (12005/2)JI_3$ using the coefficient cap 49 and $\|\alpha\|_1\le\sqrt3\|\alpha\|_2$.

Define $L_J$ as $J\sup_{\alpha\ne0}\alpha^\top G_J\alpha/(\alpha^\top A_J\alpha)$ for $J\ge256$. Prove equivalence with the stated inverse-square-root operator norm if required; the Rayleigh form avoids formalizing matrix square roots on the first implementation path. Positivity of $G_J$ and the conditioning show $L_J\le98304\operatorname{tr}G_J$ and $L_J\ge(2/12005)E_J^{(0)}$. The three scalar exponents then imply the identical compression exponent. No positivity claim is made for an arbitrary feasible family or for all source weights outside this fixed span.

After Section E establishes $\Delta_\zeta=0$, Section C3 supplies $E_J\ll_\varepsilon J^\varepsilon$ for each fixed source. Applying the same bound to the three basis energies and using C4 gives

$$G_J\preceq C_\varepsilon J^{-1+\varepsilon} A_J$$

for all sufficiently large dyadic $J$. This does not imply the old fixed factor-three inequality, a polylogarithmic factor, or that $E_J\to0$. Use $\log(1+E_J)/\log J\to0$ as the exact subpower definition.

## D. Native displaced-zero to regular prime excess: shorter terminal route

The complete archived theta-distance theorem and its original separation/rounding proof are in Appendix 02. This section gives a shorter specialization for the terminal. It is a new presentation/deduction from the archived equations, to be checked as a separate native lemma, not a newly compiled result. It avoids putting the full closed convex hull, L1 duality, and rate identity on the mandatory terminal path. Preserve the full theorem as an optional research root.

### D1. Fixed-zero witness (no Gaussian optimization or rightmost zero)

Fix $\rho_*=\beta+i\gamma$, $\beta>1/2$, with multiplicity $b\ge1$. Reflection and positivity of the real alternating eta series exclude real zeros of zeta in $(0,1)$, so take $\gamma>0$ after conjugation. Choose $0<\delta<\min(10^{-3},(\beta-1/2)/4)$, set $a=1/2-\delta$, $\kappa=\delta/1000$, and choose a sufficiently large **fixed** prime $q$ before the bands, according to the geometric theorem threshold. Use $m=q^u$, $X=m^{1/a}$, $T=\log X$, $\eta=m^{-1+\kappa}$ and $\ell=\log q$. The multiplicity $m$ is not the energy cutoff $J$.

With the actual positive even theta density $\Phi$ normalized as in `Theta.md`, set $p(v)=e^{v/2}\Phi(v)/\xi(1)$. Its bilateral Laplace transform is $P(z)=\xi(1+z)/\xi(1)$; it is a probability density, all exponential moments finite. Let $K=1_{[0,\ell]}*\tfrac12 1_{[-1,1]}$ and

$$B(z)=(e^{\ell z}-1)\sinh(z)/z^2,\quad B(0)=\ell.$$

It is nonzero for $-1<\Re z<0$ and $O_q((1+|\Im z|^2)^{-1})$ in that strip. $K$ is nonnegative, Lipschitz, compactly supported, and its translates by $\ell\mathbb Z$ sum to one. Write $z_\rho=\rho-1$ and define the real trace

$$S(y)=-\sum_\rho d_\rho B(z_\rho)e^{z_\rho y}.$$

The sum is over distinct nontrivial zeros with multiplicity $d_\rho$. The zero count gives local uniform absolute convergence and $|S(t+v)|\le C_q e^{-(1/2-\Delta_\zeta)t+|v|}$ for $t\ge0$. Every zero term is annihilated when integrating against $p$, since $P(z_\rho)=0$.

The elementary division operation on a density $r$ whose transform vanishes at $c$ is

$$D_c r(v)=e^{-cv}\int_v^\infty e^{cu}r(u)du.$$

Because the full integral vanishes, use the negative left tail for $v<0$. The theta double-exponential tail gives $D_c r=O(p)$ whenever $r=O(p)$; integration by parts gives transform $\mathcal L(D_cr)(z)=\mathcal L(r)(z)/(z-c)$. Justification of tails and iteration is in Appendix 02 §1. Apply $b$ divisions at $z_*$ and $b$ at $\bar z_*$ to obtain a real density perturbation $f=O(p)$ with transform $F=P/[(z-z_*)(z-\bar z_*)]^b$. Conjugate symmetry and Fourier uniqueness establish reality; $F(z_*)\ne0$ by exact multiplicity.

Choose fixed sufficiently small $\epsilon_0>0$ so $g=p+\epsilon_0(f-F(0)p)$ satisfies $p/2\le g\le3p/2$ and $\int g=1$. It annihilates all other zero terms. Consequently

$$\int S(t+v)g(v)dv=A_* e^{-(1-\beta)t}\cos(\gamma t+\phi_*),\quad A_*>0.$$

Choose $\mathcal H_u$ as the full closed components of $\cos(\gamma(T-\log s)+\phi_*)\ge1/2$ inside $0\le\log s\le\kappa\log m$. They have fixed log lengths $2\pi/(3\gamma)$ and intervening gaps $4\pi/(3\gamma)$, and count $\gamma\kappa\log m/(2\pi)+O(1)$. All constants are fixed once the zero, $\delta$ and $q$ are fixed. On this whole band,

$$\int S(T-\log s+v)g(v)dv\ge(A_*/2)X^{-(1-\beta)}.$$

The ratio of this lower bound to $\eta$ grows at least as a fixed positive multiple of $X^{\beta-1/2-\delta-a\kappa}$, and the exponent is positive by the chosen $\delta$. Thus for all sufficiently large $u$ it exceeds $4\eta$. No rate uniform over zeros or amplitudes is needed. This is the simplification: it directly supplies the density witness, so the complete convex-hull theorem is not needed to obtain a contradiction for a fixed displaced zero.

### D2. Smoothed prime excess and common fundamental domain

Apply Appendix 02 §§3–5 to this $g$. Their bounds require only that $g$ is a probability with $p/2\le g\le3p/2$ and $\int S_s g\ge2\eta$ simultaneously for the band. Cut and renormalize it at $r_X=\tfrac12\log\log X$, producing $g_0$, and put $W=g_0*K$. The change is $o(\eta)$ uniformly, the period sum and Lipschitz bound are preserved, and the support is $[-1-r_X,\ell+1+r_X]$.

The unconditional explicit formula, applied to the compact Lipschitz test by mollification, gives

$$S(y)=\sum_{n\ge2}\frac{\Lambda(n)}n K(\log n-y)-\ell+\sum_{j\ge1}\int K(v)e^{-(2j+1)(y+v)}dv.$$

No critical-line assumption is used; keep multiplicities, the pole and the trivial-zero correction. With $Y=Xm^{-2\kappa}$, $Z=Xm^{2\kappa}$, the support restricts primes to $[Y,Z]$ for all large scales. Prime powers of degree at least 2 contribute $O(Y^{-1/2}\log^2Y)$, and replacing $1/p$ by $(p-1)/p^2$ costs $O(\log Y/Y)$. Both are $o(\eta)$; in particular $Y^{-1/2}/\eta=X^{-\delta}$. Thus

$$\sum_{Y\le p\le Z}\frac{p-1}{p^2}\log p\, W(\log(sp/X))\ge\log q+(2-o(1))\eta \qquad(s\in\mathcal H_u).$$

Use the *original* rational mesh of Appendix 02 §4 to minimize changed assumptions (not the later optimized mesh). Subdivide $[1,q]$ at $j/m^2$; with $D=\lceil m^{3/2}\rceil$, insert internal endpoints

$$\frac{j}{m^2}\frac{(D+1)(D+k)}{D(D+k+1)},\quad 0\le k\le k_j-2,\quad k_j=\left\lceil\frac{D(D+1)}{j-D}\right\rceil.$$

Include the next coarse endpoint and use half-open cells to assign membership. Cell lengths are $\asymp_q m^{-3}$, number $O_q(m^3)$. For each cell with midpoint $c$ choose one lift $q^l C$ independently with probability $W(\log c+l\ell)$; these probabilities sum to one. Untrimmed lifted closed cells form $L$, one multiplicative fundamental domain up to endpoints, with log length $\log q$. Trim *each* chosen interval by $m^{-25}$ at both ends to form $L^\circ$. With the support bound, all bands lie in $[m^{-\kappa},m^\kappa]$ for large scales. Interval counts, positive lengths/gaps and separation satisfy Definition 3.2 with $B=26$; log mass lost is $O_q(m^{3+\kappa-25})\le m^{-3}$ eventually.

For fixed $s$, distinct primes above $Y$ land in distinct phase cells: otherwise $0<|p-q^k p'|\ll_q Zm^{-3}<1$ for an integer $k\ge0$. All possible untrimmed endpoints have denominators at most $m^6$ and numerator and denominator with prime factors below $Y$. If two distinct primes lay within the trim width of such endpoints, the nonzero rational $p'E-pE'$ would have magnitude at least $m^{-12}$ by the valuation at $p$ and the denominator bound, yet at most $2Zm^{-25}<m^{-12}$. Hence at most one endpoint exception. Lipschitz continuity controls the expected membership for the rest. The total expectation error is $O_q(m^{-3}\log^2 X+\log X/Y)=o(\eta)$.

Hoeffding on the independent cell choices gives failure probability at most $\exp(-c\eta^2Y/\log^2X)=\exp(-cX^{2\delta}/\log^2X)$ for a deviation of $\eta/2$. Enumerate **all possible** trimmed endpoints before drawing the lifts, multiply by $X/p$ for all primes in $[Y,Z]$, and test these points plus one representative of each intervening cell of $\mathcal H_u$, including its endpoints. This is a polynomial-sized list in $m$; every possible outcome's weighted prime count is constant on the complementary intervals. A union bound beats the polynomial list. There exists one realization for which

$$\boxed{\sum_{p:\ sp/X\in L^\circ}\frac{p-1}{p^2}\log p\ge\log q+m^{-1+\kappa}\quad\text{for all }s\in\mathcal H_u.}$$

This is the rational specialization of ERH (3.4), with $K=\mathbb Q$, $d=1$, $h=\mathrm{id}$, $\alpha=q$. For every sufficiently large integer $u$ we have regular data, all constants fixed along the family. To avoid any measurable selection problem in Lean, take one witness per natural $u$ using classical choice; no joint measurability in $u$ is required. This is a finite probabilistic existence proof, not a Monte Carlo conjecture. The analytic input is the actual zeta theta kernel/explicit formula, not an arbitrary spectral model.

## E. The four tensor interfaces: exact statements, proofs to reconstruct, and final comparison

Use **ERH** for the supplied Dedekind paper; **ATG** for Arithmetic tensor geometry; **ACH** for Adelic comparison; **Geom** for Euclidean geometry in the asymptotic spectrum of tensors. All exact source references and retained bytes are under `sources/`. The general Hodge-filtration transport of ACH §§B–H is not needed for this route. ACH A.1 still depends on substantial ATG/Geom mathematics. We cannot delete those dependencies simply by specializing the final number field to Q.

### E1. Common geometric functional — native target T18 (ERH 4.2)

A placed tensor has finite-dimensional based legs with positions in $\mathbb R^2$. Coefficient field and label alphabet are distinct types. Define zero and nonzero values separately (or use an extended real with an explicit finite nonzero invariant). For a nonempty finite support $U$, let $h_U(P)=\max_{x\in U}x\cdot P$, $W(U)=\tfrac12\int_0^{2\pi}h_U(\cos\theta,\sin\theta)d\theta$. This is translation-invariant and equals segment length or planar half-perimeter. A geometric price is nonnegative on nonzero tensors, scalar-invariant, product-additive, restriction-monotone, compatible with grouping/adding trivial legs, homogeneous under positive placement dilation, jointly convex in leg placements, and combines direct sums by $\operatorname{soft}_{W(U)}$, where $\operatorname{soft}_w(c)=w\log\sum_j e^{c_j/w}$ for $w>0$ and max for $w=0$. Thus $D_U(r)$ has value $W(U)\log r$. Use natural logs; Geom and portions of ATG use binary logs and need an explicit conversion.

The native theorem must supply one $H$ over $\bar{\mathbb Q}$ **before** the field, $\lambda>0$, place $v$, tensor or scale. For every number field $F\subset\bar{\mathbb Q}$ and finite place $v$, there exist local prices $P$ with finite-place scalar rule $P(cT)=P(T)+\lambda\log|c|_v$, monotonicity for integral local maps, product and width/direct-sum rules and movement estimate. Every such admissible $P$ satisfies, for every nonzero $T$ over $F$,

$$P(T)\le H(T)+\lambda\log F_v(T).$$

Here $F_v$ is maximum coefficient norm at finite places and Euclidean at infinite places. For $B_v(T)=\sup_P P(T)$ over the *globally admissible* local prices and $n_v=[F_v:\mathbb Q_{v_0}]/[F:\mathbb Q]$ (local field degree, not the norm function), prove

$$0\le\sum_{v\text{ finite}}n_v(B_v(T)-H(T))+\lambda\sum_{v\mid\infty}n_v\log F_v(T).$$

Convergence is part of the theorem. A finite-set partial-sum version with all denominator places included suffices for the integral tensors in the arithmetic proof and is a useful first formal interface.

**Proof of the common-field assembly (once ACH A.1 is proved).** For a totally imaginary $E$, ACH A.1 gives $H_E$ and distributions of admissible $P_w$, with the individual comparison and averaged product inequality. Restrict from $E$ to any $F\subset E$: coefficient norms agree under the specified extension of absolute values; integral maps remain integral. At each finite place in a specified finite set choose a witness whose value at this tensor is at least the weighted mean of the values above it (compactness/continuity gives a maximizer). The equality $\sum_{w\mid v}n_w=n_v$ preserves weights. Contributions omitted at finite integral places are nonpositive. Bound the infinite part by the corresponding norm term. This gives each finite partial-sum inequality. Impose all these conditions with common $H$ as coordinates in a compact product of intervals of values; movement to coincident points bounds the coordinates, so the rules are closed. For any finite list of constraints choose a totally imaginary compositum containing all fields and coefficients; its $H_E$ and witnesses satisfy the list. Compactness gives a simultaneous choice. Replace each witness by the sup over admissible $P$; the partial sums decrease outside denominator places, bounded below by the inequality. This proves ERH 4.2. It does not prove ACH A.1.

**Proof dependency to reconstruct for ACH A.1:**

- Geom: tensor semiring/restrictions, compact spectrum, strict comparison with one fixed integer catalyst for all powers, scalar extension, closure via span of tensor powers, exact extension retaining old evaluations, joint convexity via the exterior identity, shifted crossing and CAT(0), diagonal mean width. These are actual proofs in the retained Geom source, not a generic assertion that all metrics are Euclidean.
- ATG §§5–15: modular preorder with both low norm and high divisible errors; strict/weak comparison with correct quantifiers; modular line and missing-cube uniform gap; high-precision lower bound (6.1), boundary flux (7.1), two-error bound (8.1) in the **already existing** dimension; compression/routing under missing next flat; identity on rails contradicts old-dimensional bound, yielding the next flat. Only dimension 2 is needed to start ACH, but the applicable induction machinery must actually be proved. The ATG two-error argument groups $Z+G$ before bounding the small error: separately taking absolute values of the large divisible part is invalid. The relevant Geom routing/compression modules are also required. ATG Appendix A supplies the ordinary abelian-code Gaussian-cut law used below; a generic flattening-rank integral does not have the needed soft-sum law. Appendix B exterior-power input must be traced at each use, not blanket-imported.
- ACH A2 (A.2–A.5): blocked comparison over $E$, prescribed seed groups that cannot be split; semiring preorder and scalar restriction; extension of rational modular points; construct a minimal homogeneous modular plane. Do not substitute ordinary spectral monotonicity for modular monotonicity.
- ACH A3–A6 (A.6–A.9): height contradiction for decompositions $T_0^r=E_v+Z_v$ with a fixed price loss per copy and a negative weighted residual log-norm mean. Balance by a common unit, amplify on a square with scaffold wires/labels, enforce microscopic estimates from CAT(0) smoothing, select boundary comparison tensors, simulate the positive-weight chunks, lift bounded-block maps with centered independent entries at nondistinguished embeddings, take the unnormalized trace, glue finite-place approximations by CRT and round dyadic scalars only after fixing the high error. The map precision, extension field and block size must be chosen in the order specified by the source. This gives the height lemma, not just a scalar product formula.
- ACH A7–A9 (A.10–A.11 and conclusion): regularize the envelope via sums and tensor powers, extract additive functionals by differentiating sublinear exponent functions, impose shared-label gain by parity networks and Gaussian-cut law, then simultaneously select distributions by compact convex separation. Recover exact direct-sum soft scales by type entropy, extend to local completions and obtain stationary distributions. For ERH only A.1(1)–(3) and finite-place consequences are required, so do not import the later Hodge comparison as a dependency unless an actual proof step needs it.

These bullet descriptions are a dependency guide; the proofs of each named lemma are in the exact retained source. The height lemma and modular plane are the first major unresolved native supply blocks, not trivial wrappers around Zeta23's existing adelic algebra.

### E2. Residue-field functional — native target T19 (ERH 4.3)

For the common $H$ choose one admissible $P$ at $q$ (e.g. parameter 1 on Q), fixed once. For nonzero residue tensor $U$ choose an integral lift $T$ with at least one unit entry and write $P_a(T)$ for the value with all positions scaled by $a$. Then $P_0(T)=0$. Convexity and the movement bound give a finite right derivative $J_q(U)=\lim_{a\downarrow0}P_a(T)/a\le P_1(T)\le H(T)$.

For two lifts $T,T'$ the difference has coalesced value $-b_0<0$ unless zero. For small $a$, $P_a(T-T')\le-3b_0/4$ and both $P_a(T),P_a(T')\ge-b_0/4$. The soft-sum bound in both directions gives difference at most $aW\log(1+\exp(-b_0/(2aW)))=o(a)$ for $W>0$; the collapsed case is immediate. Therefore $J_q$ is lift independent. Integral lifts of products, direct sums and maps transfer all the required properties after division by $a$ and passage to the limit. Set $J_q(0)=-\infty$. This proves the residue geometric price and

$$J_q(\bar T)\le P(T)\le H(T)$$

on integral nonzero lifts with nonzero reduction (zero reduction is automatic; for arbitrary nonzero integral tensors the second inequality uses $F_q(T)\le1$). The maximal-entry normalization extends it as in 4.3. **Do not choose another $J_q$ for the lower proof.** Later comparison fields/local prices may vary in the arithmetic proof while retaining this specific pair.

### E3. One exact admissibility record for both branches

At each scale let $T$ be a finite centered label tensor $\sum_i e_i\otimes\bigotimes_a e_{f_a(i)}$. It has a finite nonempty assignment type, signal maps, low signals $x_i$ held on polytopes $K_i$ containing $O$, destinations $V_i=v_i D$ with $v_i>0$, $D=(1,0)$, and $n_T\ge1$ output lanes $y_j$. Duplicate outputs are separate lanes. Define $T^+$ by copying low residues modulo $q$ to $V_i$ and *exact output labels* to $D/100$. Only coefficients are reduced modulo $q$ when evaluating $J_q(T^+)$. Two different integer labels such as 0 and $q$ must remain distinct. All comparisons use the same augmented tensor and same lane count.

Define

$$B_{\rm low}=(\log q)\sum_i\int(V_i\cdot P-h_{K_i}(P))_+\,d\mu(P),\qquad e(T)=\frac{J_q(T^+)-H(T)-B_{\rm low}}{n_T},$$

where $d\mu$ is half arc length. The log width of every output is at most $m\log q+o(\log m)$. Each low signal has width $h_i$, band $S_i$ a $q^\mathbb Z$ fundamental domain with log length $\log q$, lower bound $s_i>0$, and the count per lane, heights, sizes, radii, vertex counts, interval counts and specified inverse parameters are quasi-polynomial as in ERH §5.2. Require the precise angular budget

$$\sum_i\frac{1+h_i}{s_i}\int_{\{P:s(P)>0,\ 2V_i\cdot P\ge h_{K_i}(P)\}}s(P)\,d\mu(P)\le n_T m^{2+50\kappa}.$$

Here $s(P)$ is the horizontal component. Do not accidentally impose this QP bound on every auxiliary ordinary leg: the paper only bounds the listed low-signal data.

Use the compactification $\mathcal M=\overline{\{(\ell(P))_{\ell\in(\mathbb R^2)^*}:P\in\mathbb R^2\}}$ in the extended-real product; use the **closed graph** of addition in $\mathcal M^3$. Two separately divergent coordinates can have a finite difference. A virtual spectral algebra is a commutative unital residue-field algebra (allowing the zero algebra) with map from functions on the assignment set, closed nested spectra $\operatorname{spec}_1\subset\cdots\subset\operatorname{spec}_m$, final spectrum empty iff the element is zero, final spectrum of 1 contained in {0}, union rule for sums and invariance for nonzero scalar multiples, and the cut splitting maps of Definition 5.1. The highest passed tag $\tau(x,P)$ is 0 if no tag passes. The product condition is

$$\tau(xy,P)\ge\min\{m,\min_{P=P_1+P_2,\ P_1\in\operatorname{spec}_m(x),\ P_2\in\operatorname{spec}_m(y)}(\tau(x,P_1)\oplus\tau(y,P_2))\},$$

where $\oplus$ is addition except at $0+0$, when it is maximum; empty minimum means all $m$ tags pass. Every affine cut has linear splitting maps with spectra restricted to the two closed sides. For **every** prime $p\ge X/m^{5\kappa}$, every $l\in L^\circ$, every such algebra with the initial held-value tag-$m$ rule $h_U(P)>3/4$ and low-signal tag-1 rule $ls(P)\in\operatorname{int}S_i$, $V_i\cdot P>3/4$, require every output pass tag $m$ for every $P$ with $s(P)=1$. This universal test uses held values in the original $T$, not in $T^+$. Treat strict and non-strict inequalities literally. This is not a test of selected finite momenta, not a tensor-rank heuristic, and not an existence of favorable factorizations.

### E4. Arithmetic upper — target T28 (ERH 5.5)

**Required theorem:** given regular data with the D2 prime excess, every admissible family for the fixed $H,J_q$ has $\limsup e(T_u)\le0$, equivalently an eventual upper $e(T_u)\le b_u$ with $b_u\to0$. Here and below $u\to\infty$ over the *same* scales. No existential choice of a more convenient family.

**Exact reconstruction path** (the complete proof source is ERH §§6–12, PDF pp. 37–85; see work packages T20–T28). The proof needs the following successive results, not just the final numerical bound:

1. Finite reads and baseline-corrected increments (6.1, 6.3, 6.5–6.6). Use local reveal maps and the abelian-code Gaussian-cut law to account for the zero-sharing baseline. Prove that copying a finite residue costs at most the width increment, uniformly in the surrounding context. Normalized increments and knowledge rules have the same baseline on H and J; an arbitrary entropy proxy does not suffice.
2. Bose pressure and masks (7.8, 7.12), and recovery by radial probes (8.2). Define translation matrices on symmetric-power coordinates with entries $\binom\ell k z^k$. Sector tensors are homogeneous by total degree. Supremum/ultralimit gives a convex pressure with the actual degrees as slopes. The proof of probe recovery keeps the same limiting pressure measure and joint increments; do not interchange an uncontrolled supremum and limit. Fix all finite data and X first, pass to the large-power limit, then differentiate/interpolate; large X is last.
3. Local Dwork/Frobenius multiplicity (9.2, 9.4). The valuation saving per unit is exactly $d_p=(p-1)/p^2$ in $v_p(p)=1$ units. The congruence is modulo rational $p$ in the unramified field before adjoining a root of $\pi^{p-1}=-p$. Reconstruct the coefficient inequalities and the envelope/pressure comparison for every admissible local functional, including cancellation, and the special 0+0 tag rule. Keep $m<p$ in the active range.
4. Virtual algebra to finite certificates (10.1). Prove the compactness/limit implication from failure of finite cut programs to a virtual spectral algebra satisfying all axioms, then contradict the universal tag test. Preserve the closed addition graph and every splitting; finite cuts have an arbitrarily small integrated expense. This is the bridge from a symbolic tag proof to a bound on actual local pressure, not an axiom declaring a tag checker sound.
5. Common-sector activation (11.1–11.3). Choose **one** nearly optimal characteristic-zero sector for H and use it at every counted prime. Adjoining roots does not change H on that sector. The local inequalities bound the sup over all P, and the integral-tensor product inequality adds the simultaneous savings. Use the actual derivative weights of pressure so their sum is the normalized activation exponent. Retain the uniform error before passing to the limiting comparison; choose the sector independently of the parameter sent to zero. This is the mathematical reason the prime sums can be added without combining unrelated optimal sectors.
6. Prime sensors and stage descent (12.1, 12.2, §§12.1–12.2). The bound on low expense is $n_T m^{2+60\kappa}=o(n_TX)$ since $(2+60\kappa)a<1$. The output width is at most $m\log q+o(\log m)$; the summed saving is at least $m\log q+m^\kappa$ per degree on the allowed common bands. Thus the positive excess dominates the binomial/size contributions. The later stages use unconditional prime/Chebotarev facts at smaller scales with earlier finite data fixed; do not invoke ERH Appendix A (a downstream consequence). The local activation estimates must apply to the actual sensor lists in the constructed family, not a fixed-size toy list.
7. Exact label recovery (§12.3). Auxiliary prime $\ell_*$ with $\log\ell_*\asymp m^2$ distinguishes output values from the size bound; use the common interpolation/catalyst construction across $m^3$ copies. Recover exact output labels in characteristic zero **before** reducing coefficients at $q$. Track the actual low-copy allowance and divide by $n_T$. This yields $J_q(T^+)\le H(T)+B_{\rm low}+o(n_T)$.

These seven paragraphs specify the proof composition and key obligations. They are **not a replacement proof of the pressure, compactness and activation theorems**. The assigned native developer must implement and prove the numbered source lemmas, including their auxiliary lemmas. A useful milestone is native certification of the complete finite tag-program soundness statement, even while the analytic pressure lemma remains open. See original source for exact equations and all side conditions, especially (9.1), (11.2), (11.5), (12.6).

### E5. Geometric lower — target T36 (ERH 5.6)

**Required theorem:** for the regular data, a sufficiently large fixed prime $q$ (threshold chosen before the bands), every allowed fixed $H,J_q$, there exists one actual admissible family with

$$e(T_u)\ge c_q A_u-o(A_u),\quad A_u=\lfloor\sqrt{\log m}\rfloor,\quad c_q=\frac{\log q}{200}\int_2^3\frac{dt}{(1+t^2)^{3/2}}>0.$$

No prime-excess hypothesis is used in this lower theorem. Constants governing the large-X threshold may depend on the fixed regularity constants. The output lane count can grow without a specified upper rate; all per-lane and QP constraints must still hold.

**Exact reconstruction path** (ERH §§13–20, PDF pp. 86–142):

1. Define the read profile, precision/depth and sector parameters (13.1–13.2), independent digits and all sharing moduli. Work with the actual centered label tensor, not a numerical rank oracle. Both the held-signal tag test and a free-residue read must survive simultaneously.
2. Directional signal splitting (§15), mirror construction (16.1 and 16.9). Build the price-preserving extension of the *given* plane, with reflected pages and controlled permutation. Invoke Geom's actual extension and CAT(0) theorems, not a general Euclidean distance guess. Choose the large finite lane count after fixed geometric data. The limiting reflected-diagonal assertion must be turned into finite inequalities with arbitrary tolerance, not an unjustified finite equality.
3. Filtered powers (17.1, §18). Arrange the factors' directions so every permitted split gives the requisite share of horizontal momentum. Record the graded ideal of errors above the affine depth threshold and prove that the filtered circuit equals the formal kth power modulo that ideal. Apply Frobenius only to genuine residues, not the formal split variables. For the simultaneous residue gain use the joint saturation bound (18.3) and preserve the factor $c\sigma$ multiplying its error in equation (18.8). Preserve the common baseline in the secant comparison.
4. High digits (§19, 20.1). The ordinary filtered product ceases to fit the carry bounds near the modulus cutoff. Use ordered angular factorization, polynomial window identities (19.3), the actual high-digit correction circuit, and distinguish the idempotent bit in the tag model from the degree-shifting operator in the free-read model. Prove integrality/denominator clearance of the corrections, retained residue, universal tag pass and free-read gain simultaneously. Retain common low-signal reuse across bit/window/dyadic intervals; counting a new signal per expanded summand invalidates the budget. The paper's low-frequency budget and carry bounds must hold at all sufficiently large m, not only small computed examples.
5. Digit theorem 13.2: combine filtered and high constructions with the required parameters and common lane convention. Construct the actual source and corrected signal for each digit. This theorem's proof uses both 17.1 and 20.1; do not prove only the first range.
6. Assembly (14.1–14.3, §14 completion). Choose $m+A_u$ output digits, sharing modulus with $N=\lfloor m^{1+2\kappa}\rfloor$ digits and the stipulated independent blocks. Obtain output widths, angular budget $\le n_T m^{2+12\kappa}$, the universal tag test and all remaining regularity/QP requirements. Control carry log-cardinality by $o(A_u)$. The final lower bound must subtract **both** the reduction loss $H(T)-J_q(T)$ and unused allowance $B_{\rm low}-(J_q(T_{\rm low})-J_q(T))$, not just estimate the increment after low copies. This supplies one actual family meeting all hypotheses of E4.

The retained source provides the detailed constructions and estimates. These are still native proof work packages, not established Lean declarations in Zeta23. Do not admit a fake `AdmissibleFamily` with the lower bound built into its definition or with no actual tensors.

### E6. Final contradiction, exact quantifier order

Fix a hypothetical displaced zero, $\delta$, sufficiently large fixed $q$, and the increasing sequence $u$. D constructs regular bands and common prime excess. T18 constructs H independently of all the subsequent fields/parameters, and T19 fixes $J_q$ from one local price at q. Apply the lower theorem to obtain one actual admissible sequence $T_u$ for these bands and this pair. Apply the upper theorem to that sequence. With $A_u\to\infty$, choose an eventual index where the lower error divided by $A_u$ is at most $c_q/2$, the upper error is at most 1, and $A_u>2/c_q$. Then $e(T_u)\ge c_q A_u/2>1\ge e(T_u)$, contradiction. No uniformity over all hypothetical zeros, q, δ or all bands is needed. This proves no right zero; Section B concludes $\Delta_\zeta=0$.

## F. What is required for an actual native proof, and what is not

- Every line in C and D has a direct proof route; C's full reviewed original argument and D's full original Bridge are attached. The direct fixed-zero corollary D1 is new here, not yet independently reviewed. Formalize it or retain the original convex-hull route if the shortcut introduces an implementation defect.
- E1's common-field assembly and E2's derivative argument are included with their exact predecessor. E4/E5 and the Geom/ATG/ACH foundations are massive theorem constructions; their **complete source proofs** are supplied by the retained publications. The packet maps their native reconstruction but does not claim they have been independently reproduced. An unconditional local terminal is not available until these proofs compile, are checked against exact statements and pass dependency audit.
- The upstream Lean implementation of `openai/math` uses different scales (`m=B^J`, `X=m² B^100`, margin `B/m`) from this printed route (`m=q^u`, `X=m^(1/a)`, margin `m^(-1+κ)`). Do not assume the two target types match. A separate attributed source-port may be useful for reproduction, but is a different implementation and requires an actual scale/interface adapter to use our D result. A successful upstream endpoint or its reported standard-axiom audit is not proof that all printed tensor theorems have matching Lean implementations. No upstream final RH theorem is required by the intended printed-route construction.
- Scope only classical RH over Q; no Artin, GRH, general Hodge result, abc, or ERH for arbitrary fields is requested. E1 nevertheless needs a common price over algebraic extensions because the rational-case proof itself adjoins roots. Preserve that quantifier; specializing everything to Q too early is unsound.

## G. Repository implementation and qualification

See `BUILD.md` for concrete directory/API/commit plan, source-to-module work packages, tests, and CI integration. `verification/WORK_PACKAGES.json` is a topologically sorted proposed registry of all major obligations. It is intentionally not an active canonical claim registry or a list of admitted Lean roots. Every theorem name in that registry is a proposed name, not a claim the file exists. No placeholder proof source is included.

## H. Reading and source references

1. `proofs/01-Exact-Energy-and-Gram.md`: complete Round 8 proof, preserved unchanged; §§1–8 are the unconditional characterization; §9 external closure boundary.
2. `proofs/02-Theta-Bridge.md`: exact historical pinned Bridge; §§1–5 prove the detector and regular bands; §6 explicitly uses the four external tensor inputs. `sources/Theta.md` and `sources/Shell.md` give the preceding actual kernel and explicit-formula sources.
3. `sources/ERH.pdf`: Def 3.2 pp.20–21, Thm 4.2 pp.29–30, Lem 4.3 pp.30–31, Defs 5.1/5.3 pp.34–36, Thms 5.5/5.6 pp.36–37; actual proofs §§6–20.
4. `sources/ATG.pdf`: modular comparison §§5–15, ordinary Gaussian-cut theorem Appendix A, relevant exterior-power formulas Appendix B.
5. `sources/ACH.pdf`: Theorem A.1, pp.6–7, full proof A2–A9 pp.7–25; only required portions for this classical route.
6. `sources/Geom/`: pinned source of the earlier geometry paper and its appendices; retains author attribution and license. `sources/audits/` contains the Round 8 interfaces and limitations.
7. [PR333](https://github.com/HMarcusWH/zeta-23-lean/pull/333), [PR340](https://github.com/HMarcusWH/zeta-23-lean/pull/340), [archived native bridge](https://github.com/HMarcusWH/zeta-23-lean/blob/22f55b2e145b5b2c665d023a842163ef700ed67e/research/step4-local-20261212/transfer/Bridge.md), [pinned external source](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), [Round 8 evidence archive](https://drive.google.com/file/d/1VuC9EM_m0WdX2T2Rbb6noWKaOpCyoWW3/view).

**Admission guard:** the whole package remains `SPECIFICATION_ONLY`, `RH_OPEN`, `C1_OPEN`, `STEP4_INDEPENDENT_SUPPLIER_OPEN`. A source audit, finite Encabulator certificate, or successful compilation of a conditional theorem is not an unconditional closure. This specification is a build contract, not a claim of a completed native proof.
