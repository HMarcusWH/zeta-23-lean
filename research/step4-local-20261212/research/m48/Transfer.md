# Clearing the same selected physical family

## Result and provenance

This paper argument uses lower geometric and representation-theoretic inputs of the Alpöge / Claude / Anthropic source, Apache-2.0, lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207. The target definitions are those of [ShortAndEnough](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean#L116-L145) and [M48SelectedPrefix](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48SelectedPrefix.lean#L16-L31). It uses the arguments of TwistedLetters §§1–5, Coverage §§1–7 and the earlier [continuation](../../advances/study/continuation/README.md) chapters Gauge §§1–6,9 and M48 §§1–2,6. The retained inputs and scope are specified at the end.

Write $L=\log b$, $X=\log x$, $V=\log x_1$, $H=\#\mathrm{tops}$, $C=\dim\mathrm{Column}$, $D=\mathrm{rowDim}$, $\mathcal B=faL^3$, $h_0=\mathrm{mainHeight}-m\,\mathrm{remainder}$. Use the actual admissible datum. For the literal hybrid rational $q$ we prove on the indicated inputs that **every** finite list
$$
 y_i=q\,\mathrm{projectedPoincare}(s_i)\phi_i,\qquad
 s_i\in t,\quad\phi_i\in\mathrm{integralRamified}
$$
satisfies
$$
 \mathrm{IndexLe}\left(y,\ |t| C fa\, e^{-2L/5}\right).                 \tag{1}
$$
One can take a single matrix at each embedded valuation for all allowed twists. There is also an integral ramified spanning set on which every translate satisfies, for all ordinary conjugates,
$$
 \|\Theta_1(y_i)\|^2\le
 \exp\left(h_0+100\mathcal B/L^{2/3}-2\log d\right).                  \tag{2}
$$
Together with Coverage this supplies a selected prefix with $|t|C\le(2L-.69)D$, $n=\lceil(1-4/b^2)D\rceil$, index as in (1), and squared covolume at most the right hand side of (2) to power $n$. In particular these are sufficient prices for the original selected and short-family targets. Here $d$ is the quadratic conductor.

The small index in (1) comes from absorbing a common initial segment of the valuations within the spare local scale. At marked primes the resulting lattice uses a **different internal test** from the fixed scaled-source receiver of M48 §5. It leaves $q$, $\mathrm{scaledInclusion}$ (including its seesaw scalar), the physical maps, and every row unchanged. For the prescribed internal lattice one still has TwistedLetters (7) and the inclusion in M48 §5. The proof of (1) below uses neither the summed index estimate there nor the old level index.

## 1. The local inequalities used

By the admissible scales in Gauge §1 and M48 §6,
$$
 X\ge100\log L,\quad V\ge10^6X,\quad L\ge\max(V^6,10^6V),\quad
 \log L\ge64\cdot10^{12},
$$
$$
 \sqrt x\le m\le2\sqrt x,\quad H\le f\le x^{12},\quad
 x^4\le k\le x^6,\quad k\ge2m^6,\quad xb\le a\le3xb,\quad\log N\le30mL.
$$
Write $\mathcal P$ for the nonsplit primes below $x_1$, $G_p=\mathrm{gain}(p)$, $K_0=\mathrm{collisionSum}(p,\varnothing)$ and $\Delta=faL^2/p$. The loss $D_p$ is $m\Delta$ at short primes ($p\equiv\pm1\bmod m$) and $\Delta$ elsewhere. Set
$$
 u_p=\min\{\lceil mK_0+D_p-G_p\rceil,\lfloor3D_p-G_p\rfloor\},\quad
 q=N^{\lfloor4mfb\rfloor}\prod_{p\in\mathcal P}p^{u_p}.
$$
The level $N$ splits. Denote by $E'$ the primes where the first entry strictly exceeds the second. Every collision exponent is positive, so $K_0\le 2fa/p$. At $p=d$ there are no collisions. At unserved nonshort inert primes every collision has exponent at least $1+\lceil\log_p m\rceil$, giving $mK_0\le2fa/p$. At short primes $mK_0\le2mfa/p$. In all three cases $mK_0\le D_p$ and $D_p\ge1$ forces the ceiling to fit. Thus $E'$ consists only of served nonshort inert primes, and there $u_p=\lfloor 3\Delta-G_p\rfloor$.

Fix a prime and an embedding. Write $L_0$ for the integral column lattice at the identity, and $B_\mu$ for the good datum chain followed by restriction before the physical projection. We spell out which conclusions of the earlier **paper deductions** are used. Gauge §§2–4,9 give, for $u,v\in L_0$,
$$
 \begin{aligned}
 \mathrm{gauge}(B_\mu(Yu))&\le p^{2\Delta-G_p} &&(p\in E'),\\
 \mathrm{gauge}(B_\mu(v))&\le p^{mK_0+\Delta-G_p} &&(p\in\mathcal P).
 \end{aligned}                                                       \tag{3}
$$
Here $Y$ is the full product used in TwistedLetters §5, in the same order. For clarity the derivation uses the following chain of inequalities.

* The primitive spherical identity on vacua is applied at each full mark. In the chain polynomial the extra linear factors have integral coefficients and constant term one, by balance of the paired weights. Inversion through degree $r$ moves the source term of degree $r$ to the target, costing $\delta_p=rf(n_m+r)$ per mark before the scalar $p^{A_\lambda}$, $A_\lambda$ the total degree at the chosen side. Iteration over stages inserts precisely $(\prod Y_\lambda)^m$. The local transfer can also be taken at the primitive pairing level of Marked. The modified datum still intertwines the levels on each supported point.
* Put $U$ equal to the selected side of all pairs, $T=\#(\mathrm{tops}\cap U)a/x_1$, $v_0=a/(pm)$, and $l=\lfloor\log_p Z\rfloor$ for total stage degree $Z$. In Gauge §9 the omitted singleton charges are complementary at the two ends of each edge. The target diagonal cancels the determinant weights, and the charge on the marked singletons cancels $\sum A_\lambda$. The remaining cost per stage is at most $|\Lambda|\delta_p+r\sum_U u_\sigma-J$ in $\log_p$ gauge, with $u_\sigma$ the low-column count and $J$ the jet exponent. The positive terms total at most $2fv_0+T$. The frame and coupling estimates give $J\ge G_p/m+T-4f(l+1)v_0$ since every live collision meets $U$. With no marks the corresponding lower bound is $G_p/m-K_0-4f(l+1)v_0$, including the zeroth coupling at $d$.
* Joint invariance permits the class sum after summing support. Its integral coefficients and the maximum inequality add no cost. Integral restriction away from $N$ adds none. With $l+1\le4L$ the excess over the two principal exponents is at most $18faL/p\le\Delta$. Outside $\mathcal P\cup\{N\}$ the unit ratio of the two period factors gives the unscaled integral bound.

At $N$ use the Fourier formula of Gauge §5. Write $D(S)$ for the last-axis diagonal $N$ on the noninduced places in $S$, $P'$ for all noninduced places, $S_\pi$ for the places over $\pi$, $d_*=D(S_\pi)$ and $W(c)$ for the column lattice integral at $c$ in the shifted gauge. In particular $W(1)=L_0$. With $F$ the stage-zero Fourier operator,
$$
 F W(d_*)\subset W(d_*D(P')^{-1}),\qquad
 \mathrm{gauge}(B_\mu(\psi))\le N^{3mfb}
 \quad\text{for ramified }\psi\text{ with } F^{m/2}\psi\in W(d_*).         \tag{4}
$$
This uses the paired residue expansion in [ChainValuation](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Columns/ChainValuation.lean#L272-L287). Central differences kill the nonprimitive terms. Transitivity makes the primitive terms equal, giving an integral count. The named pair action moves one Fourier factor per pair to stage zero. The two positive diagonals of each pair cost at most $N^{4fb}$ together, and each unshifted last-column cut costs at most $N^{fb}$ by the integral residue expansion. The branching diagonal cancels the restriction scalar at $N$. The inclusion for $F$ uses only that it is a sum of compact translates with unit coefficients following a single inverse last-axis shift, preserving the column level as in Gauge §5. All these estimates precede application of the seesaw to the ramified sum.


## 2. Two counting facts

**Monomials.** Among the degree-$a$ monomials in $k$ variables with equal counting weight, for any coordinate and real $h\ge0$,
$$
 \Pr(\alpha_i\ge h)\le \exp(-kh/(4a)).                               \tag{5}
$$
Indeed, for $z=\lceil h\rceil\le a$ the ratio is
$\binom{a-z+k-1}{k-1}/\binom{a+k-1}{k-1}=\prod_{j=1}^{k-1}(1-z/(a+j))$.
Use $k\ge2$ and $a\ge k$. For $z>a$ the count vanishes. The same marginal holds for any one letter of a Cartesian product.

**Smith values.** In normed coordinates over the embedded valued field let $b_\tau(A)$ be the number of Smith values strictly larger than $\tau$, with zero pivots assigned infinite value. Normalize by $v(p)=1$. Over a valuation ring compare any two elements by divisibility and eliminate a least-valued entry repeatedly. This supplies Smith coordinates for finite matrices without a discreteness assumption. For square matrices
$$
 b_{\tau+\sigma}(AB)\le b_\tau(A)+b_\sigma(B),\qquad
 b_\tau(A)\le b_\tau(AD_1)\quad(D_1\text{ integral}).                 \tag{6}
$$
For the first inequality use a subspace of codimension $b_\sigma(B)$ on which $\|Bv\|\ge p^{-\sigma}\|v\|$ and intersect it with the inverse image of the corresponding subspace for $A$. The resulting codimension is at most the sum. Such codimensions cannot be smaller than the bad count for the product, since a bigger good subspace would meet the bad coordinate space nontrivially in Smith coordinates. Integral invertible changes are max-norm isometries. For the second inequality $D_1$ is injective on the good subspace for $AD_1$ and contracts weakly, so its image is good for $A$. Transposition leaves all counts unchanged.

A scalar divisibility test on an arbitrary list of integral vectors costs at most its specified valuation $v(c)$ for an actual scalar $c$ of the field. Evaluate the functional on the list, skip an identically zero test, and isolate a least-valued entry by invertible integral combinations. Multiply that direction by $c$. All preceding homogeneous tests persist. This also handles lists with repetitions and kernels. In estimates below the exponents on the physical lattice come from actual diagonal elements or integral powers of $p$.

## 3. Nonlevel cost

Work at $p\in E'$. Use $r=\lceil\log_p m\rceil$, $o=\operatorname{ord}_{N_0}(-p)$, $P=p^o$, and $R$ equal to the number of twisted letters on one orbit. As in M48 §§1,6,
$$
 m\le R,\quad R|\Lambda|=H,\quad M=m|\Lambda|\le f,\quad r\le m,
 \quad P^r\ge\max(p,m),\quad P^{3r}\le e^{L/2}.
$$
With $e=(k+k^2)oR^2$, $e_*$ the averaging exponent of TwistedLetters, we have $e_*\le e$ and $m^3 p e\le a$. Take $M>0$ for the argument below. For an empty product use $Y=I$, $s=0$ and zero bad count.

**Middle.** Keep the unsimplified displacement of the slabs in TwistedLetters §3. With $y_*=x^{40}$ set
$$
 W=k+1+2(y_*+R(k+1))(P^{2r}-1).
$$
The parahoric index times the residue dimension is at most $B(1+W/a)^{R(k-1)}$ for the $B$ monomials on the marked orbit, since every slab endpoint is at most $a+W$. Thus the simultaneous test dimension on the stack is at most $C\exp(\epsilon)$ with
$$
 \epsilon=R(k-1)W/a\le x^{60}e^{-2L/3},\qquad
 \exp(\epsilon)-1\le 2\epsilon\le e^{-L/2}.
$$
Here $R\le x^{12}$, $k\le x^6$ and $P^{2r}\le e^{L/3}$. Use the extra-column argument in TwistedLetters §5 without rounding the dimension estimate up to the older $1+\kappa$. For the actual middle matrix this gives $b_{e_*}(\beta Q)\le Ce^{-L/2}$. The precision remains $v(w^{2e_*+2})=e_*+1$, so saturation of the extra columns still leaves positive precision.

**Two ends.** Set
$$
 t_0=\lfloor\Delta/(4M)\rfloor\ge RaL^2/(5mp).
$$
Indeed $\Delta/M\ge RaL^2/(mp)\ge20$ by $p<x_1$ and the scale separation. At each end $A_i$ the count $b_{t_0}(A_i)$ is bounded by the dimension of the copies of $V_{2t_0+1}$, by reduction of the corresponding independent Smith vectors in the full frames of TwistedLetters §5. If $2t_0\ge Ra$, the identity frame already gives zero bad directions.

Otherwise apply the coefficient injection of TwistedLetters §2. An even deep coordinate with index $j\ge r$ costs $P^{-2r}$ per unit. Their total contribution is at most $Ra/P^{2r}\le Ra/(mp)$. There are at most $rR$ remaining deep coordinates, each costing at most $1/P$. Thus any monomial with cost at least $2t_0+1$ has a coordinate of exponent at least
$$
 \frac{P}{rR}\left(2t_0-\frac{Ra}{mp}\right)
 \ge \frac{aL^2}{4mr}.
$$
By (5) and the union bound,
$$
 b_{t_0}(A_i)\le C rR\,\exp\left(-\frac{kL^2}{16mr}\right)\le Ce^{-L}.
$$
In the last inequality use $k\ge2m^6$, $r\le m$ and $rR\le x^{13}$.

**The actual product.** Apply (6) to $A_2^T(\beta Q)A_1=Y_\lambda D_1$ with $D_1$ integral, then iterate in the given order. Put
$$
 s=M(2t_0+e_*),\qquad j=\lceil 2mfa/p\rceil.
$$
Since $Me\le fa/(m^3p)$ we have $s\le\Delta-1$. The result is
$$
 b_s(Y)\le 2MC e^{-L/2}.
$$
Use the lattice
$$
 \mathcal T_p=(p^{-s}YL_0\cap L_0)+p^jL_0.
$$
For Smith value $\xi$ its corresponding codimension cost in valuation units is $\min(j,(\xi-s)_+)$, also for $\xi=\infty$. These ideals are all principal. Hence the total price of the tests on any list is at most $2MCj e^{-L/2}$ by §2. Equations (3) and
$$
 s+2\Delta-G_p-u_p\le0,\qquad
 mK_0+\Delta-G_p-j-u_p\le0
$$
prove $qB_\mu(\mathcal T_p)$ integral. The decomposition into two summands is used solely for this linear gauge estimate. On $\mathcal P\setminus E'$ the ceiling permits the identity matrix by (3), and elsewhere away from $N$ the unit estimate suffices.

Since $j\le3mfa/p$, charging once per tag gives the embedding-independent envelope
$$
 e_p=6|t|C\,m f^2a e^{-L/2}\frac{\log p}{p}\quad(p\in E').
$$
Summing uses only $\sum_{p<x_1}(\log p)/p\le V(1+V)$. In fact $12mfV(1+V)\le e^{L/10}$ since $\log m\le X$, $\log f\le12X$, $X\le10^{-12}L$ and $V\le L^{1/6}$. The total is at most $|t|Cfa e^{-2L/5}/2$.


## 4. One Fourier charge

Let $\tau_N=\lfloor fb/2\rfloor$ and $h=m/2+1\le m$. We claim that integral combinations can put the list into
$$
 \{\phi\in L_0:N^{h\tau_N} F^{m/2}\phi\in W(d_*)\}
$$
at valuation cost at most $h C H^2 a\exp(-k/(24x))$ per tag. The factor $N^{h\tau_N}$ normalizes a test on the list. It is never applied to the coefficient matrix.

For one passage let the input list lie in $W(d_*D(S)^{-1})$. At every free stage-zero class choose a representative $z$ with both $zd_*D(S)^{-1}$ and $D(S)^{-1}zd_*$ integral invertible above $N$. This uses the open conditions around $D(S)d_*^{-1}$ and weak approximation. In particular coordinates at $z$ are integral. The desired inverted gauge matrix factors as
$$
 (zd_*)^{-1}=(D(S)^{-1}zd_*)^{-1}D(S)^{-1}.
$$
The second factor on a Weyl basis index $I$ costs at most
$h_I=\sum_{\sigma\in\mathrm{tops}}\alpha_{\sigma,\mathrm{last}}$ in valuation, as stage zero has no determinant exponent and just one symmetric power of degree $a$ per top. Impose divisibility by $N^{(h_I-\tau_N)_+}$ on the corresponding entry of the combinations. The result, multiplied by $N^{\tau_N}$ for this test, lies in $W(d_*)$. The compact level conjugated by $d_*$ and rational equivariance propagate the comparison at representatives.

The number of class-index pairs is $C$. If $h_I>\tau_N$ then $h_I>fb/2$ and some last exponent exceeds $b/2$, using $H\le f$. By (5) with $a\le3xb$ the proportion is at most $H\exp(-k/(24x))$. Every exponent demanded is at most $Ha$. The total valuation cost in one passage is therefore at most $CH^2a\exp(-k/(24x))$.

First take $S=S_\pi$, starting from $W(1)$. Inductively suppose the current list of combinations $\phi$ satisfies $N^{i\tau_N} F^{i-1}\phi\in W(d_*)$. Apply $F$ to these normalized vectors and (4) gives the next input with $S=P'$. Each new coefficient change on the images pulls back to the same change on the original list by linearity. This proves the claim after $h$ passages.

The combinations are still ramified, so (4) applied to $N^{h\tau_N}\phi$ bounds the original chain by $N^{h\tau_N+3mfb}$. As $h\tau_N+3mfb\le\lfloor4mfb\rfloor$, the original scale suffices. Charge
$$
 e_N=|t|hCH^2a\exp(-k/(24x))\log N\le |t|Cfa e^{-2L/5}/2 .
$$
Indeed $2h(H^2/f)\log N\le 60m^2 f L$ and $k/(24x)\ge x^3/24$ with $x\ge L^{100}$.

## 5. Physical rows, then selection

Choose one preimage and tag for each row, before any local tests. At each embedded valuation group the preimages by tag and apply §3 or §4 to each block. The scalar tests of §2 give integral changes with nonzero determinant even for a dependent list. Transpose the changes if the combinations are written as rows. Empty blocks cost zero. Each resulting sum within a block is ramified and passes the relevant test. For each coprime twist choose a good datum in the [seesaw identity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Seesaw/SeesawTheorem.lean#L143-L150) and apply it to the ramified sum. The compact translates of the projector preserve integrality and its coefficients $|\mathcal G| e_0(u)$ are algebraic integers by the central character formula. This proves the assertion for the actual twisted physical rows. The block matrix was chosen independently of the twist. With $e_p=0$ off $E'\cup\{N\}$, the determinant norm is at least $\exp(-e_p)$ and every finite partial sum is bounded by the right hand price of (1). This proves all quantifiers of (1).

For the ordinary bound use the short-basis transference argument of Gauge §6. At each free class take delta forms with values given by the Schur matrix of the short integral basis on pure powers of vectors of roots of unity at each top. Integral here means that the basis in the class coordinates is integral at every finite place. Their span is full since a complex polynomial zero on every Cartesian power of the roots of unity is identically zero by repeated univariate interpolation, and the basis matrices are invertible. Applying the prescribed central differences preserves integrality and gives a spanning set of the ramified image. With $R_0=6N_1d(fk)^2$, the input log squared norm is at most
$$
 f\log4+Ha(3\log k+2\log R_0)\le200faX.
$$
For the trivial twist, the ordinary one-jet operator calculation, support, class counts, branching, projection and level window of Gauge §6 bound the total including this input, before the rational scale, by
$$
 h_0+2\sum_{p\in\mathcal P}G_p\log p+300faL.
$$
The same $q$ of §1 works since the harmonic estimate of Gauge §1 gives
$$
 2\left(\log q+\sum_{p\in\mathcal P}G_p\log p+\log d\right)
 \le61faL^{7/3}.
$$
Here the extra $\log d$ fits because the unmarked ceiling saves at least one unit at $d$. Adding the bounds proves (2).

Now use only the rank conclusion of Coverage §§1–7 on the actual projected maps. The common nonzero $q$ preserves their ranges. Pick tags with $|t|C\le(2L-.69)D$ and rank at least $(1-2/b^2)D$. Images of the preceding spanning set therefore contain $n=\lceil(1-4/b^2)D\rceil$ independent vectors. Take them once. The count fits $5D\log(1+b^2)$ and the near-rank and membership fields hold. At each embedding apply Gram–Hadamard to (2), and use (1) on this same list. This gives the selected fields claimed above. The proof of (1) and (2) also gives the full existential short-family assertion, without a rank hypothesis.

For the [literal endpoint price](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S34Plus/SelectedEndpointSupply.lean#L160-L183) take
$$
 \delta_{\mathrm{end}}=|t|C\left(4mfb\log N+
         \frac{129}{L}\sum_{p\in E'}D_p\log p\right).
$$
Indeed $\mathrm{m48ExceptionalPlaces}=\{N\}\cup E'$ by §1. The term $e_p$ of §3 fits its summand because $6mfe^{-L/2}\le129L$. For $N$ we have $hH^2a e^{-k/(24x)}\le4mfb$ by $a\le3xb$ and the estimates in §4. Hence the same matrices give this precise index allowance. Since $E'$ contains only nonshort primes, the price divided by the common coefficient $|t|C$ is at most
$$
 480faL+129faL\,V(1+V)\le\mathcal B.
$$
The estimate holds also for zero coefficient by direct multiplication. Thus $\delta_{\mathrm{end}}\le5D\log(1+b^2)\mathcal B$, with exactly the displayed rank and the sharper conjugate covolume bound.

## Boundary of the result

This is a proof relative to retained arithmetic inputs. The following distinctions are needed for a dependency audit.

* The local tests in §§2–4 and the ensuing determinant and selection argument are new deductions here. The literal marked matrices are obtained from the integral representatives, edge bijections, weighted transpose and twisted coordinate formulas of M48 §1 and TwistedLetters §5. The proof does not invoke the packaged marked type, index, level price, old short-family theorem, old enough-forms theorem, row-spread conclusion, or a family covolume existence theorem.
* ArithmeticClasses §§1–4 give the required short vectors, class counts, freeness, representative changes and root discriminant bound directly on these standard spaces. Geometry remains in the admissible datum, class integral conventions and orbit descriptions, the Schur and branching identities, standard-data and period formulas, theta-product normal form and spherical pairing, the geometric and analytic inputs of Seesaw §§1–4, and the ordinary one-jet bound. The companion Seesaw proof derives the common existential scalar, good data and paired identities on those lower inputs. Gauge supplies the paper derivations on those inputs. The earlier Marked and Vacuum arguments may be used where their hypotheses agree. The rank step separately retains the lower arithmetic inputs of Coverage, including its nonintegral orbital estimate.
* In particular the physical rows use the original seesaw scalar. Rebuilding the one-step period geometry, trace and orbital estimates, or the full arithmetic construction from a smaller independent foundation is outside this proof. No source-level deny-list audit or Lean check is claimed. An independently sourced end-to-end admission would still need those dependency checks and any prohibited lower ancestors replaced. The argument concerns the arithmetic path only.


## Small controls

Running `check_transfer.py` gives 160,251 exact comparisons. The Smith inequalities include singular products. For the lattice size control the script enumerates $p^{-s}YL\cap L$ modulo $p^j$ by multiplying inputs modulo $p^{s+j}$ and discarding outputs indivisible by $p^s$. Independent monomial counts check the last-axis price on three tops. These finite controls use synthetic matrices and counting measures only.
