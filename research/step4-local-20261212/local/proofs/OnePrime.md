# One untwisted norm and a single local test

This is a paper deduction on the attributed lower results of [Zeta23Arithmetic at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic), originally Alpöge / Claude / Anthropic, upstream [72fead102](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207). Paths below are relative to its New directory unless specified. The direct arithmetic branch of OneDegree §§3–4 can be run with one twist at a single identified prime and embedding. The fit at every embedding is stronger than necessary. To do this one must open the proofs that construct the period and Hecke heights. Their existential height statements alone do not prescribe the required untwisted scalar.

## 1. Data chosen before the local test

Fix the admissible datum, an independent prefix of rank $n$, and a completion to a row basis as in OneDegree. Let $D>0$ denote the full row dimension, $q=D-n$, $t=5r$, $k=r+1-m$, $B_0=B/(mk)$ and $X=x^{999}$. Write $V,\delta,\beta$ for the prefix log squared volume bound, its index allowance and the extra log squared norm per appended vector. Set

$$
 J=\sum_\sigma \mathrm{jetSize}(w_0(\sigma)),\quad
 \phi_p=\mathrm{forcedPart}(p)\log p,\quad
 U=J-2\sum_p\phi_p,\quad H=mkU.
$$

These last two are exactly dirCost and mainHeight by Data/AdmissibleData and Columns/SizeEstimates, primeSum_eq_sum_localAsk. The nonnegative $\phi_p$ vanish for $p\ge x_1$ by Curve/LiveSum. Fix the nonnegative charges

$$
 \gamma_p=\mathrm{rowBudget}(p)\log p,\qquad
 \eta_p=9\,\mathrm{crudeUnit}(p)\log p,\qquad e_p=\text{prefix index charge}.
$$

Their sums over any finite set of primes are at most $B_0,X,\delta$ respectively. The first two inequalities are the two finite-set estimates proved in [Selmer/FitTwistsExist, lines 46–62](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Selmer/FitTwistsExist.lean#L46-L62), independent of the twist. For the last one one may replace the IndexLe witness by its positive part using the bound on all finite subsets. At this stage no prime-adic test is performed.

For a prime $p$, identification $\iota$ and one $m$-fold twist $\theta$, call the following the local conditions.

* The level norm is prime to $p$.
* For every $j$ the tested projection on the good lift at $\theta^j$ satisfies DenominatorLe with argument $\gamma_p$. For the rank-one tests take just the $k/2$ pairs
  $$
  P_{j,z}=(\mathrm{linePair}(j,\mathrm{none})).\mathrm{lowerPoint}(z),
  \quad 7m/2<z\le 7m/2+k/2
  $$
  at each $j$, with their own DenominatorLe of the same argument. The rank multiplier in the determinant bound is $r$ for the good lift and one for the lines.
* All the ramified inverse ratios used below have $\iota$-norm at most $\exp(\eta_p)$. It suffices to include the lower points in the grid and triangle exchanges, the auxiliary flat ratio in the rank-one proof and the remaining line ratios in Rows/HeckeValueHeight. Both signs in that last application are retained.

The tests are jointly imposed on the same $\theta$. They follow from the construction of exists_isFitFamily at this single $\iota$, including the choice of its explicit charges. We do not infer them from an arbitrary witness of the abstract predicate IsFitFamily.

## 2. Pointwise square costs and the basis

For any scalar family $c$ with nonzero values used below put $a_c(\theta)=|c(\theta)/c(1)|^2$ as a complex number. At a local test the two period constructions can be made with the following pointwise bounds.

$$
 |\iota(a_{c_0}(\theta)^{-1})|_p\le \exp(4m^2t\eta_p),
 \qquad
 |\iota(a_{c_v}(\theta)^{-1})|_p\le \exp(2m^2t\eta_p). \tag{1}
$$

Here $c_0$ is the multiplier in Data.crude_rows and $c_v$ is the factor in Data.volume_iota_eq_prod_liftVolume. They may differ. Both functions, and all the generators using $c_0$, are chosen before the place.

To check the stronger quantifier, carry the following extra property along with CostsSquares at grade $s$. At **every** local test the inverse squared ratio has log norm at most $2st\eta_p$. This follows at grade zero for a level-norm power by coprimality. With the source convention for zero inverses the norm inequality still holds if an intermediate numerator or denominator vanishes. It is stable under products and enlarging the grade. At grade one, the source identity for a ramified pair of endpoint $z$ in [Exchange/TriangleLevelExponent, Pair.lValueProd_eq](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Exchange/TriangleLevelExponent.lean#L171-L185) gives a power of the unit level norm times $z\le t$ squared inverse ratios. The constant independent of the twist cancels whenever the ratio is nonzero. These are precisely the one, product, modulus-power and ramified rules in Exchange/CostOfSquares. In Exchange/RowLadder each descent multiplies the one-square factors. Exchange/CrudeRows combines two descents, a square and a zero-cost flip in hasRoute_succ of grade $4j+2$, then sums these grades in gridPeriod_climb to $2m^2$. The period-to-spanning argument only carries this same factor. Exchange/TriangleArrows uses the one-square and modulus-power rules in exists_isTriangle, and Exchange/TriangleNorms proves inner_weightedChain_eq for **any** cost predicate with its stated one and product laws and square hypotheses. This gives grade $m^2$. Rows/RowVolume adds a modulus-power factor of grade zero. Hence the same constructions give (1). Nonvanishing of $c_0$ is part of the spanning construction, and nonzero row volume with $D>0$ forces $c_v$ nonzero. This argument uses the displayed exchange identities, not merely the existence of an unspecified height witness.

Let $G_\theta$ be the Gram matrix of the fixed basis after the lift $\Theta_\theta$, $g=\det G_1$ and $Z=\mathfrak z(\theta)/\mathfrak z(1)$. Injectivity gives $g\ne0$, $Z\ne0$ and $\det G_\theta=gZ$. At each ordinary conjugate $\sigma$ the mixed exterior pairing and Hadamard bound give $\log|\sigma g|\le V+q\beta$. At a local test the two prefix clearing matrices for $\iota$ and $\iota\circ\mathrm{conj}$ use the same $\theta$. Append the same scalar $c_0(\theta)/c_0(1)$ on the $q$ remaining vectors in each matrix. Applying conjugation on the left in the Gram determinant gives exactly $a_{c_0}^q$. The integral pairing and (1) imply

$$
 \log|\iota(gZ)|_p\le 2e_p+4qm^2t\eta_p. \tag{2}
$$

No second fitted twist at the conjugated embedding is needed. The source basis inputs are the integral and ordinary bounds of Data.crude_rows after good projection, goodProjTranslate_mem_integralForms, normSqAt_goodProjTranslate_le, norm_map_det_gram_le, covolumeSq_elim_le and norm_inner_le_one with the class stabilizer bound. The index statement has both required tests because Endgame/ShortAndEnough, Data.IndexLe quantifies over all integral places and all prime-to-level twists.

## 3. The actual untwisted Hecke and comparison factors

For each $P=P_{j,z}$ choose the witness $W_{j,z}$ of heightLe_norm_trivialLift_sq exactly as in [Rows/Separation, lines 91–107](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Rows/Separation.lean#L91-L107). It is a nonzero flat integral algebraic part divided by the squared norm of the **untwisted** trivial lift. The ordinary allowance is $B_0-J$ and the local allowance after multiplication by that squared norm is zero. In [Rows/HeckeValueHeight, lines 162–224](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Rows/HeckeValueHeight.lean#L162-L224) take the nonzero root called $V$ there, here $v_{j,z}$. Its defining product uses only untwisted integral algebraic parts, the indicator-jet scalar and the finite tame-character group. The multiplicative pigeonhole gives $\log|\sigma v_{j,z}|\le B_0$. Set $a_{j,z}=W_{j,z}v_{j,z}\overline{v_{j,z}}$. Then

$$
 \log|\sigma a_{j,z}|\le3B_0-J,\qquad
 \log|\iota(a_{j,z}\rho_{P}(\theta^j)^{-1})|_p
 \le\gamma_p+2\phi_p+2\eta_p. \tag{3}
$$

For the ordinary bound use both $\sigma$ and $\sigma\circ\mathrm{conj}$. For the second bound the source K test runs for both coefficient maps $1$ and complex conjugation inside the **same** $p$-adic comparison. Multiplication and the rank-one determinant estimate give $\gamma_p+2\phi_p$ for the factor with witness $v\bar v$. The auxiliary ramified inverse ratio occurs squared, costing $2\eta_p$ with witness one. The untwisted norm factor costs zero locally. The remaining factors discarded in the source monotonicity step are rational integers of norm at most one or level units. This is the multiplication in lines 183–205 before summing the budgets.

Write $\Gamma_j$ for heckeValueProd and $A_j=\prod_z a_{j,z}^2$. By Pair.lValueProd_eq, $\Gamma_j(\theta^j)/\Gamma_j(1)$ is a level-norm power times the squared product of these line ratios and the other $7m/2+m+m/2=5m$ ramified ratios. Thus

$$
 \log|\sigma A_j|\le k(3B_0-J),\quad
 \log\left|\iota\left(A_j\frac{\Gamma_j(1)}{\Gamma_j(\theta^j)}\right)\right|_p
 \le k(\gamma_p+2\phi_p+2\eta_p)+10m\eta_p. \tag{4}
$$

Let $u_j(\psi)$ be the determinant of compressedGramOp on the good lift at $\psi$ with the exact smallHookNumber. Use [the row-positive comparison](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S3/ComparisonFormsOfRowPos.lean#L18-L68) with the supplied $D>0$. Its adjoint identity and surjectivity imply nonvanishing of $u_j$ by det_compressedGramOp, as in Research/Step4Compression/S3/LongFormsOfRowPos, lines 19–44. In particular with $\lambda_j$ the lift volume,

$$
 \frac{\lambda_j(1)}{\lambda_j(\theta^j)}
 =\frac{u_j(\theta^j)}{u_j(1)}
  \left(\frac{\Gamma_j(1)}{\Gamma_j(\theta^j)}\right)^D.
$$

The archimedean and $p$-adic norm_det_compressedGramOp bounds in Rows/LiftVolumeHeight respectively give $2DrB_0$ for the log norm of $u_j(1)$ at all conjugates and $Dr\gamma_p$ for the log norm of $u_j(\theta^j)$ at the test. The untwisted estimate uses the comparison form bound at the trivial twist. The original exists_comparison_forms calls Data.finrank_rows_ne_zero and would restore the legacy dependency.

## 4. Select one prime by the norm

Form the single nonzero scalar and two bounds

$$
 \begin{aligned}
 F&=g^2\left(\prod_{j=1}^m u_j(1) A_j^D\right)^2,\\
 \alpha&=2(V+q\beta)+2mD\big(2rB_0+k(3B_0-J)\big),\\
 E_p&=4e_p+(8q+2D)m^2t\eta_p\\
 &\quad+2mD\big(r\gamma_p+k(\gamma_p+2\phi_p+2\eta_p)+10m\eta_p\big).
 \end{aligned} \tag{5}
$$

The ordinary estimates above give $\log|\sigma F|\le\alpha$ for every $\sigma$. At any test, square (2) and multiply by the bounds for the reciprocal squared volume ratio. Indeed $Z^{-2}=a_{c_v}^{-D}\prod_j(\lambda_j(1)/\lambda_j(\theta^j))^2$. Using (1) and (4) gives $\log|\iota F|_p\le E_p$. This uses only the one tested twist.

Since all its ordinary conjugates are bounded, $F$ is algebraic. Otherwise one could extend transcendence bases to send it to transcendental numbers of arbitrarily large modulus. Put $K=\mathbb Q(F)$, $d_K=[K:\mathbb Q]$ and $N=\mathrm{Norm}_{K/\mathbb Q} F$. If $N$ has no denominator then $\alpha\ge0$ immediately. Otherwise choose a denominator prime $p_*$ maximizing

$$
 \frac{\log|N|_p}{d_K}-E_p.
$$

Choose a $p_*$-adic embedding of $K$ with log norm on $F$ at least $\log|N|_{p_*}/d_K$ by averaging. Extend it to an identification $\iota:\mathbb C\simeq\overline{\mathbb Q}_{p_*}$ as in Heights/Heights, HeightLe.nonneg, by equality of the transcendence degrees. **Only the local test at this one pair is needed.** If it succeeds the maximum is nonpositive. For all other primes outside the denominator set the same inequality holds since $E_p\ge0$. The rational product formula now yields

$$
 0\le \alpha + \sum_{p\mid\mathrm{den}(N)} E_p.
$$

In particular no choice of a twist is needed even for the other denominator primes. This is an existence reduction. It gives no effective procedure for computing $N$ or locating $p_*$ from the scale.

Summing the nonnegative charges, using $2\sum_p\phi_p=J-U$ and dividing by two gives

$$
 D\big(H-(4+3r/k)B-m(2k+10m+mt)X\big)
 \le V+2\delta+q(\beta+4m^2tX). \tag{6}
$$

This retains the $2X$ in the rank-one cost instead of charging $2B_0$. Since $X\le B_0$, (6) implies OneDegree (2) with the stated bound on the completion cost. The unrounded coefficient in (6) is already $7+o(1)$ in front of $B$ under the same growth hypotheses. The sharper separate TableCost estimates are unnecessary here.

## 5. Which source inputs suffice

At the selected embedding, take the rows of exists_hasRow_auxPair for the finitely many good eigenparts and the rows of exists_row_for_all_twists for just the rank-one pairs listed in §1. The hypotheses for the latter are the trivial one-dimensional column and isApt_rank_one, as in [Selmer/FitTwistsExist, lines 32–46](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Selmer/FitTwistsExist.lean#L32-L46). Apply exists_mFoldTwist_selmerLengthLe to their finite disjoint union at precision $\lfloor r\,\mathrm{rowBudget}(p_*)\rfloor+1$. Its auxiliary-twist result gives coprimality, the simultaneous Selmer bounds and all ramified ratio bounds at that embedding. For each power, denominatorLe_rowBudget applies to the good span by range_goodLift_le, isApt_auxPair, range_tupleIdem_le and lifts_auxLift with the eigenpart transfer. It applies to each line by trivialLift_mem_range_tupleProj_rank_one and LValueData.auxPair_lifts_trivialLift. These are exactly the local applications at the end of FitTwistsExist. All needed rows can be chosen before the twist. No choice indexed by the set of all prime-adic identifications is needed.

This proves sufficiency of the named lower inputs at paper level. It does not independently establish the automorphic attachment, crystalline comparison, simultaneous Selmer selection, patching or period identities. The accompanying Ribet note isolates what can be substituted for the cup estimates inside that selection and denominator argument. No claim of a Lean replay or an unconditional independent RH proof follows.
