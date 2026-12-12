# Audit of the retained height comparison

This checks §4 of *OneDegree* at Git revision `d50f2d2131e7ea8579773dffb3b2b1ada46a4101`. The inputs come from the Alpöge / Claude / Anthropic arithmetic development and the row-positive comparison in `Research/Step4Compression/S3`. The argument below works on paper with their hypotheses. It makes no claim of a new compiled proof or an independent derivation of the arithmetic inputs.

## 1. Quantifiers and normalization

Use the notation of *OneDegree*, with row dimension $D>0$, prefix length $n$, $q=D-n$, $t=5r$, $B_0=B/(mk)$, $H=mkU$, $g=4m^2t x^{999}$ and $\beta=x^{99}+b^2x_1^2$. A twist below is an admissible $m$-fold twist. At a local place over $p$ take only twists with level norm prime to $p$.

* Supply $D>0$ inside `s3_exists_comparison_forms_of_row_pos` for each lift. Its proof uses the equality of dimensions and the separation of integrals to exclude a vanishing scalar. Simply substituting the rank in the last numerical inequality would leave the old rank proof in the comparison.
* For each lift $j$ the fit can give a separate sequence $\gamma_{j,p}$ with finite prime sums bounded by $B_0$. The twist $\theta_\iota$ must be shared between the lifts at a given $\iota$. The notation $\gamma_p$ in the one-lift estimate suppresses $j$.
* Preserve `Data.IndexLe` for every required map $\mathbb C\to\mathbb C_p$ and every coprime twist. The actual determinant argument takes two such maps, the completion of $\iota$ and its composition with complex conjugation. Their two prefix matrices can differ. The twist, completion vectors and completion scalar must agree.
* A height witness has a single nonzero clearing scalar fixed before all places. The bound at infinity is uniform over all automorphisms of $\mathbb C$. At finite places the allowance is uniform over all isomorphisms above each prime. The sum test holds at sufficiently large cutoffs. The nonnegativity argument applies to a witness for the constant family one.

Let $u_j(\theta)$ be the determinant of `compressedGramOp` on the range of the good lift for $\theta^j$. Put $h_j(\theta)=\mathrm{heckeValueProd}_j(\theta^j)/\mathrm{heckeValueProd}_j(1)$ and $\lambda_j(\theta)=\mathrm{liftVolume}_j(\theta)$. The operator identity, the adjoint comparison and surjectivity give

$$
\lambda_j(\theta)u_j(\theta)=C_j |\gamma_j(\theta^j)|^{2D},\qquad C_j\ne0,
\qquad
\frac{\lambda_j(1)}{\lambda_j(\theta)}
=\frac{u_j(\theta)}{u_j(1)}h_j(\theta)^{-D}.
$$

Here $\gamma_j$ denotes the complex comparison scalar. The source defines $\lambda_j$ as the **square** of the norm determinant. This accounts for the power $-D$. Use the actual witnesses $c_0$ of `Data.crude_rows` and $c_1$ of `Data.volume_iota_eq_prod_liftVolume`. Write $R_i=c_i(\theta)/c_i(1)$. The first family is nonvanishing, and the second is nonvanishing because the full volume is nonzero and $D>0$.

## 2. A single scalar sufficient condition

This gives another way to state the missing local work. Fix the completed basis before choosing any place. Write $W_\theta$ for its lifted Gram determinant. By cancellation of the basis factor, $W_\theta/W_1=\mathfrak z(\theta)/\mathfrak z(1)$. Define

$$
 F(\theta)=(|R_0|^2)^{-2q}(|R_1|^2)^{-D}
       \prod_{j=1}^m u_j(\theta)^2h_j(\theta)^{-2D}.
$$

All absolute squares are formed in $\mathbb C$ before applying any field embedding. The volume product and the previous identity give, for every twist,

$$
 W_\theta^2 (|R_0|^2)^{2q} F(\theta)
 =W_1^2\prod_{j=1}^m u_j(1)^2. \tag{A}
$$

The individual twist identity uses no fit. Suppose a single $A\ne0$ and real allowances $\alpha,b_p$ satisfy

$$
 \sup_\sigma \log |\sigma A|\le\alpha,\qquad
 \alpha+\sum_{p<T} b_p\le 2D(-H+J)
$$

for every sufficiently large cutoff. Suppose for each $p,\iota$ there is a finitely supported probability distribution on eligible twists satisfying

$$
 \mathbb E_\theta\log|\iota(A F(\theta))|_p\le b_p. \tag{B}
$$

Then

$$
 D(H-J-2rB/k)\le V+q\beta+2\delta.\tag{C}
$$

Indeed the local integral pairing at each eligible twist gives
$|\iota(W_\theta)|_p |\iota(|R_0|^2)|_p^q\le e^{2e_p}$.
Apply (A) to the fixed, nonzero $A W_1^2\prod_j u_j(1)^2$. Its finite log norm is bounded by $4e_p+b_p$ after taking expectations. Its ordinary log norm is at most $\alpha+2(V+q\beta)+4Dmr B_0$ by the conjugate Gram estimate and the trivial-twist determinant bound. This gives a witness for one. Summing and dividing by two proves (C).

The finite average in (B) is equivalent to finding one sample with the same bound, since the minimum is at most the mean. It allows a single joint estimate in place of separate local inequalities. Separate averages with different laws for different factors do not imply (B). This formulation gives no estimate of (B) by itself. A replacement proof would still need to obtain the negative term $-2DH$ and a common $A$ without assuming the desired bound on $W_1$.

## 3. Check against the source fit

Use point masses at the fitted twists. The following are the contributions to $2D J$ after the main negative term is separated.

| Factor in $F$ | Total cost |
|---|---:|
| $(\lvert R_0\rvert^2)^{-2q}$ | $2qg$ |
| $(\lvert R_1\rvert^2)^{-D}$ | $2Dm^2t x^{999}$ |
| $\prod_j u_j(\theta)^2$ at finite places | $2Dmr B_0$ |
| $\prod_j h_j(\theta)^{-2D}$ | $2D(6B+10m^2x^{999})$ in addition to $-2DH$ |

Multiply the clearing witnesses for the inverse constants and the inverse Hecke ratios. The determinant factors have local allowances $2Dr\gamma_{j,p}$ and use clearing scalar one here. Their trivial-twist ordinary costs already appear in (C). Thus $J=(6+r/k)B +m^2(10+t)x^{999}+qg/D$. Inserting this into (C) gives

$$
D\big(H-(6+3r/k)B-m^2(10+5r)x^{999}\big)
\le V+2\delta+q(\beta+g).
$$

With $q\le2D/b^2$ and $\beta+g\le1.02 b^2x_1^2$, the last summand is at most $Db$. On substituting the prefix price, the extra term on the right is $-qH/n$, bounded by $2Dx^{99}/n$ without any sign assumption on $H$. This confirms the coarse estimate in §4. The refined exponent 14 also requires the genuine table normalization and the improved local and Hecke estimates. The coarse existence statement about a scale does not identify a scale satisfying the smaller bound.
