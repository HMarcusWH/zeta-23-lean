# Restricted matrices for the actual Ribet estimate

This paper reduction concerns the [attributed arithmetic source at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic), originally Alpöge / Claude / Anthropic, upstream [72fead102](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207). Paths without a directory prefix are in New/Selmer. It applies at the single selected prime of OnePrime, or separately at any place. The result replaces the full cup and Selmer **length tests at the Ribet receiver** by one restricted matrix bound. The existing source proves the bound using the deeper results. An independent proof by elementary estimates on the new matrices remains open.

## 1. The input after the auxiliary choices

Work at one actual call of [ribet_columns](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Selmer/RibetElement.lean#L130-L233), after the choices of the twist, the tied prime triangle, the coefficient ring $O$ and the lattices. Use the same witnesses throughout that call. Write $p$ for the residue prime, $e_O=v_O(p)$ for its ramification index in the integer normalization, and $\ell$ for $O$-length. Let $R$ be the rank of the row in this call, $s$ the rank difference and $t=5r$ the datum's bound on $s$. Thus $1\le R\le r$, $s\le t$. At the distinguished constituent the column is the direct sum of the twisted row $T$ of rank $R$ and the $s$ characters $\xi_i=\mathrm{cyc}^{-i}$ for $0\le i<s$. The full finite family of integral column representations is denoted by $u$. Put $G=G_E$.

Use exactly the two moduli in RibetElement. The row modulus is $p^{m_0}$ with $m_0=\lfloor r\,\mathrm{rowBudget}(p)\rfloor+1$ in DenominatorBound. The Tate modulus is $p^\nu$ from the patching call, which may be much larger. Let $a$ be the triangle separator, $C=p^h$ where $h$ is the **triangle** exponent (the source $D.h_2$ times the preliminary exponent). Write $\tau_j^\pm,\varphi_j^\pm$ for the two copies with the second obtained by conjugation and inversion. Write $\gamma$ for the chosen row normalizer, $\delta_v$ for the precise list of inertia elements, including the two copies, used in ribet_first_order. In particular these are the chosen generators at the auxiliary twist places and the old places away from $p$, as in RibetElement lines 146–151 and 201–211.

For a target $L$ define
$$
 A_L(b)=\mathrm{obeyingCocycles}(u,L,p^b).
$$
They are the cocycles with values in $L/p^b$ obeying all $O$-linear relations among $(u_x(g)-1)_x$. For the row and for the Tate targets respectively form
$$
 M_R=\{z\in A_T(m_0):z(\gamma)=0,\ z(\tau_j^\pm)=0\ \forall j\},
 \qquad
 M_i=\{z\in A_{\xi_i}(\nu):z(\delta_v)=0\ \forall v\}.
$$
These are forced by the exact $b_0$ and $b$ hypotheses of [ribet_first_order, lines 99–115](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Selmer/RibetFirstOrder.lean#L99-L115). For $M_i$ we impose **no** extra condition on its coboundaries. That condition will only hold on the submodules to which the theorem applies.

Let $L_i$ be shaLocalSet. For $i=0$ it is the union of inertia subgroups over $p$, and for $i>0$ the union of the cyclotomic kernels in the decomposition groups there. Set $I_i=\{j:\mathrm{ty}(j)=i\}$. Define

$$
 \begin{aligned}
 P_i&=\ell(\operatorname{im}(\mathrm{ev}_{L_i}:M_i\to (O/p^\nu)^{L_i})),\\
 S_i&=\{z\in M_i:z|_{L_i}=0,\ z(\tau_j^\pm)=0\ (\forall j),\
                  z(\varphi_j^+)=z(\varphi_j^-)\ (j\in I_i)\},\\
 d_i(g)&=\xi_i(g)-1,\qquad B_i=\{g\mapsto d_i(g)v:v\in O/p^\nu\}.
 \end{aligned}
$$

For $i>0$ let $\lambda_i=d_i(a)$. The prime triangle gives $4\lambda_i^2\mid C$ in $O$, so $\lambda_i\ne0$. Use

$$
 Q_0=\ell(CS_0),\qquad
 Q_i=\ell\big((C/\lambda_i)\cdot (S_i/(S_i\cap B_i))\big)\quad (i>0). \tag{1}
$$

Let $c_p=\mathrm{crudeUnit}(p)$ and $\mathcal L_p=\mathrm{loss}(D,p)$ of Selmer/DeterminantBound, distinct from the column-module loss. Let $X_*$ be the nonzero integer of Lib/Cyclotomic/OddSha/OddShaBound used in rowBudget. The single sufficient test is

$$
 \boxed{\quad
 \frac{\ell(M_R)+\sum_{0\le i<s}(P_i+Q_i)}{e_O}
 \le (10fR+1)c_p+s\,v_p(X_*)+4Rf\,\mathcal L_p .
 \quad} \tag{2}
$$

It is enough to have (2) for the witnesses used at each Ribet call. These may vary with the call. It does not assert a test on a universal lattice or at every precision.

## 2. Why (2) suffices

The first-order row length is precisely $\ell(M_R)$. For the Tate variables we prove HasTriangleCost with cost $P_i+Q_i$ **uniformly** over the allowed $Z\le M_i$. Retain the source hypotheses on $u$ and the choices of inertia. By obeyingCocycles.mem_selmerModule, followed by IsNewPlaces.mem_selmerModule_of_tame_eq_zero at the $\delta_v$, every $M_i$ consists of continuous cocycles unramified off $p$ and the tied new places and their conjugates. This is the implication in RibetElement lines 212–217, which uses only vanishing at the $\delta_v$. The triangle's detect condition after killing the $\tau_j^\pm$ still gives the required detection on the same finite set.

Take $L_i$ for the subset in HasTriangleCost. For $j\in I_i$ we have $i>0$. If $z\in Z$ vanishes there, $z+z\circ\mathrm{conj}$ is in evenClasses by add_conjGal_mem_evenClasses. Here and below conjugation acts on $G$. On the chosen generators the difference between the two copies of $z$ is the sum with its conjugate, up to sign, since their cyclotomic powers act trivially modulo $p^\nu$. Thus equality of earlier pairs, with the source restriction on the earlier $\varphi$'s, implies equality of the current pair after multiplying by $C$ by IsPrimeTriangle.step. This gives the first field of HasTriangleCost.

For its second field, the restriction length of $Z$ on $L_i$ is at most $P_i$. Every allowed submodule $S$ in that field satisfies $S\le S_i\cap Z$. The remaining relative length is precisely $\ell(CS)$. If $i=0$ this is at most $Q_0$. If $i>0$, the extra coboundary hypothesis on $Z$ is exactly $\lambda_i(Z\cap B_i)=0$. Consequently the map $z\mapsto\lambda_i z$ on $S$ factors through its image $\bar S\subset S_i/(S_i\cap B_i)$. Applying the resulting map to $(C/\lambda_i)\bar S$ surjects onto $CS$, proving $\ell(CS)\le Q_i$. This proves both fields without assuming the extra coboundary hypothesis for all of $M_i$.

Finally $\ell(M_R)<e_Om_0$ by (2), since $(10fR+1)c_p+s v_p(X_*)+4Rf\mathcal L_p\le R\,\mathrm{rowBudget}(p)$ by the size inequalities of RibetElement. Apply ribet_first_order with $b_0=\ell(M_R)$ and $b(i)=P_i+Q_i$. These costs enter only through $b_0+\sum b(i)$ once the strict inequality for $b_0$ has been verified. The right side of (2) is exactly the normalized combined allowance for those terms in RibetElement lines 218–233. The same extra triangle, detection, inertia and group-order expenses are unchanged. This gives the required valuation of the coefficient times the cube of the chosen group order.

## 3. Why the actual source implies (2)

The following verification is independent of the preceding implication.

* For the row, the intersection of $M_R$ with the solutions of crysRels is contained in the Selmer module with the chosen $\gamma$ killed. Vanishing at both copies of $\tau$ removes the extra ramification, by the unramifiedness argument in RibetElement lines 193–201. Thus
  $$
  \ell(M_R)/e_O\le(10fR+1)c_p+\mathrm{blockLoss}(T,u,m_0)/e_O
  $$
  by SelmerLengthLe and monotonicity of the relative length.
* For every Tate variable, solutions of crysRels in $M_i$ vanish on $L_i$. On the chosen decomposition groups this is the one-coordinate relation coming from [crysCocycles.apply_eq_zero_of_cyclotomicGp](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Lib/PadicHodge/BlochKato/BlochKato.lean#L125). For arbitrary conjugate subgroups the cocycle law transports the zero since $\xi_i$ is trivial on the tested element. Therefore $P_i\le\mathrm{blockLoss}(\xi_i,u,\nu)$. Only these individual coordinate relations are required in this step.
* For $Q_i$ no crysRels estimate is needed. The vanishing at both copies of $\tau$ makes every $z\in S_i$ unramified off $p$. For $i=0$, $S_0$ is contained in shaOdd, whose definition at zero has no parity condition. For $i>0$ the map $z\mapsto z\circ\mathrm{conj}-z$ carries $S_i$ into shaOdd. If it vanishes, then $z$ is even. The even class $z+z\circ\mathrm{conj}=2z$ vanishes on the selected $\varphi_j$ for $j\in I_i$ by equality of the two copies there. IsPrimeTriangle.coboundary applied to this even class gives $4\lambda_i z(g)=4d_i(g)z(a)$ for every $g$. Thus $4\lambda_i z\in B_i$ and $(C/\lambda_i)z\in B_i$ since $4\lambda_i^2\mid C$. The quotient map followed by multiplication by $C/\lambda_i$ factors through the image in shaOdd. This proves $Q_i\le\ell(\mathrm{shaOdd}(p,E,O,i,\nu))$ for every $i$, including residue characteristic two without dividing by two. By exists_length_shaOdd_le this last length is at most $e_O v_p(X_*)$ in the chosen coefficient ring.

The sum of the block losses at exactly these moduli is at most $4Rf\,e_O\mathcal L_p$ by [sum_blockLoss_le](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Selmer/RibetElement.lean#L88-L125). The twisted and original row agree on each decomposition group over $p$ by IsAuxTwist and the source choice of lattice. This is exactly the comparison used in the last application of that lemma in ribet_columns. Adding the bounds proves (2). The old-prime branch of block_defect_le_at_place uses tame_types_exponent and the common label, and the other branch uses crystalline_defect_le with the appropriate row or Tate jump window. They remain real dependencies of this derivation of (2).

## 4. Finite matrix interpretation and limitations

For a fixed family define $D_0=\mathrm{span}_O\{b_g=(u_x(g)-1)_x:g\in G\}$ inside the product of matrix lattices with left multiplication action. It is finite free and stable since $g b_h=b_{gh}-b_g$. The relations and cocycle law identify $A_L(b)$ exactly with the maps $F:D_0\to L/p^b$ satisfying $F(gv)=gF(v)$, via $z(g)=F(b_g)$. Continuity follows from continuity of $u$ and the subspace topology of a finite submodule of the matrix lattices. In particular the row kernel in (2) is computed directly from the equivariance rows and the evaluations at $\gamma,\tau_j^\pm$. For $P_i$, take the difference of the lengths of the kernels before and after the $L_i$ evaluations, in each case retaining all $\delta_v$. To compute $S_i\cap B_i$ add one scalar unknown $v$ and equations $F(b_g)=d_i(g)v$ for all $g$, and project onto $F$. Ordinary Smith operations over the DVR compute each length, including the images under multiplication in (1). For example a kernel of $d$ unknowns modulo $\pi^N$ with nonzero Smith valuations $a_1,\ldots,a_k$ has length $(d-k)N+\sum_j\min(a_j,N)$.

Each collection of linear equations can be replaced by finitely many of its rows since their span in a finite free dual is finitely generated. This gives no explicit cutoff for finding generators. The matrix test uses neither the period matrices nor all crystalline cocycles in its formulation. Its evaluation still requires the actual Galois representations. It retains simultaneous choices, the normalizing scalars, the triangle, patching, and the other non-length conditions. The existence of the small restricted kernels with the required choices has not been proved independently of the attributed source.
