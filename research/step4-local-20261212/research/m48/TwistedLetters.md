# Rebuilding the marked calculation from the twisted letters

## Scope and result

The [December continuation](../../advances/study/continuation/M48.md), M48 §§2–4, gives a way to control the actual integral ordered product. Its proof takes four substantial results as inputs. Here I prove the needed versions of all four directly. In the counting argument I use a triangular family of unipotents. In the pairing argument I average only over the two diagonal blocks and track individual paths in matrix products. Both changes lower the local price.

The input notation is taken from the Alpöge / Claude / Anthropic arithmetic development, upstream `lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0. Compare [TwistingData](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/TwistedHecke/TwistingData.lean), RootLemma, DeepFormCost, Counting, InterlacingCone, ClassMeans, FrobeniusFactors and ElementaryDivisors in that directory. The swap substitution, Frobenius amplification, flag method, tensor trace idea and Frobenius matrix products are indebted to that development. This note gives a paper derivation and specifies its remaining inputs. It does not certify a formal dependency reduction.

### Notation

Write $P=p^o\ge5$, $R=2\ell$, $q=P^R$. Here $R$ is the letter count of one marked orbit, called $N$ in the twisted-letter files. Write $n=a$ for the homogeneous degree per letter. Number indices from zero. The first block has $r$ rows and the second has $k-r$, where $1\le r$, $2r\le k$, $2r<R$. Let $W$ be the local arithmetic ring with residue field of size $q$. The coefficient ring $O$ is a characteristic-zero valuation domain with $v(p)=1$, $w^2=p$, residue field $F$, and integral maps $\iota_s:W\to O$ satisfying
$$
 \iota_{s+1}(u)\equiv\iota_s(u)^P\bmod pO,\qquad s\in\mathbb Z/R.
$$
Write $[s]$ for the representative in $[0,R-1]$. Each reduced map factors injectively through the residue field of $W$. Indeed a nonunit $z$ satisfies $\iota_s(z)^q\equiv\iota_s(z)\bmod pO$ while $1-z^{q-1}$ is a unit. Thus $\iota_s(z)\in pO$. Units remain units. The same argument shows the reduced matrix group is the full group over that residue field by lifting invertible matrices.

The action $\rho$ is on the coefficients of polynomials of degree $n$ per letter in variables $X_{bs}$. It substitutes a matrix by columns. The matrix at $s$ is $\iota_s(g)$ on even letters and $\iota_s(g)^{-T}$ on odd ones, alternating around the circle. Write $d_{bs}=1$ for an even variable in the second block or an odd variable in the first, zero otherwise. The depth is the sum of exponents on the variables with $d_{bs}=1$. Write
$$
 \mathcal M=\prod_s\{\alpha_s\in\mathbb N^k:|\alpha_s|=n\},\qquad
 B=|\mathcal M|=\binom{n+k-1}{k-1}^R.
$$
For an adjacent pair $a_0,a_0+1$, name the two variables $x_s,y_s$ in this order on even letters and in reverse order on odd ones. With $A_s,B_s$ their exponents, the excess at $i$ is
$$
 E_i(\alpha)=\frac{1}{q}
 \left(\sum_s P^{1+[s-i-1]} B_s-\sum_s P^{[s-i]} A_s\right).
$$
For the distinguished pair $r-1,r$, the $y_s$ are deep. Let $\mathcal L$ be the two-block diagonal group over $W$, $\mathcal P$ the subgroup lower block triangular modulo the maximal ideal. $V_d$ over $F$ consists of forms of depth at least $d$ in all full frames. $U_h(I)$ over $O$ consists of forms with coefficients in $I$ at every term of excess $>h$ for at least one $i$ at the distinguished pair, in every $\mathcal L$ frame. Write $\bar U_h$ for the analogous residue space with coefficient zero.

Use the actual size conditions in M48 §6. The needed inequalities are
$$
 Rnk(\ell+2)+n+k<P^\ell,\quad
 y\ge6(2e+2)+2,\quad e=(k+k^2)oR^2,\quad
 2(R+2)k/y\le\kappa\le1,
$$
$$
 (y+R(k+1))kP^{3r}+k+2\le n/y .
$$
The following estimates are the outputs.
$$
 \begin{aligned}
 \sum_{d=1}^{nR}\dim V_d&\le z_* B,\\
 z_*&=\frac{Rn}{2k}\left(\frac rP+
       \sum_{t=0}^{r-1}P^{-(2t+1)}+(k-2r)P^{-2r}\right),\\
 [\mathrm{GL}_k(W):\mathcal P]\dim\bar U_y&\le(1+\kappa)B,\\
 D&=Rnk(\ell+2)P^\ell,\\
 e_*&=R\left((r^2+(k-r)^2-1)\lfloor\log_p D\rfloor
                +(k-1)\lfloor\log_p n\rfloor\right),\qquad c=2e_*+2 .
 \end{aligned}                                                    \tag{1}
$$
In §4 the two integral matrices $D_b,Z$ satisfy
$$
 ZO^B\subset U_y(w^cO),\qquad
 t^T D_b Z\equiv p^{e_*} t^T\bmod w^c
 \quad(t\in U_{y-2c}(w^cO)),\qquad
 D_b\rho(g^T)=\rho(g)^T D_b .                                   \tag{2}
$$
The middle estimate in (2) is a congruence of entire rows. It is valid at a larger test space than the one required for the stack application. The numerical conditions above give $D+k<q$, $e_*\le e$, $z_*\le Rn(P^{-2r}+r/(kP))$.

## 1. Least terms in all frames

Here is a direct proof of the required root inequality, using a single auxiliary indeterminate. It applies to a full group or any block Levi containing the two root coordinates in one block. It also applies directly over $F$ with all integral errors suppressed.

Give variables real costs $c_z$ such that $\delta_s=c_{y_s}-c_{x_s}\in[2/5,8/5]$. For coefficients write $\operatorname{ord}(a)=\lfloor2v(a)\rfloor$, using infinity at zero. Over $F$ use order zero on nonzero elements. The order is superadditive on products, is at least the minimum on sums and gives order at least 2 to multiples of $p$. Suppose all terms in all allowed translates of $f$ have order plus cost at least $M=l+c\cdot\alpha$, attained by $f_\alpha$ with order $l$. I claim $E_i(\alpha)\le0$ at the chosen pair.

Put $d_s=P^{[s-i]}$, $u=\delta_i/q$. Set $\varepsilon_s=-1$ when $s$ has the parity of $i$, and $+1$ otherwise. A swap and a transvection on the two coordinates give, simultaneously for every $s$ and any $z\in W$,
$$
 g_z x_s=y_s,\qquad g_z y_s=x_s+\varepsilon_s\iota_s(z)y_s .
$$
Indeed the matrix on the ordered variables is $\left(\begin{smallmatrix}0&1\\1&\varepsilon_s\iota_s(z)\end{smallmatrix}\right)$, and reversing both coordinates of the inverse transpose changes the sign of the parameter.

Make the substitution $B(T)$ fixing other variables and sending
$$
 \begin{array}{c|cc}
     & x_s & y_s\\ \hline
 s=i & x_i T^q & x_i\\
 s\ne i & x_s T^{q d_s}-\varepsilon_s y_s T^{d_s}&
                 y_s-\varepsilon_s x_s .
 \end{array}
$$
In $B(T)f$, extract the coefficient $\Phi(T)$ of the monomial obtained from $\alpha$ by merging $y_i$ into $x_i$. Put $m_0=q\sum_s d_s A_s$ and $e_0=\sum_s P^{1+[s-i-1]}B_s$.

First give $T$ cost $-u$, give $x_s$ cost $c_{x_s}+qd_s u$, and keep the original costs of $y_s$ and the spectators. Each first term of the substitution has exactly its required cost. Each correction at $s\ne i$ costs strictly more, since
$$
 \delta_s-d_su\ge 2/5-(8/5)/P>0,\quad
 d_s\delta_i-\delta_s\ge 2P/5-8/5>0.
$$
The extracted monomial has cost $c\cdot\alpha+u m_0$. Thus every coefficient of degree above $m_0$ vanishes modulo $w^{l+1}$, and the degree-$m_0$ coefficient is $f_\alpha$ modulo $w^{l+1}$. Indeed no correction survives there, and among uncorrected terms the merged exponent and the degree of $T$ uniquely recover $\alpha$. Over $F$ interpret reduction as the identity.

Next write $f=g_z(g_z^{-1}f)$ and substitute $T+\iota_i(z)$ in place of $T$. Give $T$ cost $u$, leave $x_s$ at $c_{x_s}$ and lower $y_s$ to $c_{y_s}-uP^{1+[s-i-1]}$. The image of $x_s$ costs at least $c_{x_s}$. At $s\ne i$ the image of $y_s$ is congruent modulo $p$ to
$$
 x_s T^{q d_s}-\varepsilon_s y_s T^{d_s}.
$$
At $i$ it is congruent to $x_i T^q$. This follows from the Frobenius congruence iterated around the circle and the binomial theorem in characteristic $p$. Every displayed term costs at least $c_{y_s}$. The errors are multiples of $p$ times $x_s$ or $y_s$ times nonnegative powers of $T$. They also meet the cost bound since $\delta_s<2$ and $uP^{1+[s-i-1]}\le8/5$. The extracted monomial now has cost $c\cdot\alpha-u e_0$. Hence every coefficient of $\Phi(T+\iota_i(z))$ of degree below $e_0$ vanishes modulo $w^{l+1}$.

Choose the $q$ residue representatives. Their images have pairwise unit differences, so the powers of the $q$ corresponding linear polynomials are pairwise comaximal even over the coefficient quotient. Their monic product divides the nonzero reduction of $\Phi$. Therefore $q e_0\le m_0$, the required inequality. This argument uses integral orders only. In particular a strictly positive gain over the integer $l$ forces order at least $l+1$ even in a nondiscrete valuation ring.

**Saturated stack consequence.** Suppose a full collection of frames has $w^{b_0}$ dividing every depth-weighted coefficient $w^{\operatorname{depth}(\beta)}f_{g,\beta}$. In the preceding lemma take costs $d-E_i/2$ on the variables at the distinguished pair and the induced costs on all remaining variables. The difference is in $[2/5,8/5]$ since the largest coefficient difference of $E_i$ is $1+1/q\le6/5$. A minimum is attained for a nonzero block by the well ordering of integral orders at finitely many monomials. Apply the lemma to that translate. Its excess is nonpositive. Thus the minimum is at least $b_0$, and every term with excess $>2c$ after division of the weighted coefficient by $w^{b_0}$ vanishes modulo $w^c$. The Levi commutes with the depth weights, so this applies in every Levi frame of the divided stack. This proves the precision used in M48 §3.

## 2. A triangular unipotent chart for the depth sum

Work over the rational function field in all the shallow variables over $F$. This keeps a nonzero polynomial nonzero when viewed as a polynomial in the deep variables. Use rectangular parameters $A_{bj}$ with $0\le b<r$ and $0\le j<k-r$, where $j$ denotes column $r+j$. Allow arbitrary entries for $b\le j$, and set all others to zero. There are
$$
 M=r(k-2r)+r(r+1)/2
$$
independent entries. For every choice in the residue field of $W$ lift to the upper block unipotent with off-diagonal block $A$. At even letters write $X_{bs}$ for the shallow variables, and at odd letters $Y_{js}$ for them. The deep-variable point associated to $A$ has entries
$$
 z_{js}=\sum_{b\le j}\iota_s(A_{bj}) X_{bs}\quad(s\text{ even}),\qquad
 z_{bs}=-\sum_{j\ge b}\iota_s(A_{bj}) Y_{js}\quad(s\text{ odd}),
$$
where the embeddings are reduced. The group action adds these coordinates to the corresponding deep variables. Therefore every $f\in V_d$ vanishes at each point to ordinary multiplicity at least $d$.

Assign each even deep coordinate $j$ the integer $h_j=\min(2j+1,2r)$ and each odd deep coordinate $b$ the integer $h_b=1$. Put $\lambda_v=P^{h_v}$ for each deep variable $v$. The product of these integers is
$$
 \prod_v\lambda_v=P^{(R/2)(r^2+2r(k-2r)+r)}=q^M.
$$

**Recovering the parameters.** For any fixed letter $i$, the functions $A\mapsto\iota_i(A_{bj})$ are linear combinations over the rational function field of the functions $z_{v,s}^{P^t}$ with $s=i-t$ and $0\le t<h_v$. All these have weighted cost $P^t/\lambda_v<1$. To prove the assertion, use the Frobenius relation on the coefficients. The resulting equations are linear in the sought entries.

* If $i$ is even, the first $j+1$ even offsets $0,2,\ldots,2j$ solve column $j<r$, and the first $r$ solve any column $j\ge r$. The coefficient matrices have nonzero determinants because the different offsets involve disjoint sets of independent shallow variables and each determinant has distinct monomials. The offsets are distinct modulo $R$.
* If $i$ is odd, offsets $1,3,\ldots,2r-1$ first solve every column $j\ge r$. Descend from $j=r-1$ to $0$. The current odd equation in row $j$ recovers $A_{jj}$ since all higher columns are known and the earlier entries in that row are absent. Offsets $1,3,\ldots,2j-1$ solve the remaining $j$ entries of column $j$ by the same determinant argument. The step with $j=0$ uses just the odd equation.

This proves injectivity and gives exactly $q^M$ distinct points. For a coordinate at $s$, its $\lambda_v$ power at the points is linear in the entries at $i=s+h_v$. It is therefore represented there by a polynomial $g_v$ of cost strictly below 1. In this argument the cost of a deep monomial $Z^\alpha$ is $\sum_v\alpha_v/\lambda_v$.

**Multiplicity and cost.** The polynomials $L_v=Z_v^{\lambda_v}-g_v$ vanish at all the points. The products
$$
 Z^\alpha\prod_v L_v^{\gamma_v},
 \qquad 0\le\alpha_v<\lambda_v,\quad|\gamma|<d,
$$
span the joint jets of order below $d$. Indeed replace any occurrence of $Z_v^{\lambda_v}$ by $L_v+g_v$, expanding recursively in the remaining $Z$ variables. The replacement by $g_v$ decreases cost and the term with $L_v$ decreases residual cost by one. Costs are in a fixed discrete lattice. Products with at least $d$ factors $L_v$ vanish in the jets. The Chinese remainder theorem at distinct field points gives joint jet dimension equal to the number of these products, since there are $\prod_v\lambda_v$ points. They thus form a basis modulo the jet kernel. A polynomial all of whose terms have cost below $d$ never generates $d$ factors $L_v$ in this reduction. If its jets vanish, its entire expansion vanishes, proving that it was zero.

It follows that the projection of $V_d$ to its coefficients of cost at least $d$ is injective. Summing over $d\ge1$ counts each monomial at most its cost. Each variable at each letter has average exponent $n/k$ on $\mathcal M$ by permutation symmetry. The resulting average cost is $z_*$ in (1). For $r>1$ the triangular chart assigns strictly smaller costs to $r-1$ of the first $r$ even deep variables than the chart with independent diagonal entries alone. For $r=1$ the bounds agree at this step.

## 3. Counting the middle tests

I give the details to separate the residue estimate from the characteristic-zero construction. The proof uses the flag amplification of the source and computes the resulting determinant sum directly from permutation cycles.

**Amplification.** Write $C_h$ for the nonnegative real arrays whose adjacent excesses are at most zero, except at the distinguished pair where they are at most $h$. For real $D_s$ let $\Sigma(D)$ be the set of nonnegative arrays whose letter sums lie in $[D_s-1,D_s]$. Let $I$ be the preimage of the lower Borel. Put $m_1=q^t$, increasing to infinity. For every array $u$ of residues in $[0,m_1-1]$ choose an exponent $\gamma_u$ congruent componentwise to $u$ by adding a multiple of $m_1$ to the first coordinate in each letter so that its sum is in $[km_1,(k+1)m_1)$. Send $m_1^{kR}$ copies of $\bar U_y$ to
$$
 \sum_u X^{\gamma_u} f_u(X^{m_1}).
$$
This linear map is injective by the disjoint residue classes. Substitution $X\mapsto X^{m_1}$ commutes with reduced frames since their matrix entries lie in the $q$-element field.

Take one translate per left coset $(I\cap\mathcal L)\backslash\mathcal L$. Among all their terms of a nonzero image take one of least weight for weights $b$ on even letters and $-b$ on odd letters. Left action by $I\cap\mathcal L$ cannot decrease this weight, by triangularity of the reduced action and the opposite triangularity of the inverse transpose. The selected minimum is a minimum in all Levi frames. Section 1 applies with cost difference 1 to every adjacent pair internal to a block. Thus the corresponding excesses are nonpositive. At the distinguished pair the chosen exponent has the form $m_1\beta+\epsilon$ with $\beta$ from a Levi translate of $f_u$ and $\epsilon$ from the translated prefactor. The excess is at most $m_1(y+R(k+1))$ since each variable has excess weight at most 1.

Consequently the coefficient list on these flags with scaled exponents in
$C_{y+R(k+1)}\cap\Sigma(n+k+1)$ is injective on the original direct sum. The region is a bounded polytope, so dividing its lattice point count by $m_1^{kR}$ and taking the limit gives
$$
 \dim\bar U_y\le [\mathcal L:I\cap\mathcal L]\,
       \operatorname{vol}(C_{y+R(k+1)}\cap\Sigma(n+k+1)).              \tag{3}
$$

**Removing the one positive threshold.** Define $\epsilon_s=1$ on even letters and $-1$ on odd. The invertible linear change $\beta_{bs}=\epsilon_s(P\nu_{b,s+1}-\nu_{bs})$ gives, by telescoping the cyclic powers of $P$,
$$
 E_i(\beta)=(1-q^{-1})(\beta_{y_i}-(\nu_{a_0,i}-\nu_{a_0+1,i})).
$$
Set $t_b=2P^{2(r-1-b)}$ for $b<r$ and zero otherwise. Choose $\nu_{bs}=t_b$ on even letters and $Pt_b$ on odd letters. Its array $\sigma=\beta$ equals $(P^2-1)t_b$ on even letters and zero on odd ones. Even excesses are $(1-q^{-1})(P^2t_{a_0+1}-t_{a_0})$, odd ones $-(1-q^{-1})P(t_{a_0}-t_{a_0+1})$. Hence $\sigma\in C_{-1}$. Each letter sum is at most $2(P^{2r}-1)$. Translating the region of (3) by $(y+R(k+1))\sigma$ places it in $C_0\cap\Sigma(D')$ with
$$
 D'_s\le n+k+1+2(y+R(k+1))(P^{2r}-1)\le n(1+1/y).
$$

**The flag fraction.** The following identity applies to any such nonnegative slab.
$$
 \operatorname{vol}(C_0\cap\Sigma(D'))=\frac{\operatorname{vol}(\Sigma(D'))}
 {\prod_{b=1}^k (q^b-1)/(q-1)} ,                                      \tag{4}
$$
where the denominator means $\prod_{b=1}^k ((q^b-1)/(q-1))$.

To see it, permit one permutation $\pi_s$ per letter in the change of variables, replacing $\nu_{bs}$ on the right by $\nu_{\pi_s(b),s}$. Letter sums are independent of these permutations. By elimination around the circle the absolute Jacobian is
$$
 J_\pi=q^k\prod_{\text{cycles }C\text{ of }\pi}(1-q^{-|C|}),
$$
where $\pi$ is the ordered product around the circle. Indeed after factoring out $P$ per coordinate and shifting letters the transformation has the form identity minus a weighted cycle permutation with weight $1/P$. Each cycle of length $d$ in the product gives a cycle of length $Rd$ on all the coordinates. Signs of entire letter rows do not affect the absolute value.

For fixed $\nu$, sum the positivity indicators of all these maps with signs $\prod_s\operatorname{sgn}(\pi_s)$. This equals the product of determinants with entries $1_{\epsilon_s(P\nu_{b,s+1}-\nu_{c,s})>0}$. Sort each letter decreasingly. The sorting signs cancel because every letter occurs on both sides. Away from equality walls a determinant for two decreasing lists $x,y$ with entries $1_{x_b>y_c}$ equals one precisely when $x_1>y_1>x_2>y_2>\cdots>x_k>y_k$, zero otherwise. This follows by successively subtracting adjacent rows of the nested indicator matrix. Transpose for the reverse sign. Thus the product equals the indicator of interlacing in all the sorted frames. By the excess identity this is exactly positivity and membership in $C_0$ for the identity map on the sorted chamber. These inequalities already enforce the sorting, since positive $\beta_{y_i}$ requires $\nu_{a_0,i}>\nu_{a_0+1,i}$. All discarded walls have measure zero.

Integrate with the common letter-sum constraints. There are $(k!)^R$ chambers and $(k!)^{R-1}$ choices for any fixed product permutation. Dividing by the identity Jacobian factor gives the volume fraction
$$
 \frac{(1-q^{-1})^k}{k!}\sum_{\pi\in S_k}
 \operatorname{sgn}(\pi)\prod_C(1-q^{-|C|})^{-1}.
$$
The sum divided by $k!$ is the coefficient of $z^k$ in
$$
 \exp\left(\sum_{d\ge1}\frac{(-1)^{d-1}z^d}{d(1-q^{-d})}\right)
   =\prod_{m\ge0}(1+zq^{-m}).
$$
Indeed permutations with $l_d$ cycles of length $d$ have count $k!/\prod_d d^{l_d}l_d!$. The product satisfies $F(z)=(1+z)F(z/q)$, so the coefficient is $q^{-k(k-1)/2}/\prod_{b=1}^k(1-q^{-b})$. This proves (4).

The product $[\mathrm{GL}_k(W):\mathcal P][\mathcal L:I\cap\mathcal L]$ equals the complete flag number in (4), by reduction and refinement of a two-block flag. Each width-one simplex slab has volume bounded by $(D'_s)^{k-1}/(k-1)!$ by integrating the simplex density. Equations (3)–(4) now give
$$
 [\mathrm{GL}_k(W):\mathcal P]\dim\bar U_y
 \le (1+1/y)^{R(k-1)}B\le(1+\kappa)B,
$$
since $R(k-1)/y\le\kappa/2$ and $\exp(\kappa/2)\le1+\kappa$ for $0\le\kappa\le1$.


## 4. A smaller integral average and the pairing

### 4.1 Block tensor traces

Write $b_0=r^2+(k-r)^2$ for the number of entries of a generic two-block diagonal matrix $Y$, and $t_0=(b_0-1)\lfloor\log_p D\rfloor$. For any $d\le D$ and any exponent vector $\alpha$ on these entries of degree $d$,
$$
 v_p\binom d\alpha
 =\sum_{m\ge1}\left(\left\lfloor d/p^m\right\rfloor
       -\sum_i\left\lfloor\alpha_i/p^m\right\rfloor\right)
 \le (b_0-1)\lfloor\log_p D\rfloor.
$$
This follows by counting multiples of $p^m$ in the factorials. Define on degree $d$ polynomials an operator on $T_d=(O^k)^{\otimes d}$ by
$$
 J(Y^\alpha)=\frac{p^{t_0}}{\binom d\alpha}
 [Y^\alpha](Y^T)^{\otimes d}.
$$
It is integral. Over the fraction field this is $p^{t_0}$ times the symmetrized tensor product replacing each $Y_{bc}$ by $E_{cb}$. For any block diagonal $H$ induced from a Levi element at the given embedding, this gives
$$
 J(f^{[H]})=H^{\otimes d}J(f)(H^{-1})^{\otimes d},
 \quad f^{[H]}(Y)=f(H^{-1}YH),\quad
 \operatorname{tr}J(f)=p^{t_0} f(I).
$$
The trace formula follows on monomials by taking products of the traces of the matrix units. The statements descend to the integral lattice.

Set $x_b=(1_{b=r}-1_{b=r-1})/P^\ell$. Give a tensor word the sum of its letter-index weights $x_b$. Give a monomial the row weight and column weight obtained by counting those indices in its entries. A matrix $J(Y^\alpha)$ is supported from words of the row weight to words of the column weight.

Fix a real threshold $T$. Take the submodule $N_d$ generated by all Levi images of all standard tensor words of weight $>T$. Two useful facts follow by elementary interpolation.

1. The coefficient matrices of $(Y^T)^{\otimes d}$ are in the integral span of the values at the invertible block diagonal matrices lifted from the residue field. Indeed, the degree-$d$ monomial evaluation matrix on those points has full column rank after reduction. A relation would give a polynomial whose product by the two-block determinant vanishes on the whole residue grid. Its degree $d+k<q$ forces it to vanish identically, by univariate interpolation one variable at a time. The monomial matrix therefore has a unit maximal minor over $O$. In particular $J(f)$ preserves $N_d$.
2. The same coefficient spanning argument shows that finitely many of the generating orbit vectors span $N_d$. A finite matrix over the valuation ring can be diagonalized by least-valuation elimination, so $N_d$ is free. Choose a basis from the generating orbit vectors by reducing in $N_d/\mathfrak m N_d$ and choosing a nonzero maximal minor there. This uses intrinsic coordinates of $N_d$ and requires no primitivity of its embedding in $T_d$.

Define $\mu_>(f)=\operatorname{tr}(J(f)|N_d)$, $\mu_{\mathrm{all}}(f)=p^{t_0} f(I)$, and $\mu_\le=\mu_{\mathrm{all}}-\mu_>$. Add the functionals degree by degree up to $D$. They have the following properties.

* All are invariant under the indicated Levi conjugations. Each kills monomials with unequal row and column weights since the corresponding $J$ squares to zero, also on $N_d$.
* $\mu_\le$ kills any monomial with row weight $>T$. The high input words already belong to $N_d$, and all other words are killed by that $J$. Its whole image lies in $N_d$, so its restricted and ambient traces agree over the fraction field and hence over $O$.
* $\mu_>$ is an integral sum of functionals $f\mapsto l(f^{[H]})$, where $l$ kills every monomial of row weight $\le T$. Indeed a basis vector is $(H')^{\otimes d}e_u$ with $u$ high. Its trace contribution is the associated coordinate functional on $N_d$ applied to $(H')^{\otimes d}J(f^{[(H')^{-1}]})e_u$. This is an integral functional with the required support. Extend it by zero to the other degrees.

These are all the averaging assertions needed. Using a two-block variable from the start is what permits $b_0$ in place of $k^2$.

### 4.2 Matrix products and their weights

Use one independently labeled block diagonal variable $Y_s$ per letter, with the corresponding embedding in each trace construction. Define
$$
 \psi_{s,d}=Y_{s-d}^{(P^d)},\qquad
 A_{s,m}=\psi_{s,m-1}\cdots\psi_{s,0} .
$$
Parenthesized powers are entrywise. Form a matrix $C_s$ by taking row $b$ of $A_{s,\ell+d_{bs}}$ for even $s$ and row $b$ of its transposed adjugate for odd $s$. Put $\mathscr F(Y)=\bigotimes_s\operatorname{Sym}^n(C_s)$ in the monomial coefficient convention. It equals the identity at $Y_s=I$ for all $s$. Every entry has degree in each variable group at most $D$, since each factor uses at most $k$ paths of length at most $\ell+1$ and each step has degree at most $P^\ell$.

Given $h\in\mathcal L$ write $H_s=\iota_s(h)$. Replace each step by
$$
 \widehat\psi_{s,d}
 =H_s(H_{s-d}^{-1}Y_{s-d}H_{s-d})^{(P^d)}H_s^{-1}.
$$
Let $\widehat{\mathscr F}_h$ use these steps. The Frobenius congruence gives $\widehat\psi_{s,d}=\psi_{s,d}+p\cdot(\text{integral polynomial matrix})$, with every term of the correction homogeneous of degree $P^d$ in that variable group. Direct multiplication, with inverse transpose for odd letters, gives
$$
 \widehat{\mathscr F}_h=\rho(h)\mathscr F(Y^{[H]})\rho(h)^{-1}.            \tag{5}
$$
This also holds for the row-dependent lengths, since the Levi preserves the depth partition for each letter.

Here is the specific estimate needed on the monomials. Fix a distinguished variable group $i$, and consider an entry in row $\beta$ of $\widehat{\mathscr F}_h$. If a monomial $\nu$ of this entry has equal row and column weights in all groups except possibly $i$, and its coefficient is nonzero modulo $w^c$, then
$$
 \left|E_{i+\ell}(\beta)-\operatorname{rowwt}_i(\nu)\right|< c .            \tag{6}
$$
To prove it, assign the entries $(b,b')$ of group $t$ the weights
$$
 \Omega_t(b,b')=
 \begin{cases}
 x_b&t=i,\\
 (x_b-x_{b'})P^{[t-i]}/q&t\ne i.
 \end{cases}
$$
Define $\alpha_{s,d}(b)=x_bP^{d+[s-d-i]}/q$. An original step $(b,b')$ at $d$ has weight
$\alpha_{s,d+1}(b)-\alpha_{s,d}(b')$ if $s-d\ne i$. Otherwise the difference between the step weight and this expression has magnitude at most $P^{-\ell}$ since $d\le\ell\le R$. Each path therefore telescopes, with the starting contribution of size at most $P^{-\ell}$. On an odd letter the minor omits the output row $b$ and uses all other rows. Since the $\alpha$ sum over rows is zero the endpoint sum is $-\alpha_{s,\ell+d_{bs}}(b)$. For an even letter it is $+\alpha_{s,\ell+d_{bs}}(b)$. Summing these signs with the output exponents yields exactly $E_{i+\ell}(\beta)$, from the definition of $x$ and $2\ell=R$. Thus the total discrepancy before corrections is at most $Rnk(\ell+2)P^{-\ell}<1$.

Any term of a corrected step has weight of magnitude at most 1, since its degree is $P^d$ and $|\Omega_t|\le P^{-\ell}$, also when $t\ne i$ by $2/P\le1$. Compare it to the formal weight of the original step with the same indices, whether that entry was present or zero. The change costs at most 2. A product with $b$ corrections is divisible by $w^{2b}$. For a coefficient surviving modulo $w^c$ at least one summand has $b\le(c-2)/2$, since $c$ is even. Its total error is below $1+2b\le c-1$. The balance conditions leave just the row weight of group $i$ in the sum of all the $\Omega$ weights. This proves (6).

### 4.3 The integral matrices

Write $v_0=(k-1)\lfloor\log_p n\rfloor$. The diagonal entries
$$
 b_\beta=\prod_s \frac{p^{v_0}}{\binom n{\beta_s}},\qquad
 b'_\beta=\prod_s\binom n{\beta_s}
$$
are integral by the factorial bound in §4.1. Put $D_b=\operatorname{diag}(b_\beta)$ and likewise $D_{b'}$. For the monomial basis the coefficient at $\beta$ in the substitution of $\alpha$ by a matrix $M$ is the sum over arrays of counts with row sums $\beta$, column sums $\alpha$ of the monomial in $M$ times $\prod_c\alpha_c!/\prod_{bc}m_{bc}!$. Multiplication by $1/\binom n\beta$ makes the summand symmetric under transposition and interchange of $\alpha,\beta$. This proves the transpose identity of (2) for the tensor product, including the inverse-transpose letters.

Use threshold $T=y-c$ at each group, and set
$$
 Z=(\bigotimes_i\mu_{\le,i})(\mathscr F)\ D_{b'} .
$$
The functional is applied entry by entry. With all $\mu_{\mathrm{all}}$ in place of $\mu_\le$, left multiplication by $D_b$ gives exactly $p^{e_*} I$ since $D_bD_{b'}=p^{Rv_0}I$.

To check the image of $Z$ after any Levi translation $\rho(h)$, use invariance and (5) to apply the same tensor functional to $\widehat{\mathscr F}_h$ followed by the integral right factor $\rho(h)D_{b'}$. At an output excess $E_{i+\ell}>y$ all surviving monomials have row weight at most $y-c$ at $i$ and are balanced elsewhere. Equation (6) makes their coefficients zero modulo $w^c$. This proves the first assertion in (2).

For the pairing, telescope the difference between the full tensor and the tensor of low means, one group $i$ at a time. The difference at $i$ is a high mean. Use its integral expression in §4.1 as a sum of conjugated high-supported functionals. Every other mean is invariant under the same change of variables, so (5) places the inverse Levi action on the left and the direct Levi action on the right. With the transpose identity, the transformed left row is
$$
 t^T D_b\rho(h)^{-1}=(\rho(h^{-T})t)^T D_b.
$$
Terms with $E_{i+\ell}>y-2c$ are zero modulo $w^c$ by the test on $t$. All other terms meet a monomial support with group-$i$ row weight $>y-c$ and balance at every other group. Again (6) forces vanishing. This proves the second assertion in (2) without dividing by any diagonal entry.


## 5. Insertion on the marked orbit

This section specifies the dependence on the December continuation. It makes the improved bound on the actual ordered product explicit. Let $C$ denote the full column dimension, $X$ the class set and $H_0$ the spectator set, so $C=|X||H_0| B$. Use the integral chart and both incidence bijections of M48 §1. The source for the local data is [MarkedPrimeType](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Columns/MarkedPrimeType.lean#L22-L60) up to the construction of the twisted letter data, and the coordinate formula of [TwistedHeckeType](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Columns/TwistedHeckeType.lean#L161-L247). Retain the orbit order, full marking, integral representatives with free level, local correspondence, and Schur and spectator coordinates used there.

On each of the two ends of the correspondence take the actual stack $J_i=Q_i A_i$, with $Q_i$ a saturated basis and $R_iQ_i=I$. The full-frame argument of M48 §2 bounds the two determinant costs together by the same integer
$$
 D_0=|X||H_0|\sum_{d=1}^{nR}\dim V_d\le C z_*.
$$
Indeed, for each Smith pivot $\xi$ count the integers $0\le\tau<nR$ with $\xi\nmid w^\tau$. By the identity frame $\xi\mid w^{nR}$, and the count is at least $2v(\xi)$. For a fixed $\tau$ the corresponding reduced domain vectors are independent in copies of $V_{\tau+1}$ since every translated coefficient at depth $\le\tau$ is a nonunit. The factor $1/2$ per end is retained. The test on the saturated columns follows from §1, after clearing each column by a sufficiently large integral power of $w$.

With the spectator action $u_e$ on each edge take
$$
 Q=Q_1,\qquad
 \beta=Q_2^T\operatorname{blockdiag}_e(u_e\otimes D_b),\qquad
 M=\operatorname{blockdiag}_e(u_e^{-1}\otimes Z)R_2^T .
$$
Here $e$ as a subscript ranges over edges. Since $y-2c\ge2c$, (2) acts on the columns of $Q_2$. Thus $\beta M\equiv p^{e_*}I\bmod w^c$. Both $Q$ and $M$ meet every excess test at threshold $y$ modulo $w^c$. Equations (1) and the edge count bound the simultaneous residue kernel dimension by $(1+\kappa)C$.

For completeness let $d$ be the number of Smith pivots of $\beta Q$ with value $>e_*$, including zeros. In Smith coordinates select the $d$ bad rows by a matrix $P_1$ and choose an integral right inverse $S_1$ to $P_1$. Thus $P_1\beta Q\equiv0\bmod p^{e_*}\mathfrak m$. The extra columns $Z_1=(I-QR_1)MS_1$ satisfy $R_1Z_1=0$ and $P_1\beta Z_1=p^{e_*}B_1$ with $B_1$ integral invertible. Therefore $[Q\ Z_1]$ has an integral left multiplier giving $p^{e_*}I$, with rows $p^{e_*}R_1$ and $B_1^{-1}P_1\beta(I-QR_1)$. Saturating costs at most $e_*$ on each pivot, so the columns still pass the residue tests since $c/2=e_*+1$. Independence gives $C+d\le(1+\kappa)C$.

The unchanged weighted transpose identity gives
$$
 A_2^T(\beta Q)A_1=Y_\lambda\,\operatorname{diag}_{\mathrm{source}}(I_{H_0}\otimes D_b)
$$
for the actual integral marked operator. Set $j=\operatorname{jetCeil}(p)$. Write $\nu_j(Y)$ for the determinant valuation of the lattice $YL_0+p^jL_0$ on $L_0$ of integral columns. The right diagonal is integral. Applying capped product subadditivity from M48 §4 and including both endpoint costs gives
$$
 \nu_j(Y_\lambda)\le D_0+e_* C+j\lfloor\kappa C\rfloor.
$$
In particular this is an integer allowance for a determinant divisor, also in the presence of zero intermediate pivots.

Let $H$ be the number of tops, $m$ the repetition count and $\Lambda$ the full mark set. At a served nonlevel prime the orbit data give $H=R|\Lambda|$. The actual ordered product $Y=(\prod_{\lambda\in\Lambda}Y_\lambda)^m$ has
$$
 \nu_j(Y)\le m|\Lambda|(D_0+e_* C+j\lfloor\kappa C\rfloor)
 \le C\frac{Ha}{p}
 \left(\frac{mp}{2P^{2r}}+\frac{3}{m^3}\right).                       \tag{7}
$$
In fact the even tail contributes at most $mp/(2P^{2r})$. The two small blocks in $z_*$ contribute at most $mrp/(kP)\le1/(2m^4)$ using $r\le m$, $k\ge2m^6$. The scalar and bad pivots contribute at most $1/m^3$ and $3/(2m^3)$ as in M48 §4 since $e_*\le e$. The right side in (7) permits the original weaker envelope as well.

### From (7) to the selected-family price

The use here of the hybrid scale and physical transfer is **conditional on the retained lift, gauge and global inputs** specified below. Set $L=\log b$ and $\mathcal B=faL^3$. For the selected prefix fix its positive rational scale and ordinary rows before making any local choices. Let $t$ be its set of tags. At each nonlevel exceptional prime the determinant bound (7) is in the original integral jet lattice. That lattice lies in the enlarged scaled source of M48 §5 since the scale allowance $s_*=m|\Lambda| e$ may be kept at the old value and the needed residual depth is at most $j$. For direct physical use, the two retained gauge bounds there imply integrality after the same scale on every ramified combination in the jet lattice. Pull back one copy per tag under the map whose columns are preimages of the selected rows. The rectangular pullback of M48 §4 yields one clearing matrix of cost at most $|t|$ times (7) times $\log p$, simultaneously for every permitted twist at that place. This uses the seesaw and good-projector identities on the ramified sum. A source lattice estimate by itself does not imply the physical statement.

One can also keep the exact [selected endpoint price](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S34Plus/SelectedEndpointSupply.lean#L160-L183). Indeed $P^r\ge\max(p,m)$, $H\le f$, $m\ge2$, and the bracket in (7) is at most $1$. Thus the bound fits $(129/L)\operatorname{loss}(p)C$ since $\operatorname{loss}(p)\ge fL^2a/p$. The price improvement is available without changing that receiver.

For a sharper total use the elementary dyadic estimates in M48 §6,
$$
 \sum_{p\in E'}\frac{m\log p}{P^{2r}}\le4\log2+\frac8{\sqrt m},
 \qquad
 \frac{3}{m^3}\sum_{p\in E'}\frac{\log p}{p}\le\frac L{m^3}.
$$
The sum of the new brackets after multiplication by $\log p/p$ is at most $2\log2+4/\sqrt m+L/m^3<1.39$, as $m\ge L^{50}$ and $L\ge64$. The single level Fourier charge remains $|t|C\,4mfb\log N\le|t|C\,480faL$. The other primes use the zero-index branches. Thus an available total price is
$$
 \boxed{\delta\le |t| C \mathcal B
       \left(\frac{480}{L^2}+\frac{1.39H}{fL^3}\right)}.                \tag{8}
$$
This is below the selected cap if $|t|C\le5\,\mathrm{rowDim}\log(1+b^2)$. The factor 1.39 replaces 2.78 on the nonlevel term only. The level term is unchanged. The price bound is independent of the local choice of full marks.

## 6. Dependency boundary

| Previous input in M48 | Disposition in this note |
|---|---|
| Root inequality on the two required frame families | Direct one-variable proof, §1 |
| Deep-form bound | Triangular unipotents and a multiplicity count, §2 |
| Excess dimension bound | Flag amplification and cycle determinant identity, §3 |
| Approximate projector and transpose | Integral block traces and path weights, §4 |
| Shifted Smith costs, capped products and rectangular pullback | Uses M48 §§2–4 with the new constants in §5 |
| Actual integral Hecke chart, free representatives, field and orbit facts | Retained M48 §1 and the source coordinate identities |
| Lift move, chain, jet, seesaw, restriction, good projector and physical gauge | Retained M48 §5. They are necessary to turn (7) into a claim about the physical rows |
| Existence of the original near-spanning prefix with controlled ordinary size and common scale, level Fourier and ordinary branches | Retained global arithmetic. The budget argument is on that selected family |
| Exact Lean qualification and transitive origin checks | Outstanding |

Equations (1)–(2) are local mathematical conclusions under the displayed twisted-letter hypotheses. Equation (7) uses the marked chart. Equation (8) needs the additional physical and global inputs. A smaller numerical price does not measure the number of surviving proof dependencies. In particular no claim of an independently proved prime upper, native spectral estimate or RH follows from this note.
