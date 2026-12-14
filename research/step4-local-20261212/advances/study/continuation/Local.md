# Local proof for the marked operator

This note supplies the local polynomial arguments used in §§1–3 of M48. It uses the two-block parahoric, alternating standard and contragredient letters and one-row weight of the marked columns. It proves the two dimension bounds, integral excess tests and approximate projector with an exact transpose identity. No spectral assertion about Hecke operators is used.

The mathematical antecedents are [the TwistedHecke files at d50f2d21](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/TwistedHecke), principally RootLemma, DeepFormCost, Counting, InterlacingCone, ClassMeans, FrobeniusFactors and ElementaryDivisors. They retain the Alpöge / Claude / Anthropic attribution and Apache-2.0 provenance of upstream lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207. The arguments below are on paper.

## 1. Local data

Use $R$ cyclic letters, $R=2\ell$, $n=a$, $P=p^o$, $q=P^R$, $p\ge13$, $1\le r\le k/2$. Suppose $W$ is a local ring with residue field $\mathbb F_q$, $O$ is the coefficient valuation ring with $v(p)=1$, $w^2=p$ and residue field $K$. Write $\iota_s:W\to O$ for the letter maps. The required arithmetic congruence is
$$
 \iota_{s+1}(u)\equiv\iota_s(u)^P\pmod{pO}.
$$
Each map induces a residue embedding. In fact for $u$ in the maximal ideal of $W$, $1-u^{q-1}$ is a unit. Cycling the congruence gives $\iota_s(u)(1-\iota_s(u)^{q-1})\in pO$.

Put $G=\mathrm{GL}_k(W)$. On a column of monomial coefficients, $\rho(g)$ is substitution taking the variable $X_{b,s}$ to the linear combination with coefficients in column $b$ of $\iota_s(g)$ for even $s$ and $\iota_s(g^{-T})$ for odd $s$. There are $M=\binom{n+k-1}{k-1}^R$ monomials of degree $n$ per letter. Number rows from zero. A variable is deep for $b\ge r$ on even letters and $b<r$ on odd letters. Depth counts all deep powers.

For adjacent rows $b,b+1$ denote their variables by $(x_s,y_s)$ in that order on even letters and reversed on odd letters. For a fixed letter $i$, put
$$
 t_s=P^{[s-i]_R},\qquad e_i=q,\qquad e_s=t_s\ (s\ne i),\qquad
 E_{i,b}(\alpha)=\frac{1}{q}\sum_s(e_s\alpha(y_s)-t_s\alpha(x_s)).
$$
Here $[\,]_R$ takes values $0,\ldots,R-1$. Write $E_i=E_{i,r-1}$ and $L$ for the block Levi of sizes $r,k-r$. Over $K$, let $V_d$ consist of forms supported in depth $\ge d$ in every $G$ frame. Let $U_y$ consist of forms supported on $E_i\le y$ for all $i$ in every $L$ frame. Over $O$ the analogous excess condition modulo $w^c$ means each forbidden coefficient belongs to $w^c O$ in every $L$ frame.

## 2. A root inequality with the actual signs

Give variables real weights $h$, with $\Delta_s=h(y_s)-h(x_s)\in[0.4,1.6]$. Give a nonzero coefficient order $\lfloor 2v\rfloor$ over $O$ and zero over $K$, and give zero coefficient order $+\infty$. Suppose a term $\alpha$ in $f$ of coefficient order $j$ minimizes order plus $h$ among all translates by a group containing the two-row $\mathrm{GL}_2(W)$. Then $E_{i,b}(\alpha)\le0$.

To prove this fix $i$ and use a parameter $T$. Write $m(x_s)=qt_s$, $e(y_s)=e_s$ and zero elsewhere. Let $\pi$ merge $y_i$ into $x_i$, $\omega=\Delta_i/q$ and $\epsilon_s=-1$ when $s$ and $i$ have equal parity, $+1$ otherwise. Make the substitution $S$ fixing unrelated variables,
$$
 (x_i,y_i)\mapsto (x_iT^q,x_i),\qquad
 (x_s,y_s)\mapsto
 (x_sT^{qt_s}-\epsilon_s y_sT^{t_s},\
 y_s-\epsilon_s x_s)\quad(s\ne i).
$$
Take $\Phi(T)$ to be the coefficient at $\pi\alpha$ in $Sf$ modulo $w^{j+1}$, or in $K$ when working over $K$. Give $T$ weight $-\omega$ and variables weight $h+\omega m$. The first summands conserve weight and the two corrections strictly increase it by $\Delta_s-t_s\omega$ and $t_s\Delta_i-\Delta_s$, respectively. Here $t_s/q\le1/P$ and $t_s\ge P$ for $s\ne i$. Since merging preserves $h+\omega m$, a degree larger than $m\cdot\alpha$ at $\pi\alpha$ would require coefficient order strictly above $j$. At equality no correction survives and $\pi\alpha,m\cdot\alpha$ determine $\alpha$. Thus $\Phi$ has degree exactly $m\cdot\alpha$ with nonzero leading coefficient.

For $u\in W$ take the swap times the upper transvection with parameter $-u$ if $i$ is even and $u$ otherwise. It acts by $x_s\mapsto y_s$, $y_s\mapsto x_s+\epsilon_s\iota_s(u)y_s$. Apply $S$ after this action to the inverse translate of $f$, and replace $T$ by $B=T+\iota_i(u)$. Give $T$ weight $\omega$ and variables weight $h-\omega e$. At $i$ the images are $x_i$ and $x_i(B^q-\iota_i(u))$. At $s\ne i$ they are
$$
 y_s-\epsilon_s x_s,\qquad
 x_s(B^{qt_s}-\iota_s(u))-\epsilon_s y_s(B^{t_s}-\iota_s(u)).
$$
The second correction in $S$ is essential for the constant term of the $x_s$ factor. Each parenthesis $B^d-\iota_s(u)$ equals $T^d$ modulo $p$ by cycling Frobenius. The leading powers have at least the input weights by the same two gap inequalities. Error coefficients have order at least 2, enough to pay for any $\Delta_s$ or $\omega e_s$. Merging preserves $h-\omega e$. At $\pi\alpha$, degrees below $e\cdot\alpha$ now require order above $j$. Hence $T^{e\cdot\alpha}\mid\Phi(T+\iota_i(u))$ for every $u$. Representatives of the $q$ residues give pairwise unit differences, so the product of the monic powers divides $\Phi$, even over the quotient ring. Thus $q(e\cdot\alpha)\le m\cdot\alpha$ as required.

In particular suppose all frames have order plus depth at least $b_0$. Minimize order plus $h=\mathrm{depth}-E_i/2$ across frames. The gaps are $1-(e_s+t_s)/(2q)$ in the allowed range. A minimum exists by discreteness of the orders at the finitely many monomials. The root inequality makes the minimum at least $b_0$. After multiplying by $w^{\mathrm{depth}}$ and dividing by $w^{b_0}$ all terms with $E_i>2c$ therefore vanish modulo $w^c$. This includes every Levi translate since the depth diagonal commutes with $L$. This proves the integral tests on both saturated stacks of M48 given the frame coverage there.

## 3. End count by interpolation with multiplicity

For $R>2r$ one has the slightly stronger estimate
$$
 \sum_{d=1}^{nR}\dim V_d
 \le nRM\left(\frac{k-2r}{2k P^{2r}}+\frac{r}{kP}\right).
$$

Work over the rational function field in the shallow variables over $K$. Consider matrices $A$ over $\mathbb F_q$ supported on $(b,r+b)$ for $0\le b<r$ and on $(b,l)$ for $0\le b<r,\ l\ge2r$. They lift with square zero. Substitution by $1+A$ fixes shallow coordinates and translates the deep coordinates by a point $\lambda(A)$ with entries
$$
 \lambda_{l,s}=\sum_{b<r}A^{(s)}_{bl}X_{b,s}\quad(s\text{ even},\ l\ge r),\qquad
 \lambda_{b,s}=-\sum_{l\ge r}A^{(s)}_{bl}X_{l,s}\quad(s\text{ odd},\ b<r),
$$
where $(s)$ denotes the residue embedding. Every $f\in V_d$ vanishes with multiplicity at least $d$ at these points in the deep coordinates.

Assign a deep coordinate $v$ cost $1/\kappa_v$, with $\kappa_v=P$ for row $<2r$ and $P^{2r}$ otherwise. All $A^{(i)}_{bl}$ can be recovered as polynomials of cost strictly below 1 on this set. For fixed $l\ge2r$ choose one $j$ from each pair $2h,2h+1$ with $0\le h<r$ making $s=i-j$ even. The $r$ equations
$$
 \lambda_{l,s}^{P^j}=\sum_{b<r}X_{b,s}^{P^j}A^{(i)}_{bl}
$$
have invertible coefficient matrix, by specializing the distinct sets of shallow variables to the rows of the identity. Recover $A^{(i)}_{b,r+b}$ directly from $\lambda_{r+b,i}$ for even $i$, and from $\lambda_{b,i}$ after subtracting the regular columns for odd $i$. This proves injectivity and expresses each $\lambda_v^{\kappa_v}$ by a polynomial $g_v$ of cost below 1, using the shifted embedding and powering the shallow scalars.

There are exactly $q^{r(k-2r+1)}=\prod_v\kappa_v$ points. Put $D_v=X_v^{\kappa_v}-g_v$. The products $X^\alpha D^\beta$, $0\le\alpha_v<\kappa_v$, are triangular with distinct top monomials and all lower terms strictly cheaper. By induction on the discrete costs they are a basis. For jets of order below $d$ at all points, those with $|\beta|\ge d$ vanish. The rest span by the Chinese remainder theorem and their number equals the dimension of the jet space. Hence no nonzero polynomial of cost $<d$ vanishes to that multiplicity. Projection onto monomials of cost $\ge d$ is injective on $V_d$. Summing in $d$ charges at most the cost of each monomial. The mean power at each coordinate is $n/k$ by symmetry. Counting $rR$ deep coordinates of cost $1/P$ and $(k-2r)R/2$ of cost $1/P^{2r}$ proves the bound.


## 4. Middle count by alternating interlacing

Write $\mathcal P$ for the lower block parahoric, with upper-right block zero on reduction. Assume
$$
 y\ge1,\qquad 2(R+2)k/y\le\kappa\le1,\qquad
 (y+R(k+1))kP^{3r}+k+2\le n/y .
$$
Then $[G:\mathcal P]\dim U_y\le (1+\kappa)M$.

First consider the cone $\mathcal C$ of nonnegative real exponents with every $E_{i,b}\le0$, including the crossing root. In any bounded slab given by intervals on the sums within letters its volume is $1/F_k(q)$ times the volume of the nonnegative part of that slab, where
$$
 F_h(q)=\prod_{j=1}^h\frac{q^j-1}{q-1}.
$$
Here is a direct proof. For vectors $\nu_i\in\mathbb R^k$ form
$$
 (B_g\nu)_i=(-1)^i(P\nu_{i+1}-g_i\nu_i)
$$
with independent permutations $g_i$ and put $B=B_1$. Sums within letters do not depend on $g$. Elimination around the cycle gives $|\det B_g|=\det(qI-\pi)$ where $\pi=g_{R-1}\cdots g_0$. Indeed the first $R-1$ equations solve for successive vectors with determinant factor $P^{k(R-1)}$, canceled by scaling the last equation. In particular $|\det B|=(q-1)^k$. Telescoping gives
$$
 E_{i,b}(B\nu)=(1-1/q)\big((B\nu)(y_i)-\nu_{b,i}+\nu_{b+1,i}\big).
$$
Thus $\mathcal C$ forces each $\nu_i$ to be decreasing, and for decreasing vectors it is exactly the interlacing of $\nu_i$ and $P\nu_{i+1}$, the latter leading on even $i$ and the former on odd $i$.

Integrate $\sum_g(\prod_i\operatorname{sgn} g_i)\,\mathbf1_{B_g\nu\ge0}$ with the slab constraint in the image. Each summand is integrable since its restricted support is bounded. The sum factors into determinants with entries $\mathbf1_{(-1)^i(P\nu_{a,i+1}-\nu_{b,i})\ge0}$ in row $a$, column $b$. Sorting each vector decreasingly costs no overall sign as each permutation occurs twice. Off the equality walls, on even steps the rows are nested suffixes, on odd steps nested prefixes. Independence requires distinct nonempty lengths, giving the triangular matrix with diagonal ones precisely in the indicated interlacing. Therefore the integral is $(k!)^R\operatorname{vol}(\mathcal C\cap\mathrm{slab})/(q-1)^k$. On changing variables separately it also equals $(k!)^{R-1}$ times the nonnegative slab volume times $\sum_\pi\operatorname{sgn}\pi/\det(qI-\pi)$. To evaluate the last sum divided by $k!$, expand in disjoint cycles. A cycle of length $j$ contributes $(-1)^{j-1}/(q^j-1)$, so the generating series is
$$
 H(t)=\exp\left(\sum_{j\ge1}\frac{(-1)^{j-1}t^j}{j(q^j-1)}\right)
 =\prod_{h\ge1}(1+t/q^h).
$$
Using $H(qt)=(1+t)H(t)$ gives the coefficient $1/\prod_{j=1}^k(q^j-1)$ and proves the volume formula.

For the dimension comparison fix $m_0=q^d$ tending to infinity. Independently choose $f_u\in U_y$ for all residues $u\in\{0,\ldots,m_0-1\}^{kR}$. Pack them into
$$
 F=\sum_u X^{\gamma(u)}f_u(X^{m_0}).
$$
In each letter add to one coordinate of $u$ the multiple $m_0(k-\lfloor\sum_b u_{b,s}/m_0\rfloor)$ to obtain $\gamma(u)$. This map of tuples to forms is injective by residues. Degree per letter lies in $m_0[n+k,n+k+1)$. Choose the weight $h(X_{b,s})=(-1)^s b$ so every root gap is one. Among $L$ translates a least weight for nonzero $F$ occurs at one of $F_r(q)F_{k-r}(q)$ left-coset representatives for the subgroup reducing to blockwise lower triangular matrices acting on the left. Indeed multiplying on the left by this subgroup never decreases the minimum and its inverse has the same property. The flag counts follow by choosing a line, then a line in the quotient and continuing.

A minimizing monomial $\alpha$ in this representative satisfies $E_{i,b}\le0$ off the crossing by §2. For the crossing, substitution commutes with the $m_0$-power on variables because the residue matrices are defined over $\mathbb F_q$. Every monomial of the translated prefactor has excess at most $m_0R(k+1)$. Thus $\alpha/m_0$ lies in the slab just given, with crossing bound $Y=y+R(k+1)$. Projecting all representative translates onto these candidate monomials is injective. Divide the resulting dimension inequality by $m_0^{kR}$ and pass to volume by Riemann sums for the bounded polytope.

Translate that polytope into $\mathcal C$ by adding $YB\nu$, where $u_b=2P^{2(r-1-b)}$ for $b<r$ and zero otherwise, $\nu_{b,i}=u_b$ for even $i$, $Pu_b$ for odd $i$. The entries of $B\nu$ are $(P^2-1)u_b$ on even letters and zero on odd ones. They lie in $[0,P^{3r}]$. The telescoping identity gives excess $\le0$ off the crossing and $\le-1$ on it. The translated letter intervals have length one and upper endpoints at most $n(1+1/y)$. Each nonnegative slab factor has volume at most $[n(1+1/y)]^{k-1}/(k-1)!$ by integrating simplex slices. Since $\binom{n+k-1}{k-1}\ge n^{k-1}/(k-1)!$ and $[G:\mathcal P]F_r F_{k-r}=F_k$ by refining the partial flag, we obtain
$$
 [G:\mathcal P]\dim U_y\le M\exp(R(k-1)/y)\le(1+\kappa)M .
$$


## 5. Integral transpose and invariant averages

Use $f_0=oR$, so $q=p^{f_0}$. For a multi-index $\alpha$ in $h$ variables with $|\alpha|=d<q$ define
$$
 b_h(\alpha)=\frac{p^{h f_0}}{\binom d\alpha}.
$$
This belongs to $O$. In the factorial valuation formula the contribution at each of the $f_0$ possible powers of $p$ is the floor of a sum minus the sum of the floors, hence less than $h$. If $C(A)_{\alpha\beta}$ is the coefficient of $X^\alpha$ in the column substitution by $A$ applied to $X^\beta$, then
$$
 b_h(\alpha)C(A)_{\alpha\beta}
   =b_h(\beta)C(A^T)_{\beta\alpha}.
$$
Indeed expand by arrays of multiplicities with row sums $\alpha$ and column sums $\beta$. In both expressions the coefficient of the same product of entries is $p^{hf_0}\prod\alpha_j!\prod\beta_j!/(d!\prod m_{ij}!)$. These computations can be made in the fraction field, with both sides integral. Tensoring with $h=k$ gives the diagonals
$$
 D_b(\alpha)=\prod_s b_k(\alpha_s),\qquad
 D'(\alpha)=\prod_s\binom n{\alpha_s},\qquad
 D_bD'=p^{k f_0R}I,\qquad
 D_b\rho(g^T)=\rho(g)^TD_b .
$$
This uses $(g^T)^{-T}=g^{-1}$ on odd letters. In particular there is no assumption that $D_b$ is a unit.

**Mean lemma.** Fix one embedding $\iota$ and work on the polynomial ring in the entries of a matrix $X$. Write $a$ for the image of any $L$ element under $\iota$, and $C_a$ for $F(X)\mapsto F(aXa^{-1})$. For index weights $x_b$ let the row and column weights of $X^\alpha$ be $r_\alpha=\sum_{bc}x_b\alpha_{bc}$ and $s_\alpha=\sum_{bc}x_c\alpha_{bc}$. Given any set of weights $B$ and degree cutoff $D$ with $D+k<q$, there is an $O$-linear form $\mu_B$ with the following properties.

* It is invariant under every $C_a$ and is zero above degree $D$.
* It annihilates monomials with $r_\alpha\ne s_\alpha$.
* For $d=|\alpha|\le D$ and $r_\alpha\in B$, its value is $p^{k^2f_0}(X^\alpha)(I)$.
* It is a finite $O$-linear combination of $\lambda\circ C_a$ with $\lambda$ annihilating monomials of row weight outside $B$.

Here is a construction avoiding division by any group order. Fix $0\le d\le D$. In $V=(O^k)^{\otimes d}$ write $e_t$ for the tensor basis and $x(t)=\sum_j x_{t_j}$. Let $Y$ be $X^T$ with off-block entries set to zero. Put
$$
 T_\alpha=[X^\alpha]\,Y^{\otimes d},\qquad
 S(X^\alpha)=b_{k^2}(\alpha)\,T_\alpha,
$$
extending $S$ linearly in degree $d$. Every $T_\alpha$ belongs to the $O$-span of the $a^{\otimes d}$. To see this, restrict to block variables. The evaluation vectors of all degree $d$ monomials at the transposed block group span over $K$ after reduction. Otherwise a nonzero homogeneous polynomial over $K$ vanishes on the invertible block matrices over the embedded $\mathbb F_q$. Multiplication by the block determinant would give a nonzero polynomial of total degree $d+k<q$ vanishing on the whole grid, impossible by univariate interpolation in each variable. All invertible residue blocks lift. A square minor which is nonzero after reduction is a unit, yielding the integral span and thus the asserted coefficient extraction.

The transpose identity in $k^2$ variables applied to the entry transformation $X\mapsto aXa^{-1}$ gives
$$
 S(C_a F)=(a^{-1})^{\otimes d} S(F)a^{\otimes d}.
$$
Indeed the adjoint entry transformation for the coordinate dot product is $X\mapsto a^T X a^{-T}$, which takes $Y$ to $a^{-1}Ya$ as $a$ preserves the blocks. Let $U\subset V$ be spanned by $a^{\otimes d}e_t$ for $x(t)\in B$. By the integral span just proved it is also spanned by the finitely many $T_\alpha e_t$ for these $t$. It is free by finite matrix elimination over a valuation ring, and is stable under every $S(F)$. Take $\mu_B(F)=\operatorname{tr}_U S(F)$ in this degree and sum the degree forms through $D$.

Conjugation invariance follows at once. The matrix $T_\alpha$ uses only columns with weight $r_\alpha$ and rows with weight $s_\alpha$, since $Y$ is transposed. Thus unequal weights give square zero and trace zero. For $r_\alpha\in B$ the whole image lies in $U$, so its trace on $U$ is its full trace, as is seen after extension to the fraction field. The latter is the coefficient of $X^\alpha$ in $(\operatorname{tr}X)^d$, scaled by $b_{k^2}(\alpha)$, giving the prescribed value. Finally expand each basis vector of $U$ as a finite combination of $a^{\otimes d}e_t$ with $x(t)\in B$. The coordinate forms in the trace then evaluate
$$
 S(F)a^{\otimes d}e_t=a^{\otimes d}S(C_aF)e_t .
$$
The functional of $C_aF$ on the right kills all monomials with row weight outside $B$. Each vector lies in $U$ so these coordinates are integral, with no extension of a basis of $U$ to one of $V$ required. This proves all four properties.

## 6. The Frobenius coefficient estimate

Assume
$$
 Rnk(\ell+2)+n+k<P^\ell .
$$
Take one generic $k$ by $k$ matrix $X_j$ per letter, and let $[m]$ as a superscript mean entrywise powering by $m$. Put
$$
 \psi_{s,d}=X_{s-d}^{[P^d]},\qquad
 M_{s,m}=\psi_{s,m-1}\cdots\psi_{s,0}.
$$
Form a matrix for letter $s$ by selecting row $b$ of $M_{s,m}$ for even $s$ and row $b$ of $\operatorname{adj}(M_{s,m})^T$ for odd $s$, in each case with $m=\ell+\mathbf1_{\rm deep}(b,s)$. Take the tensor of their degree $n$ symmetric powers as above, denoted $Q(X)$. Then $Q(I)=I$, and a bound on the degree in any $X_j$ is
$$
 D=Rnk(\ell+2)P^\ell,\qquad D+k<q.
$$
This follows by counting factors in each product, cofactor and symmetric power, and by $q=P^{2\ell}$. On an odd letter one takes the cofactor of the full product at the indicated length **before** selecting the row.

For $h\in L$ put $h_s=\iota_s(h)$, and let $Q_h$ use instead
$$
 \psi^h_{s,d}=h_s\big(h_{s-d}^{-1}X_{s-d}h_{s-d}\big)^{[P^d]}h_s^{-1}.
$$
The following identities have different precisions,
$$
 Q_h(X)=\rho(h)\,Q((h_j^{-1}X_jh_j)_j)\,\rho(h^{-1}),
 \qquad \psi^h_{s,d}\equiv\psi_{s,d}\pmod{pO[X]} .
$$
The first is exact since conjugations telescope, the adjugate transpose conjugates by $h_s^{-T}$ and row selection commutes with the block action. The second follows from the embedding congruence and the Frobenius endomorphism modulo $p$.

Set $x_b=(\mathbf1_{b=r}-\mathbf1_{b=r-1})/P^\ell$. For a monomial $X^\nu$ use row and column weights $r_{\nu_j},s_{\nu_j}$ at each letter as in §5. For output row $\beta$, if $r_{\nu_j}=s_{\nu_j}$ for $j\ne i$, then
$$
 |E_{i+\ell}(\beta)-r_{\nu_i}|>2c+1
 \quad\Longrightarrow\quad
 [X^\nu](Q_h)_{\beta\gamma}\in w^c O
 \quad\text{for all }\gamma . \tag{L}
$$

To prove this choose either sign $\epsilon=\pm1$ and define
$$
 u=1/(2P^\ell),\quad A_m(b)=\epsilon x_bP^m/(2q),\quad
 B_{s,d}(b)=A_{d+[s-d-i]_R}(b).
$$
Use order $\lfloor 2v\rfloor$ plus monomial weight, multiplying by adding lower bounds and summing by taking their minimum. Give entry $(b,t)$ of $X_j$ weight
$$
 \omega_{jbt}=
 \begin{cases}
 A_R(b),&j=i,\\
 A_{[j-i]_R}(b)-A_{[j-i]_R}(t),&j\ne i.
 \end{cases}
$$
Every entry $(b,t)$ of $\psi^h_{s,d}$, $0\le d\le\ell$, has weight at least
$$
 B_{s,d+1}(b)-B_{s,d}(t)-u .
$$
In fact the pure power has weight $P^d\omega_{s-d,b,t}$, equal to the difference before the loss $u$ unless $s-d=i$, in which case the discrepancy is $A_d(t)$ of magnitude $\le u$. Every error term is divisible by $p$ and homogeneous of degree $P^d$. Its weight is at least $2-P^d/P^\ell\ge1$, sufficient since $|A_m|\le1/2$ for $m\le R+\ell$.

Along a product the $B$ terms telescope. As $|B_{s,0}|\le u$, row $b$ of length $m$ has weight at least $B_{s,m}(b)-(m+1)u$. A cofactor in the same row uses all other rows, giving at least $-B_{s,m}(b)-(k-1)(m+1)u$ since $\sum_b B_{s,m}(b)=0$. With the chosen $m$ the signed endpoint $(-1)^s B_{s,m}(b)$ equals $\epsilon/2$ times the individual excess weight for $E_{i+\ell}$. Indeed the shallow root uses $P^{[s-i-\ell]_R}$ and the deep root uses $P^{1+[s-i-\ell-1]_R}$, which equals $q$ at $s=i+\ell$. All other variables have weight zero. Multiplying $n$ entries per letter gives the lower bound
$$
 \epsilon E_{i+\ell}(\beta)/2-Rnk(\ell+2)u
 \ \ge\ \epsilon E_{i+\ell}(\beta)/2-1/2 .
$$
For the specified $\nu$ its monomial weight is just $\epsilon r_{\nu_i}/2$. Taking the sign of the difference proves (L).


## 7. Assembling the projector

For any real $\theta$ put $B=(\theta-(2c+1),\infty)$. In each letter use $\mu_j=\mu_{\mathbb R}$ and $\xi_j=\mu_B$ of §5, using its own embedding and the same cutoff $D$. Let $\Lambda=\bigotimes_j(\mu_j-\xi_j)$ denote entrywise application on the independent variable groups. Define
$$
 Z=\Lambda(Q)\,D',\qquad e=(k^2+k)f_0R.
$$
This integral matrix has the two required properties.

1. For every $F$, $ZF$ satisfies the excess tests at $\theta$ modulo $w^c$. In fact invariance gives $\rho(h)\Lambda(Q)=\Lambda(Q_h)\rho(h)$ for every $h\in L$. Each surviving monomial of $\Lambda$ has equal row and column weights at every letter and row weights $\le\theta-(2c+1)$. For any output row with $E_{i+\ell}>\theta$, (L) kills its coefficient modulo $w^c$.

2. Whenever $z$ satisfies the tests at $\theta-(4c+2)$ modulo $w^c$, one has
$$
 z^T D_b Z F\equiv p^e z^T F\pmod{w^cO}\qquad(F\text{ integral}).
$$
Indeed expand $\Lambda$. The term containing only $\mu_j$ evaluates $Q$ at $I$ times $p^{k^2 f_0R}$, and $D_bD'$ supplies $p^{kf_0R}$. In any other term choose just one selected $\xi_i$. Write it as a sum of $\lambda\circ C_{h_i^{-1}}$ as in §5, where $h\in L$ and $\lambda$ kills row weights outside $B$. Each other factor is invariant so the conjugation can be made simultaneously at all letters. This replaces $Q$ by $\rho(h^{-1})Q_h\rho(h)$. Move the left matrix past $D_b$ using the transpose identity to obtain $(\rho(h^{-T})z)^TD_b$. Its forbidden rows vanish modulo $w^c$ because $h^{-T}\in L$. On every remaining row $E_{i+\ell}\le\theta-4c-2$, whereas $r_{\nu_i}>\theta-2c-1$ and the other letters are balanced. Apply (L) again. The selected functional need not be invariant or balanced, which explains the one free letter in that estimate.

For the M48 parameters take $\theta=y$, $c=2e+2$ and $y\ge6c+2$. Then $\theta-4c-2\ge2c$ and $w^cO=p^{e+1}O\subset p^e\mathfrak m$. In particular the strict precision in its middle Smith argument is satisfied. Further $P^\ell>n$ and $n>P^{3r}$ by the size conditions, so $R>2r$ as used in §3.

## 8. Interface with the marked correspondence

With source stack $J_1=\Delta_w\rho(g^T)$ and target stack $J_2=\Delta_w\rho(b^{-1})$ on one edge, the pairing simplifies to
$$
 J_2^TD_bJ_1=\big(\rho(g)\Delta_p\rho(b^{-1})\big)^TD_b .
$$
Tensoring the pairing with its integral invertible spectator $u$ and the approximate inverse with $u^{-1}$ cancels the spectator in property 2. Thus the mean operates on the same polynomial lattice as the two frame counts. Applying §§2–7 to the two stacks uses the full set of parahoric frames at each class.

Here is the arithmetic verification for the actual served places. The underlying definitions are in Data/Different, Data/AdmissibleData, Curve/LiveSum and Exchange/CrudeModularData. Write $K_0=\mathbb Q(\sqrt{-d})$ and $E=K_0(\zeta_{N_1})$, where $d$ is the fixed prime, $18480\mid N_0$, $N_0\mid2(d+1)$, $m=2^{a_0}$, $s=22a_0$ and $N_1=N_0\,3^{\lfloor\log_3 s\rfloor+5}2^s$. In this paragraph $a_0$ is unrelated to the one-row degree. For a served prime $p<x_1$ one has inertness in $K_0$, $p\not\equiv\pm1\bmod m$, and $o=\operatorname{ord}_{N_0}(-p)$ odd with $o\le r$.

First $d\equiv7\bmod8$. Each odd prime dividing $N_1$ divides $d+1$ and splits in $K_0$ since $-d\equiv1$ there. The prime 2 splits as well, by the polynomial of $(1+\sqrt{-d})/2$ modulo 2. Thus $p\ge13$ and $p\nmid N_1d$. The quadratic and cyclotomic fields are disjoint because $d$ ramifies in the quadratic field while it does not divide $N_1$. Explicitly the power basis discriminant for $\zeta_{N_1}$ is prime to every prime outside $N_1$ by separability of $X^{N_1}-1$ there, so also the field discriminant is prime to $d$. Consequently the product basis in $(1+\sqrt{-d})/2$ and $\zeta_{N_1}$ has discriminant a unit at $p$ by the tensor trace matrix. Its order therefore agrees with the full integers after localization at $p$, by the index squared formula. Its reduction modulo $p$ is a product of finite fields by separability in both factors. In particular at the localization $W$ at any prime $\lambda$ over $p$, the maximal ideal is $pW$.

Let $v_0$ fix $K_0$ and raise $\zeta_{N_1}$ to $-p$, write $*$ for complex conjugation and set $\varphi=*v_0$. On both generators $\varphi$ acts modulo $p$ by the $p$-power, since the nontrivial quadratic automorphism is Frobenius at an inert prime. Consequently it fixes every prime over $p$ and gives that congruence on the whole localization, including denominators. An automorphism fixing $\lambda$ acts faithfully on its residue field, since the two quadratic roots and all $N_1$-st roots remain distinct there. As automorphisms of a finite field are generated by Frobenius, the stabilizer is $\langle\varphi\rangle$. Its order is the residue degree $\operatorname{lcm}(2,\operatorname{ord}(v_0))$ by the product decomposition of the Galois group.

In fact the order of $v_0$ is divisible by $m$. Modulo 16 the class of $-p$ has odd order and hence equals one. Put $b_0=v_2(p+1)$, so $4\le b_0<a_0$. Whenever $u\equiv1\bmod4$, squaring increases $v_2(u-1)$ by one and taking an odd power preserves it. Therefore $-p$ has order $2^{s-b_0}$ modulo $2^s$. This is a multiple of $m$ and divides $\operatorname{ord}(v_0)$.

The induced pair of a top $\tau$ is fixed precisely by the subgroup $\langle v_0\rangle$ of $\operatorname{Gal}(E/K_0)$. Indeed one must be in $\langle\varphi\rangle$ or $*\langle\varphi\rangle$, and restriction to $K_0$ selects the powers $v_0^j$, with even $j$ fixing the place and odd $j$ exchanging the pair. The two places are distinct since $\operatorname{ord}(v_0)$ is even. The tops are the kernel of reduction modulo $N_0$ in the cyclotomic factor, so the tops in this pair are exactly $\tau v_0^{oj}$ with period $R=\operatorname{ord}(v_0)/o$. Thus $m\mid R$ since $o$ is odd, the residue cardinality is $p^{oR}$, and every pair has both members induced by tops. Choosing one member of each such pair gives the full mark, with $R/2$ tops inducing each member. For $\tau$ inducing the chosen $\lambda$, the corrected embeddings on $W$ are
$$
 \iota_j=\Phi(\tau v_0^{oj})\circ *^j
        =\Phi(\tau)\circ\varphi^{oj}.
$$
Each lands in $O$ because it induces $\lambda$ in the chosen valuation. The localization congruence proves the cyclic $P$-power congruence modulo $pO$, including the wraparound. It is stronger than just a residue-field identity. A thick place has class $-1\bmod N_0$ and therefore cannot be in one of these pairs, since the subgroup generated by $-p\bmod N_0$ has odd order.

Finally $pW=\mathfrak m_W$ identifies $\mathcal P$ with the group for which $\operatorname{diag}(pI_r,I)^{-1}h\operatorname{diag}(pI_r,I)$ is integral invertible. On even letters the shallow output from a deep input is then divisible by $p$ and the same holds on odd letters by inverse transpose. Thus $\Delta_w\rho(h)\Delta_w^{-1}$ and its inverse are integral for $h\in\mathcal P$, which is exactly the frame extension used in §2.

## 9. Geometric realization at rank $k$

We finish the specialization using the definitions in New/Columns/ColumnDefs, New/Data/ChosenPlaceLevels, New/Curve/LiveSum and Lib/GLn/SchurModule/WeightRepBasic. Use the standard positive definite hermitian space $E^k$. Let $\Gamma$ be its rational unitary group, $\mathcal G$ its finite adelic unitary group, $K_f$ the stabilizer of the standard integral lattice and $U$ the stage-zero column level. This level is the subgroup of $K_f$ trivial on reduction at the chosen places over $g_0,g_1$, with the additional last-row congruence at the places dividing $\pi$ over the level prime $N$. The element $\pi$ here belongs to the project’s level data, distinct from the maps used in §2. Use the scale inequalities $p<x_1\le\min(N,g_0,g_1)$ from M48. In particular $U$ contains the entire compact factor supported at the marked pair.

**Finiteness and freeness.** For $a\in\mathcal G$ the lattice
$$
 L(a)=E^k\cap a\widehat{\mathcal O}_E^{\,k}
$$
has the indicated completions. Indeed choose a rational integer $M_0$ trapping the local lattices between $M_0$ and $M_0^{-1}$ times the standard one. The quotient of the two bounds is finite and decomposes by the Chinese remainder theorem, so one can prescribe all the local submodules independently. Each $L(a)$ has an integral positive definite trace pairing $B(v,w)=\operatorname{Tr}_{E/\mathbb Q}\langle v,w\rangle$ with the same determinant, by local isometry at every prime.

Here are details of the finiteness argument. In a fixed dimension and with fixed determinant, integral positive definite lattices admit bases of bounded lengths. The shortest vector has length at least one, and is bounded above since a cube with volume greater than the covolume contains two points equal modulo the lattice, by integrating its translates over a fundamental region. Project orthogonally to the complement of a shortest vector $v$. It is primitive, so the image is a lattice of covolume divided by $\|v\|$. Its minimum is at least $\sqrt{3}\|v\|/2$, by adjusting the component of a lift along $v$ to have length at most $\|v\|/2$. Induct with the new upper covolume and lower minimum bounds and lift the resulting basis with the same adjustment. Thus only finitely many integer Gram matrices occur. The integral matrices for multiplication by $\zeta_{N_1}$ and $(1+\sqrt{-d})/2$ in these bases also have bounded entries, since the operators have fixed norms in the ambient trace space and the basis Gram matrices range over a finite set. Agreement of all three matrices gives an $E$-linear isometry of trace spaces, hence a hermitian isometry by testing against all $E$-multiples and using nondegeneracy of the field trace. Therefore $\Gamma\backslash\mathcal G/K_f$ is finite, and so is $X=\Gamma\backslash\mathcal G/U$ since the congruence conditions have finite index.

A rational stabilizer of $aU$ preserves $L(a)$ and hence belongs to a finite group, since each basis vector has finitely many images of the same length. At a chosen place over $g_0$, the conjugated element is in $1+g_0\operatorname{Mat}_k(\mathcal O_v)$. Such a place exists because the defining element and its conjugate multiply to $g_0g_1$, and $g_0\equiv1\bmod N_1d$ gives unramified split primes there. This congruence group has no nontrivial torsion. For a nonzero matrix increment with minimum entry valuation $a\ge1$, taking a power prime to $g_0$ preserves that valuation and raising to $g_0$ increases it exactly by one by the binomial theorem, as $g_0$ is odd and unramified. Thus the rational stabilizer is trivial.

**Representatives and lattice.** Choose representatives $a_x$ integral invertible above $p$. To see that one can do so, every place pair over $p$ consists of distinct conjugates by §8, so the group over $\mathbb Q_p$ is a product of general linear groups, using one factor per pair. Its locus $\det(1+g)\ne0$ is dense, by polynomial nonvanishing on open sets. On this locus the Cayley transform $(1-g)(1+g)^{-1}$ identifies it with an open subset of the space of skew-hermitian matrices, with the same inverse formula. The latter is a rational vector space after restriction of scalars. Approximating in a rational basis shows that $\Gamma$ is dense in the local group. Left multiplication by a rational element close to the local inverse achieves the desired integrality.

A level form has rule $F(\gamma a_x u)=\rho_\infty(\gamma)F(a_x)$, $u\in U$, where $\rho_\infty$ is the weight action at the conjugate embeddings. Freeness makes arbitrary values on representatives possible. In stage zero the last determinant exponent vanishes, and among heights strictly below $k$ only height one contributes, with $n$ boxes at tops and zero elsewhere. For one embedding with matrix $z$, the one-row basis is the products of the entries of the first column with multiplicities $\alpha$. Indeed a weakly increasing row is uniquely determined by these multiplicities, and its minors have size one. Expanding that product after left multiplication by $z$ gives row $\alpha$, column $\beta$ equal to $[X^\beta]\prod_i(\sum_j z_{ij}X_j)^{\alpha_i}$. Thus its matrix is $C(z^T)^T$, precisely the transpose convention of §5, with integral inverse for integral invertible $z$. The tensor product over places has the same integrality property.

The gauge at $g$ tests the maximum coordinate norm after action by $g^{-1}$ at the places of the conjugate embeddings. At $a_x$ this tests exactly integral coordinates by the preceding invertibility. At $\gamma a_xu$ the weight of $\gamma$ cancels and the integral invertible $u^{-1}$ preserves the test. This proves that the integral column lattice in this chart is all of $O^{|X|M|H_0|}$, where $H_0$ indexes the remaining factors.

**Both frame labels.** Write $d_p=\operatorname{diag}(pI_r,I_{k-r})$. At the split pair replace the local component of $a_x$ by $bd_p$ at $\lambda$ and impose its unitary partner at $\bar\lambda$, keeping the other components. Equivalently multiply on the right by the element supported on the pair with $\lambda$ component $a_{x,\lambda}^{-1}bd_p$. These are exactly the summands in the unnormalized basic double coset, once per $b\mathcal P$. Indeed the local stabilizer of $d_p$ modulo the right compact is the completed parahoric, with the same quotient as $G/\mathcal P$ by reduction and lifting. The factor $a_{x,\lambda}^{-1}$ permutes that compact quotient. Decompose the resulting adele as $\gamma a_y u$ with $\gamma\in\Gamma$, $u\in U$. Then
$$
 \gamma=bd_p g^{-1},\qquad g\in G,
$$
since $g=\gamma^{-1}bd_p$ has rational entries and is integral invertible at $\lambda$ by the local equation.

Suppose two outputs have the same $(y,g^{-T}\mathcal P)$. Then $(g^{-1}g')^T\in\mathcal P$, so $d_p g^{-1}g'd_p^{-1}$ is integral invertible at $\lambda$. Thus $\gamma(\gamma')^{-1}$ is integral on the pair by unitarity. Away from the pair its value is $a_xu^{-1}u'a_{x'}^{-1}$. Consequently $a_x^{-1}\gamma(\gamma')^{-1}a_{x'}$ lies in $U$, since both representatives are integral above $p$ and the whole supported compact is available. Hence $x=x'$, freeness gives $\gamma=\gamma'$, and then $b\mathcal P=b'\mathcal P$. Finiteness above proves bijectivity. Taking inverses yields all left-multiplication frames needed in §§2 and 8.

**Edge operator.** For spectators at other tops the rational $\gamma$ is integral invertible at the relevant places by the off-pair equation and the choice of representatives, so their tensor $u_e$ is integral invertible. With $z=\Phi(\tau_j)(\bar\gamma)$ at a marked top, the underlying $z^T$ of the symmetric power is $\iota_j(\gamma^{-1})$ on even letters and $\iota_j(\gamma^T)$ on odd letters by unitarity. The normalization $p^{nR/2}$ contributes a scalar $p$ to the even matrices before taking degree $n$. Therefore these matrices become, with entry embeddings understood,
$$
 g\operatorname{diag}(I_r,pI)b^{-1},\qquad g^{-T}d_p b^T
$$
respectively. This recovers exactly $u_e\otimes(\rho(g)\Delta_p\rho(b^{-1}))^T$ and finishes the required geometric identification.

The resulting local proof uses the project’s definitions of the weight, level, gauge and Hecke normalization, the served-prime and parameter hypotheses, and the indicated numerical scale inequalities. Constructing admissible global data, proving those scale inequalities, and the remaining global estimates of Join are separate tasks. No Lean compilation or kernel check is asserted.

The companion Local_checks.py checks small exact instances of the flag constant, cyclic weight identities, transpose and restricted mean. These are arithmetic regression tests and play no role in the general proof.


**Budget corollary.** In M48 §2 take $z=Ra\big((k-2r)/(2kP^{2r})+r/(kP)\big)$ by §3 above. Since $r\le r^2$ the estimates in M48 §4 still cover all terms except the first, which is now bounded by $mp/(2P^{2r})$ instead of $mp/P^{2r}$ in its normalized formula (5). The same dyadic summation in M48 §6 therefore yields, with its notation,
$$
 \sum_p\rho_p^{\rm improved}
 \ \le\ |t|C\mathcal B\left(\frac{480}{L^2}+\frac{1.39H}{fL^3}\right).
$$
Here only the first term of each nonlevel exceptional price is halved. The level term and the allowance $3/m^3$ remain unchanged. Explicitly, the nonlevel coefficient is bounded by $2\log 2+4/\sqrt m+L/m^3<1.39$ since $m\ge L^{50}$ and $L\ge64$.
