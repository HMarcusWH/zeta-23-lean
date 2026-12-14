# Counting off-line quartets by the two strict negative indices

## The assertion

Let $r$ be the number of **distinct quartets** of nontrivial zeta zeros off the critical line, allowing $r=\infty$. A quartet consists of $\rho,\bar\rho,1-\rho,1-\bar\rho$. Neither multiplicity nor the two conjugate right zeros double the count. Write $i_p(L)$ for the number of strictly negative eigenvalues on the Journal's strict physical slice $U_p$ of parity $p=\pm1$ at $K=\lceil L^4\rceil$. Then
$$
 \lim_{L\to\infty}i_+(L)=\lim_{L\to\infty}i_-(L)=r. \tag{1}
$$
In fact, for every integer $1\le m\le r$ there exist $c_m>0$ and $L_m$ such that at **every** $L\ge L_m$, both slices have at least $m$ eigenvalues below $-c_m$. For finite $r$ neither slice can have more than $r$ negative eigenvalues at any aperture or cutoff.

The result uses the complete zero-side form and no hypothesis on the ordering, gaps or simplicity of zeros. The proof uses a two-variable Laplace transform to detect arbitrarily many independent negative directions. The positive half-line parameters used inside the proof are auxiliary. The finite conclusion is on the original ceiling cutoff with its exact endpoint and pole conditions. Section 5 gives the rate for spectrally separated finite groups of quartets.

This adds a count to the two single-witness statements of Journal 8.2 and 8.5. It does not show that the count is zero.

## 1. Parity and the upper count

Use centered coordinates on $[-L/2,L/2]$. Put $\lambda=\rho-1/2$ and $A_f(w)=\int f(x)e^{wx}\,dx$. The Journal's complete form in these coordinates is
$$
 W(f,g)=\sum_\lambda m_\lambda A_f(\lambda)\overline{A_g(-\bar\lambda)} .
$$
Translation of both functions by the same real number preserves the value. On a parity space $A_f(-w)=p A_f(w)$. In each quartet take the right site $\lambda$ with positive imaginary part. Imposing the one complex equation $A_f(\lambda)=0$ kills all four terms of the quadratic form, including their multiplicities. Each remaining critical-line term is nonnegative. For finite $r$ this exhibits a nonnegative subspace of codimension at most $r$ in either slice. Throughout, counting eigenvalues over the complex numbers gives the same answer for a real symmetric matrix and its complexification.

## 2. A negative-index continuation lemma

For a Hermitian kernel $K(z,w)$ on a domain $D\subset\mathbb C$, say its negative index is at most $h$ if every finite Gram matrix $[K(z_i,z_j)]$ has at most $h$ strictly negative eigenvalues. Assume $K$ is jointly holomorphic in $z,\bar w$ on $D\times\bar D$ and $D$ is connected. A bound on the index on a nonempty open subset holds throughout $D$.

To prove this, suppose the bound holds on an open set $V$ and choose $z_0\in V$. Adjoin any open disk centered at $z_0$ with closure in $D$. For any finite list of points in the union, retain the evaluations already in $V$. At new points replace evaluations by partial Taylor sums of evaluations at $z_0$, keeping the conjugate sums in the other variable. The resulting matrices converge entrywise to the desired matrix by the power series on the bidisk, or the one-variable series when an old point is retained. For a fixed truncation each such matrix is a limit of rectangular congruences of Gram matrices in $V$. Indeed the derivatives at $z_0$ are limits of finite differences with sufficiently small real steps, taken in the first variable and conjugately in the second. Congruence cannot increase negative index, and a limit of matrices of index at most $h$ still has index at most $h$ by continuity of eigenvalues. This proves the extension to the union, including all mixed entries. A compact path in $D$ is covered by finitely many such steps of radius smaller than its distance from the complement. This proves the claim for every finite list.

## 3. Right poles give independent negative directions

Take the real even probability density $q$ of Journal p. 52. This is the infinite convolution of uniform probabilities with half-widths $s_0/(j(j+1))$, $j\ge1$, $s_0=1/4096$. Let $P=\partial^2-1/4$ and $k=Pq$. The entire transform
$$
 A_k(w)=(w^2-1/4)\prod_{j\ge1}
 \frac{\sinh(s_0w/(j(j+1)))}{s_0w/(j(j+1))}
$$
is nonzero at every right zero site. The deviations of the product factors from 1 are summable on compact sets, and a factor can vanish only on the imaginary axis. The endpoints $w=\pm1/2$ do not occur. On $|\Re w|\le1/2$ this product decays as $O(\exp(-c\sqrt{|\Im w|}))$ for some $c>0$: use the integral bound on each box and the extra inverse-frequency bound on the first $c'\sqrt{|\Im w|}$ factors. This proves smoothness by Fourier inversion. It gives $\|q^{(j)}\|_\infty\le C H_0^j(j!)^2$ by integrating $t^j e^{-c\sqrt t}$, with fixed constants. The classical $O(T\log(2+T))$ zero count gives absolute summability of $c_\lambda=m_\lambda A_k(\lambda)^2$.

Write $T_s k(x)=k(x-s)$ and $C(s)=W(T_s k,k)$. Since $k$ is real and even,
$$
 C(s)=\sum_\lambda c_\lambda e^{\lambda s}
$$
is real and even, with $|C(s)|\le C_0e^{|s|/2}$. Its one-sided Laplace transform is
$$
 F(z)=\int_0^\infty e^{-zs}C(s)\,ds
     =\sum_\lambda\frac{c_\lambda}{z-\lambda}
     \qquad(\Re z>1/2).
$$
The series continues meromorphically to $\Re z>0$, locally normally off its poles. Every right site is a simple pole of residue $c_\lambda\ne0$, even for multiple zeta zeros.

For $s\ge0$ use the parity trials $v_s=(T_s k+pT_{-s}k)/\sqrt2$. Their Gram kernel is
$$
 W(v_s,v_t)=C(s-t)+p C(s+t).
$$
Take its double Laplace transform with weights $e^{-zs-\bar w t}$. Splitting into $s\ge t$ and $t\ge s$ for the first term, and integrating at constant $s+t$ for the second, gives
$$
 K_p(z,w)=\frac{F(z)+\overline{F(w)}}{z+\bar w}
    +p\frac{\overline{F(w)}-F(z)}{z-\bar w}. \tag{2}
$$
Initially $\Re z,\Re w>1/2$, and the absolute exponential growth bound justifies the integrations. If all finite families of the $v_s$ had negative index at most $m-1$, the same would hold for this kernel there. Truncate the integrals to squares and approximate by Riemann sums to see this as a limit of congruences. Because $F(\bar w)=\overline{F(w)}$, the second term is a divided difference with removable diagonal at every regular point. Thus (2) satisfies Section 2 on the right half-plane punctured at the discrete right poles, a connected domain.

Select $m$ distinct quartets, and list the two right poles of each as $\alpha_1,\ldots,\alpha_{2m}$. Evaluate (2) at $z_i=\alpha_i+\epsilon$ with a common small positive real $\epsilon$. Multiply the matrix by $\epsilon^2$. The first term tends to zero because $\Re(\alpha_i+\bar\alpha_j)>0$. For the second term, the limit is zero unless $\alpha_i=\bar\alpha_j$. In that case the quotient is $-F'(\alpha_i+\epsilon)$, so after scaling its limit is $c_{\alpha_i}$. Grouping conjugate pairs, the limiting matrix is block diagonal with blocks
$$
 \begin{pmatrix}0 & p c_\alpha\\ p\overline{c_\alpha} & 0\end{pmatrix}.
$$
Each block has one strictly negative eigenvalue. No real right site occurs since zeta has no real zero in the open critical strip, as follows from the alternating eta series. The Gram index is therefore at least $m$ for small $\epsilon$, contradicting the continued bound. Consequently finitely many original $v_s$ already span a subspace of negative index at least $m$ in the requested parity. This reasoning never equates the analytic continuation outside its half-plane of convergence with actual improper integrals there.

## 4. Transfer of a whole negative subspace to the original finite slices

In each parity select an $m$-dimensional negative definite subspace given by Section 3 and a fixed basis $g_i=Pq_i$, where each $q_i$ is a finite linear combination of translates and reflections of $q$. The $q_i$ have the requested parity, common compact support independent of $L$, and the derivative bound of Section 3 with adjusted constants.

Here are the approximation details. On the centered interval divide $q_i$ by $w_L(x)=\cos^8(\pi x/L)$ on its support, extending by zero elsewhere. For large $L$ the reciprocal and its derivatives on this fixed support are bounded by $C A^j j!$ uniformly, by holomorphy in a fixed complex neighborhood. The quotients thus have uniform derivative bounds $C B^j(j!)^2$. Truncate their periodic Fourier series at $K-4$, multiply back by $w_L$, then apply $P$ and extend by zero. The result $g_{i,L}$ has degree at most $K$ on the interval and the correct parity. The window vanishes to order eight at both ends, so the resulting function has zero boundary jets through order five. Its two pole integrals vanish by integration by parts before the hard extension. Translating back to $[0,L]$ therefore gives exactly the strict coefficient slice, including the prescribed pole functional.

For a quotient Fourier coefficient of index $l\ne0$, integration by parts gives a bound $C(BL/(2\pi|l|))^j(j!)^2$. Choosing $j$ a sufficiently small fixed multiple of $\sqrt{|l|/L}$ rounded down gives $C'e^{-c\sqrt{|l|/L}}$. The sum past $K-4$ of these bounds times any fixed power of $1+|l|/L$ is $O(e^{-c' L^{3/2}})$ after reducing $c'$. This follows by an integral comparison with the substitution $u=\sqrt{t/L}$. In particular the physical norm errors and the errors of orders zero and two in $L^1$ after applying $P$ have that bound. The complete pairing on functions supported on the centered interval satisfies
$$
 |W(f,h)|\le C e^{L/2}(\|f\|_1+\|f''\|_1)\|h\|_1
$$
by two integrations by parts in the first transform and the inverse-square zero mass. The finite matrices of both $W$ and the physical inner product therefore converge entrywise to their smooth counterparts. Negative definiteness and physical linear independence persist with a fixed strictly negative Rayleigh margin for all sufficiently large $L$. Taking the larger threshold and smaller margin for the two parities proves (1).

## 5. Exponents of a separated finite group

Suppose for some $b\ge0$ that there are precisely $s<\infty$ distinct quartets with displacement strictly greater than $b$. Order these displacements $a_1\ge\cdots\ge a_s>b$. Let $\mu_{p,j}(L)$ denote the $j$-th smallest eigenvalue of the physical compression. Then for $1\le j\le s$,
$$
 \lim_{L\to\infty}\frac{\log(-\mu_{p,j}(L))}{L}=a_j
 \qquad (p=\pm1). \tag{3}
$$
The logarithm is defined eventually. For the upper bound on the magnitude, kill the first $j-1$ quartets as in Section 1. On the remainder the integration-by-parts estimate uses $e^{a_jL}$ in place of $e^{L/2}$. For a unit vector the two $L^1$ factors together cost at most $L(1+(2\pi K/L)^2)$ by Parseval. The codimension form of min–max proves the bound.

For the other direction, prescribe transform values of $h$ at all $4s$ sites, by applying a polynomial in $-\partial$ to $k$. Ordinary polynomial interpolation works since every $A_k$ there is nonzero. Allow complex coefficients, and use one fixed interpolation basis. Take $d=L/2-1$ and form
$$
 g(x)=h(x-d)+p h(-x-d).
$$
Write $\alpha_i=a_i+i t_i$ for the positive-ordinate right sites. Given complex parameters $v_1,\ldots,v_j$, prescribe
$$
 A_h(\alpha_i)=v_i e^{-it_i d},\qquad
 A_h(\bar\alpha_i)=-p v_i e^{it_i d}\qquad(i\le j),
$$
and zero at all other sites in the list, including every left site. Then $A_g(w)=e^{wd}A_h(w)+p e^{-wd}A_h(-w)$. The quartet of $\alpha_i$ contributes exactly $-4m_{\alpha_i}e^{2a_i d}|v_i|^2$. Every remaining listed quartet contributes zero. The other sites together cost at most $C e^{2bd}\|v\|^2$, by applying the fixed derivative bounds to $h$ before translation. The physical norm is at most $C\|v\|$. These estimates are uniform since the interpolation matrices are fixed and the moving phases have modulus one.

To transfer this family to the finite slices, express $g$ as $P$ applied to the same combination with $q$ in place of $k$. The supports stay a fixed positive distance from the endpoints. On them and on a fixed smaller complex neighborhood the reciprocal window is now bounded by $O(L^8)$, since $|\cos(\pi z/L)|\ge c/L$ there. Cauchy's estimate adds only this polynomial factor to the derivative bounds in Section 4. The resulting superexponentially small errors are uniform on the parameter unit sphere. Thus for large $L$ the map into the finite slice has trivial kernel by strict negativity for all nonzero parameters. Its image has dimension $j$ and Rayleigh quotient at most $-c e^{a_j L}$. Min–max proves (3). No finite-separation hypothesis was used for the count (1).

## 6. Removing the separation hypothesis by modulated gamma averages

In fact (3) extends to **every** $1\le j\le r$. Define
$$
 a_j^*=\sup_{\text{sets of }j\text{ distinct quartets}}\;
            \min_{\text{quartets in the set}} |\Re\rho-1/2|.
$$
Then in both parities
$$
 \boxed{\displaystyle
 \lim_{L\to\infty}\frac{\log(-\mu_{p,j}(L))}{L}=a_j^*.} \tag{4}
$$
This formulation includes an unattained positive supremum and infinitely many sites at the edge. For each fixed finite $j$ in range, $a_j^*>0$. There are at most $j-1$ quartets of displacement strictly greater than $a_j^*$, by its definition. The upper estimate of Section 5 therefore applies verbatim with $a_j^*$.

Here is a second, constructive proof of the negative directions that gives the matching lower estimate. Fix any set of $j$ quartets with chosen right sites $\alpha_i=a_i+it_i$, $a_i,t_i>0$, and put $a_{\min}=\min_i a_i$. Fix $0<\theta<1$. Choose a constant $R>1$ so large that
$$
 R(1-\theta+\theta\log\theta)>1.
$$
Write $T=L/2-1$ and $N=\lfloor R\theta T\rfloor\ge1$ for large $L$. Use the probability density and its truncated transform
$$
 q_N(s)=\frac{R^N s^{N-1}e^{-Rs}}{(N-1)!}\quad (s\ge0),\qquad
 I_T(w)=\int_0^T q_N(s)e^{ws}ds.
$$
Uniformly on $|\Re w|\le1/2$ one has
$$
 I_T(w)=\left(\frac R{R-w}\right)^N+O(e^{-T/2}). \tag{5}
$$
Indeed, the integral on the entire positive ray has the displayed value by elementary gamma integration. For the omitted tail take $c=R(1-\theta)>1/2$. For $s\ge T$ bound $e^{s/2}$ by $e^{-(c-1/2)T}e^{cs}$. This costs at most
$$
 e^{-(c-1/2)T}\theta^{-N}
 \le \exp\big((1/2-R(1-\theta+\theta\log\theta))T\big).
$$
Thus $I_T(a_i)$ is real positive and at least $\frac12\exp(a_i\theta T-a_i/R)$ eventually, using $-\log(1-a_i/R)\ge a_i/R$. In contrast, if $|\Im w|\ge\sqrt R$, the denominator satisfies $|R-w|^2\ge(R-1/2)^2+R>R^2$, so $|I_T(w)|\le2$. Also $|I_T(w)|\le1$ when $\Re w\le0$ by the integral itself.

Take the fixed finite list of all off-line sites with $|\Im\lambda|\le\max_i t_i+\sqrt R$, including the chosen ones and their reflections. As in Section 5 use polynomials in $-\partial$ applied to $k$ to construct $h_i^+$ and $h_i^-$ whose transforms are Kronecker deltas on that list at $\alpha_i$ and $\bar\alpha_i$, respectively. In particular both vanish at all the listed **left** sites. This finite interpolation is only an existence argument in the proof. Its constants may depend on the sites and on $\theta$, but are fixed before $L$ varies.

For a function $h$ put $V_{p,s}h(x)=h(x-s)+p h(-x-s)$. Define
$$
 g_i(x)=\int_0^T q_N(s)
 \big[e^{-it_i s} V_{p,s} h_i^+(x)
              -p e^{it_i s} V_{p,s} h_i^-(x)\big]ds .
$$
Each trial has parity $p$. Since
$A_{V_{p,s}h}(w)=e^{ws}A_h(w)+p e^{-ws}A_h(-w)$,
we have the exact values
$$
 A_{g_i}(\alpha_i)= I_T(a_i),\qquad
 A_{g_i}(\bar\alpha_i)=-p I_T(a_i).
$$
The values at the other listed right sites are zero. At an unlisted off-line site all four transform arguments $\pm\lambda\pm it_i$ have absolute imaginary part at least $\sqrt R$, so (5) bounds their multipliers by 2. At every critical-line site the multipliers have modulus at most 1. The fixed smooth factors $A_{h_i^\pm}(\pm\lambda)$ are bounded by $C/(1+|\lambda|^2)$ throughout the strip by integration by parts. The complete contribution of all these remaining sites to the form on $g=\sum_i v_i g_i$ is therefore $O(\|v\|^2)$, with no exponential dependence on $L$. The selected quartets contribute exactly
$$
 -4\sum_i m_{\alpha_i} I_T(a_i)^2 |v_i|^2 .
$$
Consequently $W(g,g)\le-c_1 e^{2a_{\min}\theta T}\|v\|^2$ eventually, with $c_1>0$. The ordinary norm is bounded by $C\|v\|$ since all translations are isometries and the integrated absolute weights are bounded.

For clarity, these moving trials obey the same finite approximation as in Section 5. Their supports are contained in $[-T-s_0,T+s_0]$, leaving a collar of width $1-s_0$. Replace $k$ by $q$ in the fixed polynomials defining the $h_i^\pm$ to obtain preimages under $P$ (which commutes with reflection and translation). The integral over $s$ differentiates in $x$ on the smooth translates alone. The absolute weights integrate to at most 2 per trial, so the preimages have uniform derivative bounds $C A^l(l!)^2$ on the parameter unit sphere. Fixed polynomial derivatives of $q$ preserve this bound with increased constants. Dividing by the centered window now costs at most $O(L^8)$ in such bounds as in Section 5. The Fourier coefficient estimate may also pay one factor $L$ from integration on the longer support. These polynomial factors are absorbed by the same $e^{-c' L^{3/2}}$ approximation. The complete-pairing error still tends to zero because its support loss is only $e^{L/2}$.

The finite strict-slice trials have dimension $j$ by negative definiteness and yield $-\mu_{p,j}(L)\ge c_2 e^{2a_{\min}\theta T}$ eventually. First take the lower limit in $L$, then let $\theta$ increase to 1 and take the supremum over fixed sets of $j$ quartets. This proves (4), and independently supplies the lower index assertion of (1). In particular when the rightmost displacement is positive and unattained, every fixed negative eigenvalue index has that same growth exponent in both parities. The argument remains conditional on having the indicated zeros and supplies no assertion that any such zero exists.
