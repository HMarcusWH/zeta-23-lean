# A reciprocal determinant bound for the truncated common polynomial

Keep the notation $F=BH$, $G=1/H$ from [cutoff §1](cutoff.md). In particular $H$ is outer and $G$ is analytic throughout the disk. Neither $G\in H^2$ nor $D=0$ will be assumed. Write $E_m$ for polynomials of degree below $m$ and $\Pi_m$ for projection onto the first $m$ coefficients. Use one polynomial across the $k$ terms of
$$
 J^H_{k,m}=\min_{Q\in E_m}\sum_{j=1}^k\|\Pi_{m+j}(1-HQ)\|_2^2.
$$
For each sufficiently large $k$ and each $k\le N\le k^3$, there is an $N<m\le2N$ with
$$
 \boxed{\displaystyle
 J^H_{k,m}\ll \frac{k^{3/2}\log^2(2N)}{N}.}                  \tag{1}
$$
This is an existence assertion in a prescribed range of degrees. The same polynomial works even if every term is measured at the longest truncation $m+k$.

For $D=0$ one has $H=F$. Consequently the smallest $m$ achieving $J_{k,m}\le 1/2$ for the original common problem satisfies
$$
 k^{3/2}\sqrt{\log k}\ll m\ll k^{3/2}\log^2 k
$$
by [cutoff (17)](cutoff.md) and (1), taking $N=\lceil C k^{3/2}\log^2 k\rceil$ with $C$ sufficiently large. Thus the power $3/2$ is determined for this truncated criterion. This differs from the full-norm size $k^2\log k$ in [Szego §6](Szego.md). If $D>0$, [cutoff (10)](cutoff.md) excludes success for the original function at any degree for all sufficiently large $k$. Equation (1) concerns the outer factor throughout.

## 1. The error is a determinant increment

For a germ $A(z)=\sum a_jz^j$ with $a_0\ne0$, let $b_j$ be the coefficients of its formal reciprocal. Define the $k$-by-$m$ array and determinant
$$
 L_{k,m}(A)_{i,j}=\sum_{l=0}^j a_{i+l+1}b_{j-l},
 \qquad P_{k,m}(A)=\det(I_m+L_{k,m}(A)^*L_{k,m}(A)).
$$
The indices start at zero and $P_{k,0}=1$. Put
$$
 e_{k,m}=\min_{Q\in E_m}\|\Pi_{m+k}(1-HQ)\|_2^2.
$$
Then
$$
 1-e_{k,m}=\frac{P_{k,m-1}(H)}{P_{k,m}(H)},\qquad
 \sum_{m=1}^n e_{k,m}\le\log P_{k,n}(H),\qquad
 J^H_{k,m}\le k e_{k,m}.                                   \tag{2}
$$

Indeed $y=\Pi_m(HQ)$ is a free vector in $E_m$ by triangularity and $Q=\Pi_m(Gy)$. Let $R$ be the map from $y$ to the next $k$ coefficients of $HQ$, and let $U_m$ reverse the $m$ coordinates. Testing on $y=z^{m-1-j}$ gives $R=L_{k,m}(H)U_m$. Minimizing $\|e_0-y\|^2+\|Ry\|^2$ gives $1-e_{k,m}=[(I+R^*R)^{-1}]_{00}$. In the cofactor, deleting column zero of $R$ deletes the **last** column of $L_{k,m}(H)$, leaving $L_{k,m-1}(H)$ up to reversal. This proves the ratio. Sum $e\le-\log(1-e)$ and use the minimizing polynomial for the last truncation in every shorter one to finish (2).

## 2. Interchanging the two sizes

The array without truncations has formal generating function
$$
 \sum_{i,j\ge0} L(A)_{i,j}x^iy^j
 =\frac{A(x)-A(y)}{(x-y)A(y)}.
$$
The divided difference is a power series. Interchanging $x,y$ and taking the reciprocal germ negates the expression. Hence
$$
 L_{k,m}(H)=-L_{m,k}(G)^{\mathsf T}.
$$
Transposition preserves singular values, with the appropriate zero padding. For $m\ge k$, put $r=e^{-1/m}$ and $G_r(z)=G(rz)$. The entries for $G_r$ equal $r^{i+j+1}$ times those for $G$. Undoing the left and right diagonal factors multiplies each singular value by at most $r^{-(m+k-1)}\le e^2$, by the singular value inequality for multiplication by bounded matrices. Since $\log(1+e^4 x)\le e^4\log(1+x)$ for $x\ge0$,
$$
 \begin{aligned}
 \log P_{k,m}(H)&\le e^4\log P_{m,k}(G_r)\\
 &\le e^4\big(\log\Delta_k(|G_r|^2)-2k\log |G(0)|\big).        \tag{3}
 \end{aligned}
$$
Here $\Delta_k$ is the circle Gram determinant of [Szego §1](Szego.md). In the second line extend the $m$ rows to infinity, which only adds a positive semidefinite form to the column Gram matrix. This step is finite in norm because $G_r$ is analytic past the closed disk. As in §1, normalize the columns of multiplication by $G_r$ on $E_k$ by inverting its first $k$ rows. These form a triangular matrix of determinant $G(0)^k$. The remaining rows are precisely $L_{\infty,k}(G_r)$ up to column reversal, proving (3).

## 3. Energy of the regularized reciprocal

Write $\ell=\log(2m)$, $Y=\sqrt{k}$, $a=10$, $z(w)=(w-a)/(w+a)$, and
$$
 v(w)=\log|G(rz(w))|,\qquad \Re w\ge0.
$$
The disk function $\log|G_r|$ is harmonic on a neighborhood of the closed disk. Hence its boundary mean is $\log|G(0)|$. Uniformly on the closed half-plane,
$$
 |v(w)|\ll \ell^2.                                           \tag{4}
$$
For the upper bound apply [cutoff (8)](cutoff.md) at the point
$$
 W(w)=a\frac{1+rz(w)}{1-rz(w)}=\frac{w+ab}{1+bw/a},
 \qquad b=\frac{1-r}{1+r}=\tanh(1/(2m)).
$$
Indeed $\Re W\ge ab\gg1/m$ and $|W|\le a/b\ll m$. For $\Re W\ge3/2$ use $|G|=|B/F|\ll1$ by the Euler product. The lower bound follows from $|H(rz(w))|\le\|H\|_2/\sqrt{1-r^2}\ll\sqrt m$. The same arguments give $|v(w)|\ll \ell$ whenever $\Re W\ge1/3$.

The following area estimate is useful for retaining the reciprocal near the central portion of the boundary:
$$
 \int_{0}^{1}\int_{-2Y}^{2Y}|\nabla v(x+it)|^2\,dt\,dx
       \ll Y\ell^2.                                          \tag{5}
$$
To prove it note that for $0\le x\le1$, $|t|\le2Y$,
$$
 \Re W=\frac{(1+b^2)x+ab+(b/a)|w|^2}{|1+bw/a|^2},
 \qquad \Im W=\frac{(1-b^2)t}{|1+bw/a|^2}.
$$
Since $b\le1/(2m)$ and $k\le m$, this image lies in $c/m\le\Re W\le 3/2$, $|\Im W|\le2Y$ for large $m$ and an absolute $c>0$. Also $\Re W\ge1/3$ there if $x\ge1/2$. Now $v(w)=-u(\Re W,\Im W)$ for the outer logarithm of [Szego §2](Szego.md). Conformal change of variables cancels the squared derivative of $W$ against the area Jacobian. On each dyadic height band $X\le 4Y$, with $L=\log(2+X)$, equation (4) of that note gives
$$
 \begin{aligned}
 \int_{c/m}^{3/2}\int_{\text{band}}|\nabla u(s,t)|^2 dt\,ds
 &\ll X\left(\int_{c/m}^{1/L}\frac{L}{s}\,ds
       +\int_{1/L}^{2}\frac{\log^2(2+sL)}{s^2}\,ds\right)\\
 &\ll X(L\ell+L).
 \end{aligned}
$$
In the second integral put $y=sL$ and extend the upper limit to infinity. The bounded central band uses the same estimate with $X=1$. Summation proves (5). This uses only the local moment estimates in that note, independently of its sharp determinant conclusion.

## 4. A majorant with finite energy

Take a smooth real cutoff $\chi$ between zero and one, equal to one on $[-1,1]$ and zero outside $[-2,2]$. With $C$ sufficiently large in (4), set $A=C\ell^2$ and prescribe the circle function by
$$
 g(z(it))=\chi(t/Y)v(it)+(1-\chi(t/Y))A.
$$
It equals $A$ near $z=1$ and dominates $\log|G_r|$ everywhere. Since normalized circle measure is $dm=a\,dt/(\pi(a^2+t^2))$,
$$
 0\le\int g\,dm-\log|G(0)|\ll\ell^2/Y .                      \tag{6}
$$
For its energy $\mathcal S(g)^2=\sum_{n\ge1} n|\widehat g(n)|^2$ we claim
$$
 \mathcal S(g)^2\ll Y\ell^2+\ell^4 .                          \tag{7}
$$
Here is a direct extension argument. Choose a smooth cutoff $\eta$ on $[0,\infty)$ equal to one up to $1/2$ and zero from 1 onwards. The real function
$$
 A+\chi(t/Y)\eta(x)v(x+it)-A\chi(t/Y)\eta(x/Y)
$$
extends the boundary data on the half-plane $x\ge0$, and is constant outside a compact set. Its Dirichlet energy equals that of the corresponding disk extension by conformal invariance. The harmonic disk extension minimizes this energy and has integral of the squared gradient equal to $4\pi\mathcal S(g)^2$ by Fourier series. For the last term the energy is $O(A^2)$ by two-dimensional scaling. In the middle term the differentiated $v$ contributes $O(Y\ell^2)$ by (5). Differentiating $\chi(t/Y)$ costs $O(\ell^4/Y)$ by (4) and the support area. Differentiating $\eta(x)$ costs $O(Y\ell^2)$ by the better bound $|v|\ll\ell$ on $1/2\le x\le1$, $|t|\le2Y$. This proves (7).

By positive matrix order, the finite strong Szegő upper [Szego (2)](Szego.md), (6) and (7),
$$
 \log\Delta_k(|G_r|^2)-2k\log |G(0)|
 \ll k\ell^2/Y+Y\ell^2+\ell^4
 \ll \sqrt k\,\ell^2+\ell^4.                                \tag{8}
$$

## 5. Choosing a common degree

For $k\le N\le k^3$ apply (3) and (8) at $m=2N$. Averaging the nonnegative errors in (2) over $N<m\le2N$ gives some such $m$ with
$$
 J^H_{k,m}\le k e_{k,m}\ll k^{3/2}\log^2(2N)/N .
$$
The restriction on $N$ here simply absorbs $\log^4(2N)$ into $\sqrt k\log^2(2N)$. Without it, the same argument gives the additional summand $O(k\log^4(2N)/N)$ for every $N\ge k$. No monotonicity of the individual truncated errors in the degree is used.
