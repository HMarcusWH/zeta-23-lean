# Positive theta densities with identical finite tilted coefficients

## 1. What can be preserved

Use centered coordinates $X(w)=\xi(1/2+w)$. The [descent test](Descent.md) uses coefficients of its logarithmic derivative. The question here is whether the positivity and symmetry of its integral representation, together with any fixed set of coefficient constraints, already force descent.

Fix a height $H>4$, an integer $k\ge0$, a tolerance $\epsilon>0$, any integer $m\ge0$ and $0<\delta<1/2$. Prescribe the values of $X$ and its derivatives through arbitrary finite orders at finitely many complex points, always taking the values from the actual $X$. There is an even real entire function $X_*$ of order one with the following simultaneous properties.

* It has exactly those prescribed Taylor data. In particular any finite selection of tilted coefficients can be preserved, together with any finite collection of Jensen polynomials of $X$.
* It has the same zeros through height $H$ with their integer multiplicities, and differs from the original divisor at only finitely many sites. All zeros stay in $|\Re w|<1/2$. A new quartet occurs at arbitrarily large height with right displacement arbitrarily close to $\delta$. All changed sites except the quartet lie on the line. In particular, if $X$ satisfies RH the new function has exactly one off-line quartet.
* For the actual positive even theta density $\Phi$ defined below, it admits a positive even density $\Phi_*$ satisfying
$$
 X_*(w)=\int_{\mathbb R}\Phi_*(x)e^{wx}\,dx,\qquad
 \max_{0\le j\le k}\sup_x\left|
 \frac{d^j}{dx^j}\left(\frac{\Phi_*(x)}{\Phi(x)}-1\right)\right|<\epsilon .
$$
The ratio is $1+O(e^{-4(m+2)|x|})$ at either end. Along the positive real axis $X_*(w)/X(w)=1+O(w^{-2m-4})$.
* Its sequence of tilted squared magnitudes is eventually strictly increasing at an exponential rate, even across square boundaries.

This construction uses the actual theta density and genuine critical-line zeros. It does **not** preserve the exact theta series, the Euler product or the exponentially small structure of the normalized Dirichlet series at real infinity. Those distinctions are essential. The conclusion rules out an inference from the listed data alone. It leaves the upper bound for zeta open.

## 2. Dividing by a finite collection of line factors

For $u=\pi e^{2x}$, the density is
$$
 \Phi(x)=e^{x/2}\sum_{n\ge1}(4n^4u^2-6n^2u)e^{-n^2u}.
$$
Indeed $U(x)=e^{x/2}\sum_{n\ge1}e^{-n^2u}$ satisfies $U(-x)=U(x)+\sinh(x/2)$ by the theta identity. Therefore $\Phi=(D^2-1/4)U$ is even. For $x\ge0$ the displayed terms are positive. Mellin integration and two integrations by parts first for $\Re w>1/2$, then analytic continuation, give $X(w)=\int\Phi(x)e^{wx}dx$. For $x\ge0$ we have
$$
 \Phi(x)=4\pi^2 e^{9x/2-\pi e^{2x}} C(x),\qquad
 C(x)=\sum_{n\ge1}n^4(1-3/(2n^2u))e^{-(n^2-1)u}.
$$
Here $C\ge1-3/(2\pi)>0$ and all fixed-order derivatives of $C$ and $1/C$ are bounded by termwise estimation.

For a real frequency $b>0$ define
$$
 (T_b f)(x)=\int_0^\infty \frac{\sin(bv)}{b} f(x+v)dv .
$$
Then $(D^2+b^2)T_b f=f$. If $f$ is real even, smooth, rapidly decreasing together with its derivatives at both ends at every exponential rate, and its bilateral transform vanishes at $ib$, the function $T_bf$ is again real even with those decay properties. Indeed the integral of $\sin(b(y-x))f(y)$ over the full line vanishes, so the positive-tail formula also equals the reflected negative-tail formula. By integration by parts its transform is the original one divided by $w^2+b^2$. Thus products of these operators divide by any collection of available line factors, respecting multiplicities.

For a fixed number $l$ of such factors we will use the uniform estimate
$$
 \left\|\frac{T_{b_1}\cdots T_{b_l}\Phi}{\Phi}\right\|_{C_b^k}
 \le C_{k,l}\prod_{j=1}^l b_j^{-2}.                                 \tag{1}
$$
The norm takes the maximum of the suprema of derivatives through order $k$. It suffices to work on $x\ge0$. Integration by parts once in each shift variable extracts $\prod b_j^{-2}$. The remaining terms, one for each subset of the variables, are integrals with $d$ shifts of the form
$$
 \int_{[0,\infty)^d}\prod_j\cos(b_jv_j)\,
 \frac{\Phi^{(d)}(x+V)}{\Phi(x)}\,d\mathbf v,
 \qquad V=\sum_j v_j,
$$
including the constant one for $d=0$. Put $B=e^{2x}$ and $E=B(e^{2V}-1)$. Differentiating the ratio up to $k$ times in $x$ gives absolute bounds
$$
 C_{k,d} B^d e^{(2d+9/2)V}(1+E)^k e^{-\pi E}
 \le C'_{k,d} B^d e^{-cBV}.
$$
For the first inequality expand $\Phi^{(d)}$ as its exponential prefactor times a polynomial of degree at most $d$ in $e^{2(x+V)}$ with bounded smooth coefficients. Differentiating the exponential ratio costs at most a polynomial in $E$. For the second use $E\ge2BV$ and $e^{2V}\le1+E$. The last bound is integrable uniformly in $B\ge1$ in $d$ variables. This proves (1). In the original integral, instead using $|\sin(bv)/b|\le v$ and the same exponential-ratio bound gives decay $O_{k,l}(B^{-2l})$ for the ratio and its fixed derivatives.

## 3. A rational modification with prescribed zeros of the difference

The only zero supply needed is that arbitrarily high bands $[R_0,2R_0]$ contain two line ordinates at distance at most one, and that each fixed positive relative interval $[aR_0,bR_0]$, $a<b$, contains line ordinates. These follow from the [local compression estimate, Index §§2–3, (4)](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/matrix/Index.md), by pigeonholing. That estimate proves the line supply without assuming a growing band of verified zeros. Alternatively the classical positive-proportion theorem for zeros on the critical line on dyadic intervals suffices, taking the auxiliary intervals below dyadic and allowing repeated ordinates within the primary pair.

Let $y=w^2$. Choose a monic real polynomial $P(y)$ so $P(w^2)$ vanishes to at least one more than each prescribed derivative order at the prescribed points. Include conjugate points, and take $P=1$ if the list is empty. Choose $d=\deg P$ distinct fixed positive line ordinates $b_j>H+1$ of $X$ with $P(-b_j^2)\ne0$, and put
$$
 Q(y)=\prod_{j=1}^d(y+b_j^2),\qquad
 E(y)=\frac{P(y)}{Q(y)}=1+\sum_{j=1}^d\frac{c_j}{y+b_j^2}.
$$
To retain logarithmic-derivative coefficients through order $n$ at the Cayley center $1+it$, prescribe the data of $X$ through order $n+1$ there. The center is regular and nonzero. The same prescription works at every member of any finite list of centers.

Choose two further positive line ordinates $t_1,t_2\to\infty$ with $|t_1-t_2|\le1$, using two available factors if equal. Define
$$
 R^2=(t_1^2+t_2^2)/2,\qquad A=(t_1^2-t_2^2)/2,\qquad
 D_R(y)=(y+t_1^2)(y+t_2^2)=(y+R^2)^2-A^2 .
$$
Here $A=O(R)$. Choose $m$ further line ordinates $l_i$ with $l_i/R$ in fixed pairwise separated closed intervals of positive length inside $(0,1)$. All these choices avoid the fixed data and the fixed poles for large $R$. Write
$$
 V_R(y)=\prod_{i=1}^m\frac{l_i^2-R^2}{y+l_i^2},\qquad
 c_R=A^2+4\delta^2 R^2,
 \qquad X_*(w)=X(w)\left(1+\frac{c_R E(y)V_R(y)}{D_R(y)}\right).        \tag{2}
$$
Every pole of the multiplier is canceled by the selected factors of $X$. The resulting function is real, even and entire of order one. It preserves all the prescribed data, and the large-real-axis ratio follows from the degrees. The rational factor is nonconstant.

To locate the new zeros, clear the denominator of the multiplier in (2). The numerator has degree $d+m+2$ in $y$. At $y=-R^2+Rz$ with $z$ bounded, $E(y)=1+O(R^{-2})$ and $V_R(y)=1+O(R^{-1})$. Hence
$$
 \frac{D_R(y)+c_R E(y)V_R(y)}{R^2}=z^2+4\delta^2+O(R^{-1}).
$$
Rouché's theorem gives two conjugate roots $z=\pm2i\delta+o(1)$. In the $w$ plane these yield the quartet with displacement $\delta+o(1)$ and positive height $R+o(1)$, strictly in the strip and off the line.

Near a fixed pole $-b_j^2$, multiply the factor in parentheses in (2) by $y+b_j^2$. On a fixed small disk the result is $y+b_j^2+O(R^{-2})$. There is one root, real and within $O(R^{-2})$ of the pole, by Rouché and reality. Near $-l_i^2$ put $y=-l_i^2+z$ and multiply by $z$. The result is $z+O(1)$ with a constant uniform for $|z|\le R$ by separation of the chosen intervals. Applying the same argument on a sufficiently large fixed circle gives one real root at bounded distance. All these real roots in $y$ are negative and correspond to line ordinates above $H$. This exhausts the degree. If any new root coincides with a retained zero its multiplicity adds. The divisor still has integer multiplicities.

## 4. Positivity and the failed descent

To recover the density in (2), add to $\Phi$ the function
$$
 c_R\prod_{i=1}^m(l_i^2-R^2)\,
 T_{t_1}T_{t_2}\left(\prod_{i=1}^m T_{l_i}\right)
 \left(\Phi+\sum_{j=1}^d c_j T_{b_j}\Phi\right).
$$
This formula can be read term by term. All the indicated divisions are available. The added function divided by $\Phi$ has $C_b^k$ norm $O(R^{-2})$ by (1), since the prefactor is $O(R^{2+2m})$ and the $m+2$ large frequencies each save $O(R^{-2})$. The additional divisions at fixed ordinates cost only fixed constants. The bound without integration by parts gives $O(e^{-4(m+2)|x|})$ at the ends for each fixed choice of $R$. Choosing $R$ sufficiently large proves the ratio and strict positivity assertions.

The modified divisor retains all the hypotheses used for the off-line implication of [Descent §2](Descent.md). It has a nonzero right displacement, the same low-ordinate exclusion, symmetry, local finiteness and summable inverse-square mass. The logarithmic derivative of its rational correction adds precisely the differences of the corresponding pole terms. Therefore its tilted squared magnitudes increase strictly and exponentially at all sufficiently late indices.

Matching an arbitrary **finite** collection of observations does not give one modification matching an infinite sequence. In fact (2) changes the logarithmic derivative on the positive real axis by a nonzero rational function, which cannot have the exponential decay of an absolutely convergent ordinary Dirichlet series with zero constant term. Thus the exact global Euler input is a meaningful additional constraint.
