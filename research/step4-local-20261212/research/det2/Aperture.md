# What an entire fixed aperture can miss

**A boundary for a native spectral proof.** A finite range of the [Cayley test](Cayley.md) is only a small part of the Weil form on a fixed interval. One might try to upgrade that range by using **all** smooth physical pairings on the interval together with the reflection law, exact low zeros, counting asymptotics and the pole normalization. There is a spectral obstruction even with those extra data. It persists if the aperture, the verified height and the number of matched derivatives are chosen as large as desired before constructing the comparison. The comparison depends on these choices.

## 1. Statement

Write $X(z)=\xi(1/2+z)$ with the usual entire completion $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$. For any finite $A,H>0$ and integer $r\ge0$, there is an even real entire function $Y$ of order one with all zeros in $|\Re z|<1/2$ and at least one off the imaginary axis, with the following properties.

* The zeros through $|\Im z|\le H$ agree exactly with those of $X$, including multiplicities. At all larger heights the two counting functions differ by $O(1)$.
* The derivatives of $Y$ and $X$ through order $r$, including values, agree at both $z=1/2$ and $z=-1/2$.
* Replace the zeros of $X$ by the zeros of $Y$ in the spectral sum for $W$ in [Packet](Packet.md). The resulting form agrees with $W(f,h)$ for **every** $f,h\in C_c^\infty$ supported in a common interval of length at most $A$, including complex and pole-neutral tests. In fact the two zero traces agree as distributions on $(-A,A)$.
* On $\Re z\ge 1/2$ the ratio $Y/X$ has a branch of the logarithm with $\partial_z^k\log(Y/X)=O_{k,m,Y,A}(e^{-A\Re z}(1+|z|)^{-m})$ for every fixed pair of nonnegative integers $k,m$.

If RH is false take $Y=X$. **Assuming RH**, we construct a distinct $Y$ having exactly one off-axis quartet. Its displacement can be arbitrarily small and its height arbitrarily large. Except for the two pairs used to create the quartet, the changes are square-summable real shifts of line ordinates. They can have arbitrarily small $\ell^2$ norm. This conditional construction is the substantive assertion.

The off-line conclusion gives $|Z_n(Y)|\to\infty$ exponentially by Cayley §§3–4. That proof only needs absolute summability, symmetry, nonzero weight at every off-axis site and local finiteness. They hold for $Y$ by its counting bound and the construction of $g$. If $A>7+10N$, the first $N$ tests, including their full Gram matrices, are exactly those for $X$. Taking a new $Y$ for each $A$ does not give a single alternative that matches the actual form on unbounded apertures.

## 2. A supply of frequencies under RH

In the rest of the proof assume RH. Write the positive line ordinates as $\gamma$ with copies counted when indicated. The gaps between **distinct** positive ordinates tend to zero. Here is a derivation to specify how much regularity is being used.

For any $\epsilon>0$ choose a nonzero real even smooth compactly supported bump with Fourier transform $F$. For a sufficiently large fixed $M$, $h(u)=(\epsilon^2-u^2)F(Mu)^2$ has positive integral by scaling. It is entire, is Schwartz on fixed horizontal strips, has compactly supported Fourier transform and is nonpositive on the real axis outside $(-\epsilon,\epsilon)$. Apply the [Guinand–Weil formula, Carneiro and Milinovich, Lemma 2.2](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2023/files_CTF-2023/05-Carneiro-Milinovich.pdf#page=7) to $h(u-T)$. The prime term is bounded independently of $T$, since translation only modulates a finite sum. Pole terms decay. Stirling's formula and the Schwartz tail give the gamma term
$$
 \frac{\log T}{2\pi}\int_{\mathbb R} h(u)\,du+O_h(1).
$$
Indeed on $|u-T|\le T/2$ the real digamma term is $\log T+O(1)$, and outside it the tail absorbs its logarithmic growth. Under RH all ordinate arguments are real, so the positive sum forces an ordinate within $\epsilon$ of $T$ for every sufficiently large $T$. In particular the distinct count divided by $T$ tends to infinity, by packing disjoint intervals with arbitrarily small fixed radius. Removing $O(T)$ sites still leaves a set with this last property.

## 3. An invertible differential for the full interval and the jets

Work over the reals in $\mathcal H=L^2(0,L)\oplus\mathbb R^{r+1}$ for some $L>A$. Take an even smooth cutoff $\chi$ with $0\le\chi\le1$, equal to one on $[-A,A]$ and zero near and beyond $\pm L$. Write $a=1/2$ and
$$
 d_k(\lambda)=\left.\partial_z^k\frac{2\lambda}{z^2+\lambda^2}\right|_{z=a},
 \qquad d(\lambda)=(d_0(\lambda),\ldots,d_r(\lambda)).
$$
The extra length will allow the corrections to decay faster than every power. Put $\omega_n=n\pi/L$. By §2 pick a distinct positive ordinate $\lambda_n=\omega_n+\eta_n>H+2$ for every $n\ge n_0$ with $\eta_n\to0$. Take $n_0$ large enough that $\eta=\sup|\eta_n|<\pi/(4L)$ and $e^{L\eta}-1<1$. Use columns
$$
 C_n=\left(-(1-\chi)\sin(\omega_n t)-\chi\sin(\lambda_n t),d(\lambda_n)\right).
$$
For the first component temporarily fill the initial indices with the unmodified negative lattice sines. The perturbation of full sine synthesis has operator norm at most
$$
 \sqrt{L/2}\sum_{l\ge1}\frac{(L\eta)^l}{l!}
 =\sqrt{L/2}(e^{L\eta}-1).
$$
Indeed the $l$-th Taylor term is lattice sine or cosine synthesis applied to coefficients multiplied by the $l$-th powers of the shifts, followed by multiplication by $\chi(t)t^l/l!$. Both unperturbed systems on positive indices are orthogonal with squared norms $L/2$. Invertibility follows by the Neumann series. Delete the temporary initial indices. The tail has closed range of codimension $n_0-1$ and bounded inverse on that range. The rows $d_k(\lambda_n)$ are square summable, so appending them gives a closed graph of codimension $n_0-1+(r+1)$ in $\mathcal H$.

For unselected actual ordinates $\lambda>H+2$ use supplementary columns $(-\chi\sin(\lambda t),d(\lambda))$. They span the finite-dimensional quotient by the tail. Otherwise an orthogonal witness $(u,b)$ against both sets of columns would satisfy
$$
 -\int_0^L \chi(t) u(t)\sin(\lambda t)\,dt+\sum_{k=0}^r b_k d_k(\lambda)=0
$$
at a superlinear number of distinct points up to height $T$. Multiplication by $(\lambda^2+a^2)^{r+1}$ gives an entire function of finite exponential type with polynomial prefactor. Unless it vanishes identically it has $O(T)$ zeros in the disk of radius $T$, by Jensen's formula on disks of twice that radius about a nonzero evaluation point. It therefore vanishes identically. At $\lambda=ia$, $d_k$ has a pole of order exactly $k+1$, as seen by writing $2\lambda/(\lambda^2+z^2)=1/(\lambda-iz)+1/(\lambda+iz)$. Descending pole orders force every $b_k=0$. Completeness of the full sine system gives $\chi u=0$. Orthogonality to the tail then makes $u$ a finite sine polynomial, which vanishes on $(0,A)$, hence everywhere. Thus finitely many actual extra columns complete the tail to a bounded isomorphism by choosing a basis of the quotient. The resulting set $\{\lambda_j\}$ is separated, and uses just $O(T)$ ordinates up to $T$.

## 4. Correcting a quartet exactly

For small real $v=(v_j)\in\ell^2$ move **one copy** of each pair $\pm i\lambda_j$ to $\pm i(\lambda_j+v_j)$. Use the following map $\Phi$ to measure the change.
$$
 \begin{aligned}
 U_v(t)&=\sum_j\frac{\cos((\lambda_j+v_j)t)-\cos(\lambda_j t)}{t},\\
 \Phi_*(v)(t)&=\chi(t)U_v(t)-(1-\chi(t))
                  \sum_{n\ge n_0} v_n\sin(\omega_n t),\\
 \Phi_k(v)&=\left.\partial_z^k\sum_j
 \log\frac{z^2+(\lambda_j+v_j)^2}{z^2+\lambda_j^2}\right|_{z=a}
 \qquad(0\le k\le r).
 \end{aligned}
$$
The sum over $j$ includes the supplementary indices. The sum over $n$ only uses the tail. The logarithms are real at $a$ and analytic nearby. This is a $C^1$ map to $\mathcal H$. In the first component the linear part is bounded by §3. The remainder series converges uniformly by the bound $t\sum_j v_j^2/2$. Its derivative in a direction $w$ has uniform norm at most $L\|v\|_2\|w\|_2$, with the analogous Lipschitz bound between two base points by the sine difference estimate. For the other components the linear rows are in $\ell^2$. The second frequency derivatives of the logarithms and their indicated $z$ derivatives are uniformly bounded on a fixed neighborhood, so the same remainder and differentiability argument applies. The differential at zero is exactly the isomorphism of §3. By the Banach inverse function theorem, every sufficiently small discrepancy in $\mathcal H$ has a unique small correction.

From the remaining distinct ordinates choose $u_1,u_2>H+2$ arbitrarily high with $|u_1-u_2|$ arbitrarily small. This is possible by the superlinear count after deleting the selected set. Write $c=(u_1+u_2)/2$, $e=(u_1-u_2)/2$. Replace one pair at each of these two ordinates with the pairs of complex frequencies $c+i\delta,c-i\delta$, where $0<\delta<1/4$. The new centered zeros are $\pm\delta\pm ic$. The first discrepancy before applying the cutoff is
$$
 B_*(t)=2\cos(ct)\frac{\cosh(\delta t)-\cos(et)}{t}.
$$
Its $L^2(0,L)$ norm is $O_L(\delta^2+e^2)$ uniformly in $c$ for $|e|<1$. The remaining discrepancies $B_k$ are the log derivatives through order $r$, including the log value, at $a$ of
$$
 R_0(z)=\frac{(z^2+(c+i\delta)^2)(z^2+(c-i\delta)^2)}
 {(z^2+u_1^2)(z^2+u_2^2)}.
$$
These are $O_r(\delta^2+e^2)$ by Taylor expansion in the frequency at $c$, uniformly for large $c$. First choose the two sites close enough and then take $\delta$ small. The inverse theorem supplies $v$ with $\Phi(v)=-(\chi B_*,B_0,\ldots,B_r)$ and arbitrarily small norm. Require $\|v\|_2<1$. No low zeros change. The uniformly separated tail shifts change the counting function by $O(1)$, since only a bounded number of selected sites can cross any given height. The finitely many other changes have bounded effect as well.

### Rapid decay of the corrections

Freeze this solution. Rewrite the first equation in sine coefficients on $(0,L)$, normalized so the lattice series has coefficients $v_n$. The supplemental terms and $\chi B_*$ are smooth odd functions supported away from the endpoints $\pm L$, so their sine coefficients decrease faster than any power. Apart from the negative lattice synthesis, the $n$-th tail contribution is $v_n$ times
$$
 \chi(t)\int_0^1
 \left(\sin(\omega_n t)-\sin((\omega_n+\eta_n+\theta v_n)t)\right)\,d\theta.
$$
Its $k$-th sine coefficient, with $v_n$ factored out, is bounded for every integer $m\ge0$ by
$$
 |K_{kn}|\le C_m (|\eta_n|+|v_n|)(1+|k-n|)^{-m}.
$$
Indeed extend oddly to $(-L,L)$ and take the frequency difference by integrating the derivative. The Fourier transform of $t\chi(t)$ decays rapidly at both the sum and difference frequencies, and the offsets are bounded.

For fixed $p\ge0$ restrict the resulting equation to $k,n\ge N$ with $N$ large. Move the finitely many columns $n<N$ to the rapidly decaying right side. The remaining equation is $(I-K_N)v_{\ge N}=b$. On the space with norm $\|(1+n)^p v_n\|_2$ the kernel is bounded in operator norm by
$$
 C_m\sup_{n\ge N}(|\eta_n|+|v_n|)
 \sum_{l\in\mathbb Z}(1+|l|)^{p-m},
$$
using $(1+k)/(1+n)\le 1+|k-n|$ and the convolution inequality. Choose $m>p+1$ and then $N$ so that this is below $1/2$ in both the weighted and ordinary spaces. The two Neumann inverses give the same solution by uniqueness in the ordinary space. This proves $\sum_n (1+n)^{2p}|v_n|^2<\infty$ for every $p$. Consequently $U_v$ is smooth on the real axis with bounded derivatives of each order, by integrating the frequency derivative of each cosine before dividing by $t$.

## 5. Entire function, trace and normalization

Define
$$
 Y(z)=X(z)R_0(z)\prod_j\frac{z^2+(\lambda_j+v_j)^2}{z^2+\lambda_j^2}.
$$
Away from the indicated poles the product converges normally on compacta by $\sum_j|v_j|/\lambda_j<\infty$. All poles are canceled by the selected copies of the zeros of $X$. This gives exactly the desired zero multiset, allowing multiplicities. The paired Hadamard product for $X$ follows by evenness and order one. Replacing the pairs gives the paired product for $Y$ up to a nonzero constant since $\prod_j(1+v_j/\lambda_j)^2$ converges. The counting estimate $O(T\log(2+T))$ gives growth at most $\exp(O(R\log(2+R)))$ at radius $R$, by summing $\log(1+R^2/|\lambda|^2)$ over the pairs. The zero count forces order at least one. Reflection, reality and the two asserted jets follow by construction.

On the time interval $(0,A)$ the difference of the cosine sums over positive pairs is $t(U_v+B_*)=0$ in $L^2$. Extend evenly to negative $t$. This identity holds on the whole open interval as distributions, including at zero, since the finite differences converge in $L^2$ there. Each separate full zero trace converges on smooth compact tests by rapid decay and the counting bound. For smooth $f,h$ the integrand in the spectral pairing is the transform of $t\mapsto\int f(t+x)\overline{h(x)}\,dx$, a smooth correlation supported in $[-A,A]$. The trace difference pairs to zero with that correlation by the same $L^2$ convergence on the closed interval up to null sets. This proves the claimed equality of all physical forms without a restriction on their rank.

## 6. What remains of the large-real-part expansion

Let $D(t)=B_*(t)+U_v(t)$ for all $t>0$. It is smooth, vanishes on $(0,A)$, and each derivative is $O_k(e^{\delta t})$ at infinity by §4. For $\Re z>\delta$ the elementary Laplace integral for the difference of two cosines divided by $t$ gives
$$
 \log(Y(z)/X(z))=-2\int_A^\infty e^{-zt}D(t)\,dt.
$$
For each finite difference this formula with lower limit zero follows by differentiating with respect to the frequency and integrating back. It extends to the two complex frequencies by analyticity. Absolute summability of the shifts justifies passage to the limit and the exact gap permits changing the lower limit to $A$. Multiplication by $(-t)^k$ followed by $m$ integrations by parts proves the estimates of §1. Every derivative vanishes at $A$, and $\Re z-\delta\ge1/4$ on the stated region. In particular for any fixed $N$ with $A>\log N$, removing the usual completion from $Y$ preserves the real-axis large-$s$ Dirichlet expansion through $N$ with remainder $o(N^{-s})$.

There is a sharp limit on what this example preserves. Write $\widetilde\zeta(s)=\zeta(s)Y(s-1/2)/X(s-1/2)$. In the distinct construction this function **cannot** have an ordinary absolutely convergent Dirichlet series on any right half-plane. On any sufficiently far right vertical line the difference from $\zeta$ is bounded and tends to zero at both ends by the preceding formula. If the two series converged absolutely there, taking the vertical mean after multiplication by $n^{it}$ would give zero for each coefficient difference times $n^{-\Re s}$, by termwise integration. Then the functions would agree identically, contrary to the new quartet.

Thus finite apertures and finite normalizations allow a comparison that fails the desired upper. The global Dirichlet series rules out this particular comparison. This result leaves open a genuinely native argument using relations across unbounded apertures. It neither supplies such an argument nor asserts that any alternative spectrum is the spectrum of zeta.
