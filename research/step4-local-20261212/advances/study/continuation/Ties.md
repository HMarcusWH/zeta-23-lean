# Exact shared negative grounds at the same cutoff

Here the carriers are the actual **pole-neutral** even and odd spaces. This chapter concerns the last conjunct of [EventualNegativeGroundClosure](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICARound4/ClosureConsumers.lean#L175-L186). Its quantifiers allow arbitrary $K\ge3$ and real apertures. No first-bad selector or predecessor hypothesis is added.

**Theorem.** Suppose the positive displacement supremum $\theta$ of the zeta zeros is attained by exactly one distinct quadruple, represented by $p=\theta+i\gamma$, $\gamma>0$. Multiplicity $m$ may exceed one. The other displacements may approach $\theta$ arbitrarily closely. Then there are constants $\eta>0$, $c>0$ and a sequence of disjoint phase intervals of fixed positive length with centers $L_j$ spaced by $2\pi/\gamma$ such that, for every sufficiently late interval and **every integer** $3\le K\le\eta L_j$,

* the even pole-neutral ground is negative throughout the interval,
* the strictly lower ground at its left end is even and at its right end is odd,
* at some aperture $L$ in that interval the two grounds are equal, at most $-c\,e^{\theta L}(K/L)^{13}$.

Thus in this case the two strict branches and genuine negative ties all occur, already at $K=3$. The theorem is an implication about a hypothetical off-line spectrum. It gives no evidence that such a zero exists.

## 1. Uniform coordinates at small relative bandwidth

Use the [Schur chapter](Schur.md) §1 normalization, $w=\rho-1/2$, $\sigma=+1$ for even and $-1$ for odd. One can minimize over **real-valued** physical functions. Indeed conjugation preserves the physical parity, the boundary and pole conditions and the real symmetric form, whose values add on real and imaginary parts. For a real function of norm one write
$$
 f(t)=L^{-1/2}\sum_{j=-K}^K x_j e^{2\pi ijt/L},\qquad
 h=2\pi K/L,\quad M_r=(2K+1)^{-1/2}\sum_j x_j(ij/K)^r.
$$
Thus $\sum |x_j|^2=1$, all $M_r$ are real of modulus at most 1, and those of the opposite parity vanish. Boundary flatness gives $M_0=M_1=M_2=0$. Let $r_0=3$ in the odd space, $r_0=4$ in the even space and put $s=r_0+2$, respectively 5 and 6.

For $h<\tfrac12\min(1/2,\inf_w |w|)$ the Laplace transform has the convergent expansion
$$
 F_f(w)=(1-e^{-wL})A_f(w),\qquad
 A_f(w)=\sqrt{\frac{2K+1}{L}}\sum_{r\ge0}\frac{h^r M_r}{w^{r+1}}.
$$
At $w=1/2$ the pole condition is precisely
$$
 M_{r_0}=-4h^2 M_s-16h^4M_{s+2}-\cdots.
$$
The pole at $-1/2$ vanishes by parity. Eliminate $M_{r_0}$ to obtain
$$
 A_f(w)=\sqrt{\frac{2K+1}{L}}h^s
 \left[M_s B_s(w)+h^2 E_f(w)\right],\qquad
 B_s(w)=\frac{1-4w^2}{w^{s+1}},\quad
 |B_s(w)|+|E_f(w)|\le C(1+|w|)^{-s+1}. \tag{1}
$$
This follows by summing two geometric tails. All estimates are uniform in $K$, unit vectors and sufficiently small $h$. In particular the error retains two powers of $h$ even if $M_s$ is tiny.

There is a constant $\kappa>0$ such that for every $K\ge3$ and sufficiently small $h$ each carrier has a unit vector with $|M_s|\ge\kappa$. To verify this, use the real coordinate space of reflection parity before imposing any constraints. The Gram matrix of the row functionals $M_r$ for $r=0,2,4,6$ or $r=1,3,5$ is, up to row signs, the matrix of the discrete moments of monomials at $j/K$, each with weight $1/(2K+1)$. For the odd case the constant unit imaginary phase converts the imaginary coefficients to real ones. These rows have full rank at $K=3$ and above by polynomial interpolation in $(j/K)^2$ at the nonnegative nodes for even and positive nodes for odd. As $K\to\infty$ the Gram matrices tend to positive definite moment matrices on $[-1,1]$. Thus the least singular values have a common positive lower bound. Replacing the $r_0$ row by $M_{r_0}+4h^2M_s+\cdots$ changes the row by $O(h^2)$ in norm. The bound persists, and projecting the last row off the preceding rows proves the assertion. This also proves constant rank and continuity of the carriers at fixed cutoff as $L$ varies in this regime.

## 2. A signed scalar at leading order

Write
$$
 D_s=e^{\theta L}\frac{2K+1}{L}h^{2s}.
$$
For each parity, uniformly over its real unit sphere,
$$
 \frac{W(f)}{D_s}=a_s(L)M_s^2+
 O\left(h^2|M_s|+h^4\right),\qquad
 a_s(L)=4m\sigma\Re(e^{i\gamma L}B_s(p)^2)+o(1). \tag{2}
$$
For detail, a distinct off-line quadruple represented by $w$ in the first quadrant contributes
$$
 4m_w\sigma\Re\big((e^{wL}+e^{-wL}-2) A_f(w)^2\big).
$$
A critical-line pair contributes the same expression with factor 2 in place of 4 for $w=i\gamma_w$, by the same reversal and reality identities. In the exact coefficient $a_s$ retain **all** the pure $B_s^2$ terms with their normalization $e^{-\theta L}$. Their absolute values have a summable majorant by (1) and $\sum m_w|w|^{-2}<\infty$. Every term away from the single extremal quadruple tends to zero individually. Dominated convergence gives the $o(1)$ without a gap assumption. The cross and square terms involving $E_f$ give the explicit remainder in (2). In particular the $o(1)$ multiplies $M_s^2$. A general additive $o(1)$ would be insufficient.

If $a_s\le-c_0<0$, the carrier bound on $M_s$ gives a bottom at most $-c_1D_s$ for small $h$. If $a_s\ge c_0>0$, completing the square in (2) gives a bottom at least $-C_1h^4D_s$. In either case the absolute value of the bottom is at most $C_2D_s$.

## 3. Opposite order and a common ground

Put $U=e^{i\gamma L}B_5(p)^2$. This has constant nonzero modulus. The two leading coefficients in (2) are $-4m\Re U$ for odd and $4m\Re(U/p^2)$ for even. At $\arg U=3\pi/2$ the latter is strictly negative since $\Im(1/p^2)<0$. Choose a small fixed symmetric phase interval around that phase with the even coefficient bounded strictly below zero throughout. At the left endpoint the odd coefficient is strictly positive and at the right it is strictly negative. The errors in $a_s$ tend to zero uniformly on all late intervals.

At the left endpoint the odd bottom is bounded below by $-C_1 h^4 D_5$, whereas the even bottom is at most $-c_1 D_6=-c_1 h^2 D_5$. At the right endpoint the odd bottom is at most $-c_1D_5$ and the even one is bounded below by $-C_2 h^2D_5$. Choose $\eta$ small so both comparisons are strict for all the indicated cutoffs. The matrix entries and constraints vary continuously for each fixed $K$ by the explicit series and the rank check. The intermediate value theorem gives an exact equality on that same cutoff. The uniformly negative even estimate there and $D_6\ge c_2 e^{\theta L}(K/L)^{13}$ finish the proof.

## 4. More than one leading quadruple

If several or infinitely many quadruples attain $\theta$, replace the leading term by the absolutely uniformly convergent sum over them in (2). All error bounds persist. A sufficient condition for the same three conclusions on **relatively dense** intervals is rational linear independence of their positive ordinates in every finite subset. Indeed take one representative at the phase $3\pi/2$ above. Prescribe this same phase for each of finitely many others in their own variables $e^{i\gamma_w L}B_5(w)^2$. Their even contributions at the center all have negative sign, and the derivative of their total odd coefficient is strictly negative there. The sums of the absolute derivatives converge by (1) with one additional factor $|w|$. Choose a short interval first, using a uniform second-derivative bound for the odd sum and first-derivative bound for the even sum, with margins supplied by the single chosen representative. Then choose the finite subset so the remaining tails are smaller than these margins. By the torus approximation theorem for a real one-parameter group, the simultaneous finite phase neighborhood recurs with bounded gaps. To see the bounded-gap assertion, translates of the open neighborhood by the dense orbit cover the compact torus and admit a finite subcover. On those intervals the same comparisons and intermediate value argument apply.

With no independence hypothesis and at least one attained positive maximum, the leading odd coefficient is a nonzero uniformly almost periodic function of mean zero. Nonzero follows by extracting any frequency by averaging, using absolute convergence. It therefore takes a strictly negative value, since a continuous nonnegative almost periodic function positive somewhere has positive mean by relatively dense recurrence. The finite phase recurrence argument on the orbit closure gives arbitrarily late intervals on which the strict odd branch holds for all sufficiently small $K/L$, $K\ge3$. The proof here leaves the general strict-even and tie conclusions open for dependent extremal phases, and gives no such phase description when the supremum is unattained.


## Appendix. A synthetic spectrum with no late negative tie at cutoff three

**Synthetic example only.** Keep the same physical carriers and form, but prescribe two distinct extremal quadruples of unit multiplicity represented by $\theta+i\gamma$ and $\theta+4i\gamma$, with $\gamma=100$ and $\theta>0$ sufficiently small. One may add any symmetric, locally finite family of strictly smaller displacements satisfying the summability in §2. This example tests what follows from symmetry and summability alone. It makes no claim about the existence of these zeros for zeta.

Put $x=\gamma L$, $A=B_5(i\gamma)^2>0$ and $a=B_5(4i\gamma)^2/A\in(0,4^{-8})$. Divide the extremal odd and even coefficients of §2 by $-4A$ and $-4A/\gamma^2$, respectively, to obtain functions $F_\theta(x),G_\theta(x)$. By $B_6(p)=B_5(p)/p$ their uniform limits as $\theta\downarrow0$ are
$$
 F_0=\cos x+a\cos 4x,\qquad
 G_0=\cos x+(a/16)\cos 4x .
$$
Here the limit is of the leading coefficients only. For $|\cos x|\le1/10$ one has $\cos 4x\ge .92$, hence $F_0-G_0\ge .86a$. For $\cos x>1/10$ one has $F_0>.099$, and for $\cos x<-1/10$ one has $G_0<-.099$. Fix $\theta>0$ small enough that both uniform changes are below $a/16$. It follows that
$$
 G_\theta(x)\ge-a/4\quad\Longrightarrow\quad F_\theta(x)\ge a/4
 \qquad\text{for all }x .
$$

At $K=3$ each constrained real space is one dimensional by §1. Consequently $|M_6|\ge\kappa$ for **every** even real unit vector. For sufficiently late $L$, a negative even ground therefore forces $G_\theta(x)\ge-a/4$ by (2). The implication above gives an odd ground at most $-cD_5$, strictly lower than the even ground, which is at least $-C h^2 D_5$. Thus at this cutoff the synthetic spectrum has neither a negative tie nor a strictly lower negative even ground at any sufficiently late aperture. An extension of the three conclusions of §4 to general dependent phases would require further information about the spectrum.
