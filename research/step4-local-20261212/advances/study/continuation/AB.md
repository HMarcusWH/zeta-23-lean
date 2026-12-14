# Paths A-X and B-Y | The original field at the damping boundary

**Paper results on the PR 333 definitions.** The causal range closure holds at the exact displacement supremum, even when the supremum is unattained. At an unattained boundary, Section 6 characterizes exact range by a nonnegative sum over nearby zero pairs. At damping $1/2$ exact range holds unconditionally. At zero damping the following conditions are equivalent to RH.

- A canonical input obtained by tapering a finite prime history has residual tending to zero. It suffices to check a subsequence and to measure the output up to twice the history length.
- The best residual with input norm at most $B$ has order $B^{-1}$ as $B\to\infty$.
- The **actual undamped N34 residual norm** has order $n^{-1/4}$. The corresponding approximation norm has order $n^{1/4}$ under RH.

The two-sided rates use one rigorously known low simple zero. The undamped input is **never** in the exact range. These results identify the quantitative estimates one would need. They do not prove RH or supply an unconditional vanishing estimate. No new Lean certification is claimed.

## 1. Objects and dependencies

Use [the two original targets](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExceptionalZero/NativeAnalyticOutputSufficiency.lean#L19-L44) and [the N29–N34 formulas](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/Step123NativeFieldRecord.lean#L668-L790). Put $s_0=1/4096$. Let $j$ denote nativeOriginalSource and $J$ its bilateral Laplace transform. On the causal half-line, extended by zero to negative times, set

$$
 X(t)=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}j(t-\log n),\qquad
 U(t)=\sum_{n\ge2}\frac{\log n}{\sqrt n}j(t-\log n).
$$

For $t\ge0$, let $q=\lfloor e^t\rfloor$, $a(t)=e^{-3t/2}q(q+1-e^t)$, $c(t)=-e^{-t/2}+2e^{-3t/2}$, and extend both kernels by zero for $t<0$. Then $Y=c*U=a*X$ pointwise. Write $h_\epsilon(t)=e^{-\epsilon t}h(t)$ for $\epsilon\ge0$, and $T_\epsilon f=a_\epsilon*f$ on complex causal $L^2$. Thus $a_\epsilon*X_\epsilon=Y_\epsilon$ locally irrespective of global square integrability. We have $\|T_\epsilon\|<605/621$, $0\le a\le e^{-t/2}$ on the half-line, and $|U(t)|\le C(1+t+s_0)e^{-t/2}$. Consequently $|Y(t)|\le C'(t+t^2)e^{-t/2}$ there, by integration against $|c(t)|\le3e^{-t/2}$. In particular $tY\in L^2$.

Let $\theta=\sup(\{0\}\cup\{\Re\rho-1/2:\rho\ \text{nontrivial zero}\})$, so $0\le\theta\le1/2$. By [the order-zero identification and finite histories](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICAFollowup/NativeSourceFamily.lean#L34-L99) and [the native field envelope](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICAFollowup/UniformSourceBounds.lean#L1181-L1198),

$$
 |X(t)|\le K e^{\theta t}\quad(t\ge0),\qquad K=\text{nativeFieldOrderConstant}(0)>0.
$$

[NativeCuts](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICARound2/NativeCuts.lean#L95-L124) already gives the equivalences between $\theta=0$, RH, A-X and B-Y where the latter two quantify over all positive dampings. We now treat **individual** dampings, including zero, for this same $Y$.

## 2. Exact and closed range

For every $\epsilon\ge0$,

$$
 Y_\epsilon\in\operatorname{Ran}T_\epsilon\iff X_\epsilon\in L^2,\qquad
 Y_\epsilon\in\overline{\operatorname{Ran}T_\epsilon}\iff\epsilon\ge\theta.
 \tag{1}
$$

For exact range, the forward implication uses uniqueness. If $T_\epsilon f=Y_\epsilon$, then for real $z>1$ all transforms converge absolutely by the envelope and Cauchy–Schwarz. The positive transform of $a_\epsilon$ cancels to give $\widehat f(z)=\widehat X_\epsilon(z)$. Analytic continuation within $\Re z>1$ and Fourier uniqueness on a vertical line imply $f=X_\epsilon$ almost everywhere. The reverse implication follows directly from convolution. In particular exact range holds for $\epsilon>\theta$.

**Obstruction below the boundary.** If $\epsilon<\theta$, choose a zero $\rho=1/2+\delta+i\gamma$ with $\delta>\epsilon$. Write $w=\rho-1/2$, $p=w-\epsilon$, $m=\operatorname{ord}_\rho\zeta$ and $k=m-1$. The physical transforms at $v=z+\epsilon$ are

$$
 \widehat a_\epsilon(z)=A(v)=P(v)\zeta(1/2+v),\qquad
 \widehat Y_\epsilon(z)=-P(v)\zeta'(1/2+v)J(v),\qquad
 P(v)=\frac{v-1/2}{(v+1/2)(v+3/2)} .
$$

We only use these formulas away from $v=1/2$. The [original source visibility theorem](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExceptionalZero/NativeOriginalSourceLaplaceVisibility.lean) gives $J(w)\ne0$. At $p$ every $\widehat{T_\epsilon f}$ vanishes to order at least $m$. The $k$th derivative of $\widehat Y_\epsilon$ is $-P(w)J(w)\zeta^{(m)}(\rho)$, as in [the physical jet computation](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/ExceptionalZero/NativeActualInputZeroJets.lean#L59-L117). The norm of the derivative functional is $\|t^k e^{-pt}\|_2$. Hence for **every** $f$,

$$
 \|Y_\epsilon-T_\epsilon f\|_2\ \ge\
 |P(w)J(w)\zeta^{(m)}(\rho)|
 \frac{[2(\delta-\epsilon)]^{k+1/2}}{\sqrt{(2k)!}}>0.
 \tag{2}
$$

**Construction at and above the boundary.** Take $R\ge1$ and define $M_R(t)=(1-t/R)_+$ on $t\ge0$, $f_R=M_RX_\epsilon$ and $E_R=T_\epsilon f_R-Y_\epsilon$. For $\epsilon\ge\theta$ one has

$$
 \|f_R\|_2\le K\sqrt{R/3},\qquad
 \|E_R\|_2\le\frac{K}{(1/2+\epsilon)^2\sqrt R}+\frac{\|tY\|_2}{R}.
 \tag{3}
$$

Indeed $E_R=(M_R-1)Y_\epsilon$ plus the integral of $a_\epsilon(s)[M_R(t-s)-M_R(t)]X_\epsilon(t-s)$ over $0\le s\le t$. For fixed $s$ the bracketed contribution is supported on $s\le t\le s+R$ and the bracket is at most $s/R$ in absolute value. Apply Minkowski and integrate $s e^{-(1/2+\epsilon)s}$. This proves (1).

**Finite horizon.** Even for $\epsilon<\theta$, on $t\ge2R$ the unconditional envelope gives

$$
 |T_\epsilon f_R(t)|\le K e^{-t/2}\int_0^R e^u(1-u/R)\,du
 \le (K/R)e^{-(t-2R)/2}.
$$

Thus $\|E_R\|_{L^2(2R,\infty)}=O(1/R)$ for all nonnegative dampings. Equations (2)–(3) prove that $\liminf_{R\to\infty}\|E_R\|_{L^2(0,2R)}=0$ iff $\epsilon\ge\theta$. Only $n\le\lfloor e^{R+s_0}\rfloor$ in $X$ and $n\le\lfloor e^{2R+s_0}\rfloor$ in $U$ are used. This is a sequence of finite-history integrals. A single finite check does not decide the limit.

## 3. Exact boundary constants

For distinct nontrivial zeros write $w_\rho=\rho-1/2$, $b_\rho=m_\rho J(w_\rho)$ and $\mathcal B=\{\rho:\Re w_\rho=\theta\}$. Define

$$
 L_X=\sum_{\rho\in\mathcal B}|b_\rho|^2,\qquad
 L_E=\sum_{\rho\in\mathcal B}|b_\rho A'(w_\rho)|^2 .
$$

At $\epsilon=\theta$ the following limits hold, allowing empty sums.

$$
 \lim_{R\to\infty}\frac1R\int_0^R|X_\theta(t)|^2dt
 =\lim_{h\downarrow0}2h\|X_{\theta+h}\|_2^2=L_X,\qquad
 \lim_{R\to\infty}R\|E_R\|_2^2=L_E .
 \tag{4}
$$

In fact [the literal explicit formula](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICAFollowup/NativeExplicitFormula.lean#L561-L578) at order zero, [absolute summability at time zero](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICAFollowup/NativeExplicitFormula.lean#L144-L164) and [the trivial-zero estimate](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICAFollowup/NativeExplicitFormula.lean#L349-L375) yield

$$
 X_\theta(t)=-\sum_{\rho\in\mathcal B} b_\rho e^{i\Im\rho\,t}+o(1).
$$

Indeed $\sum |b_\rho|<\infty$ over all zeros, so all strictly subboundary terms tend collectively to zero by dominated convergence. The trivial-zero series decays geometrically in its index for $t\ge1+s_0$ and tends to zero. The Cesàro and normalized Abel means of the squared modulus follow by uniform finite-sum approximation and orthogonality in the limit of any two distinct frequencies. Bounded terms tending to zero have both means zero.

On $0\le t\le R$ the exact identity is

$$
 R E_R(t)=((s\,a_\theta(s))*X_\theta)(t)-tY_\theta(t).
$$

Here the first convolution uses the kernel $s\mapsto s a_\theta(s)$. It is integrable. Applying it to the preceding series multiplies each frequency by $-A'(w_\rho)$ up to an $o(1)$ error from the causal truncation and the bounded decaying remainder. Also $tY_\theta(t)\to0$. For $t>R$, $\lvert T_\theta f_R(t)\rvert\le(4K/R)e^{-(t-R)/2}$ by integrating $(R-u)e^{-(R-u)/2}/R$ for $0\le u\le R$. The resulting squared tail contributes $o(1)$ after multiplication by $R$. This proves (4). Only simple boundary zeros contribute to $L_E$, since $A'(w_\rho)=P(w_\rho)\zeta'(\rho)$.

An attained positive boundary gives $L_X>0$ by off-line visibility, ruling out exact range there. An unattained boundary gives $L_X=L_E=0$. Vanishing mean square alone leaves exact range at such a boundary undecided. Section 6 gives a separate criterion.

## 4. A single low zero and the sharp cost of approximation

For the two-sided undamped rates we use a **separate published input**. There is a simple zero $\rho_*=1/2+i\gamma_*$ with $14<\gamma_*<15$. See [the first ordinate](https://mathworld.wolfram.com/RiemannZetaFunctionZeros.html), [Platt, Theorem 5.1](https://research-information.bris.ac.uk/ws/portalfiles/portal/78836669/platt_zeta_submitted.pdf) for rigorous simplicity and location on the line, and [the verified data description](https://www.lmfdb.org/zeros/zeta/Reliability). This input is needed neither for (1) nor for (4).

At $w_*=i\gamma_*$, the actual $J(w_*)$ is $(\gamma_*^2+1/4)^2$ times the product of $\operatorname{sinc}(\gamma_* s_0/[r(r+1)])$ for $r\ge1$, using [the fixed widths and sinc convention](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/UniversalSincDetector.lean#L29-L87). Every factor is positive and the deficits from one are summable by $1-\operatorname{sinc} x\le x^2/6$. Thus $J(w_*)\ne0$. Under RH both constants in (4) are strictly positive. In particular the A-X energy has exact blowup $\|X_h\|_2^2\sim L_X/(2h)$ as $h\downarrow0$ under RH.

Set $T=T_0$ and $d(B)=\inf_{\|f\|_2\le B}\|Y-Tf\|_2$. For sufficiently small $r>0$, simplicity and visibility imply $|\widehat Y(r+w_*)|\ge u>0$ and $|A(r+w_*)|\le vr$ with fixed $v>0$. By bounded Laplace evaluation,

$$
 \|Y-Tf\|_2\ge u\sqrt{2r}-vr\|f\|_2 .
$$

Choose $r=\eta/(1+B)^2$ with $\eta>0$ sufficiently small that $u\sqrt{2\eta}>v\eta$ and the preceding estimates hold. Thus **unconditionally** $d(B)\ge c_*/(1+B)$ for $c_*>0$. In particular $Y\notin\operatorname{Ran}T$. Under RH take $R=3B^2/K^2$ in (3) for large $B$ to get the matching upper bound. If RH fails, (2) gives a positive uniform lower bound independent of $B$.

## 5. The actual N34 iteration

Use [the original adjoint iterates](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/NativeAdjointResidual.lean#L30-L76) at damping zero. Put $D=I-TT^*$, $F=I-T^*T$, $e_n=D^nY$, $g_0=0$ and $g_{n+1}=g_n+T^*e_n$. Then $e_n=Y-Tg_n$.

Since $\|T\|<1$, both $D$ and $F$ are contractions, with

$$
 \|Dh\|^2\le\|h\|^2-\|T^*h\|^2,\qquad
 \|Fh\|^2\le\|h\|^2-\|Th\|^2.
$$

These follow by expanding the squares. Because $D^kT=TF^k$, the norms $\|TF^k f\|$ are nonincreasing. Telescoping the second inequality gives $(n+1)\|D^nTf\|^2\le\|f\|^2$. Therefore

$$
 \|e_n\|\le d(B)+B/\sqrt{n+1}.
$$

Under RH choose $B=(n+1)^{1/4}$ to obtain $\|e_n\|=O((n+1)^{-1/4})$. For every dyadic block $N\le k<2N$ the first energy inequality gives

$$
 \sum_{k=N}^{2N-1}\|T^*e_k\|\le\sqrt N\,\|e_N\|=O(N^{1/4}).
$$

Summing blocks and the initial term yields $\|g_n\|=O((n+1)^{1/4})$. The unconditional estimate $\|e_n\|\ge c_*/(1+\|g_n\|)$ now gives both matching lower bounds. If RH fails, (2) applied to $g_n$ prevents even subsequential residual decay. In summary,

$$
 \mathrm{RH}\iff d(B)\asymp B^{-1}
 \iff \|e_n\|_2\asymp n^{-1/4}
 \iff \liminf_{n\to\infty}\|e_n\|_2=0 .
$$

The missing direction for an unconditional proof is an independent decay bound on this actual sequence, or a corresponding estimate on the finite histories. Operator contractivity and the energy inequality alone do not provide it.

## 6. Exact range at an unattained boundary

Suppose no zero attains $\theta$. Enumerate the distinct zeros as $\rho_i$, set $m_i=m_{\rho_i}$, $w_i=\rho_i-1/2$, $\gamma_i=\Im w_i$, $g_i=\theta-\Re w_i>0$, and $J_i=J(w_i)$. Then
$$
 Y_\theta\in\operatorname{Ran} T_\theta
 \quad\Longleftrightarrow\quad
 \sum_{|\gamma_i-\gamma_j|\le1}
 m_i m_j |J_i|^2
 \frac{g_i+g_j}{(g_i+g_j)^2+(\gamma_i-\gamma_j)^2}<\infty . \tag{5}
$$
This is a nonnegative sum over ordered pairs, including the diagonal. It permits arbitrarily close ordinates and all multiplicities.

The [original source](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/CCM/OriginalSincNativeSource.lean#L20-L42) is smooth and compactly supported. Integrating by parts to any fixed order gives $|J_i|\ll_N(1+|\gamma_i|)^{-N}$, and $J'$ is uniformly bounded in $|\Re w|\le1/2$. By the [unit-interval zero count](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/WeilEF/Effective.lean#L432-L448),
$$
 \sum_{j:\,|\gamma_j-\gamma_i|\le1}m_j\ll\log(3+|\gamma_i|),\qquad
 \sum_i m_i|J_i|\log(3+|\gamma_i|)<\infty .
$$
By the explicit formula in Section 3, $X_\theta$ differs from
$$
 -F(t)=-\sum_i m_i J_i e^{-g_i t+i\gamma_i t},\qquad t\ge0,
$$
by an $L^2$ function. Indeed the trivial-zero tail decays exponentially after $1+s_0$, and on the initial compact interval $X_\theta$ and $F$ are bounded. Equation (1) thus reduces exact range to $F\in L^2$.

For a finite set of indices $I$, let $F_I$ be its partial sum. For $h\ge0$, direct integration gives
$$
 \|e^{-ht}F_I\|_2^2
 =\Re\sum_{i,j\in I}
 \frac{m_i m_j J_i\overline{J_j}}{g_i+g_j+2h-i(\gamma_i-\gamma_j)}.
$$
The terms with $|\gamma_i-\gamma_j|>1$ cost $O(1)$ in absolute sum, uniformly in $I,h$, by summability of $m_i|J_i|$. In the remaining terms replace $\overline{J_j}$ by $\overline{J_i}$. The error is uniformly $O(1)$ in absolute sum since
$$
 |J_j-J_i|\ll |w_j-w_i|\le |g_i+g_j+2h-i(\gamma_i-\gamma_j)|
$$
and the preceding local count applies. After taking real parts the resulting expression is exactly the partial sum in (5) with $g_i+g_j$ replaced throughout by $g_i+g_j+2h$.

If (5) is finite, take $h=0$. The finite sums $F_I$ have uniformly bounded $L^2$ norms. Passing to an increasing exhaustion and using pointwise convergence and Fatou's lemma gives $F\in L^2$. Conversely, if $F\in L^2$, first fix $h>0$ and exhaust the indices. The damped partial sums converge in $L^2$ by absolute coefficient summability and the integrable squared majorant $e^{-2ht}(\sum_i m_i|J_i|)^2$. Hence the corresponding nonnegative pair sum is bounded by $\|F\|_2^2+O(1)$ uniformly in $h>0$. Fatou's lemma for the pair sum as $h\downarrow0$ proves necessity. This avoids any monotonicity assumption on the off-diagonal kernels.

In particular, exact range requires $\sum_i m_i^2|J_i|^2/g_i<\infty$ by the diagonal. A sufficient condition is $\sum_i m_i|J_i|^2\log(3+|\gamma_i|)/g_i<\infty$, since the kernel in (5) is at most $1/g_i$. Thus any polynomial lower bound on $g_i$ in terms of $1+|\gamma_i|$ suffices. No such general lower bound at an unknown interior supremum is asserted.

### Unconditional exact range at damping $1/2$

Here the relevant gaps are $r_i=1-\Re\rho_i$. A weak polynomial zero-free estimate suffices and follows directly from the Euler product. For $\sigma>1$ and real $y$,
$$
 1\le \zeta(\sigma)^3|\zeta(\sigma+iy)|^4 |\zeta(\sigma+2iy)|,
$$
because the logarithm is a sum over prime powers with the nonnegative factor $3+4\cos u+\cos(2u)=2(1+\cos u)^2$. For $1/2\le\Re s\le3/2$, $|\Im s|\ge2$, both $\zeta(s)$ and $\zeta'(s)$ are $O(1+|\Im s|)$ by differentiating
$$
 \zeta(s)=s/(s-1)-s\int_1^\infty \{u\}u^{-s-1}\,du .
$$
Take a zero with $\Re\rho_i\ge1/2$, $|\gamma_i|\ge2$, and put $\sigma=1+r_i$, $y=\gamma_i$. Integrate the derivative bound on the horizontal segment of length $2r_i$ starting at the zero. Since $\zeta(1+r_i)\le1+1/r_i$, the product inequality yields
$$
 1\ll r_i^{-3}\big(r_i(1+|\gamma_i|)\big)^4(1+|\gamma_i|),
 \qquad r_i\gg(1+|\gamma_i|)^{-5}.
$$
The other zeros satisfy this bound trivially after changing the constant. In the explicit formula for $X_{1/2}$ the nontrivial terms have moduli $m_i|J_i|e^{-r_i t}$. For any fixed $A>0$ the sum of $m_i|J_i|r_i^{-A}$ converges by rapid decay and the local count. Thus
$$
 |X_{1/2}(t)|\ll_A(1+t)^{-A},\qquad
 Y_{1/2}\in\operatorname{Ran}T_{1/2}
$$
unconditionally, even if $\theta=1/2$. This endpoint estimate does not extend by itself to every positive damping.
