# What short zeta data can force for the derivative tests

## 1. Scope and conclusions

The actual endpoint-flat test of [Orders §§1–2](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/jet/Orders.md) uses
$$
 K=\lfloor L/\log L\rfloor,\quad J=\lceil\sqrt L\rceil,\quad
 g=(D^2-1/4)\sin^{2K}(\pi x/L)\quad(0\le x\le L).
$$
Extend by zero, put $u_j=W(D^jg,D^jg)$ for $0\le j\le K$, and put $d_j=u_ju_{j+2}-u_{j+1}^2$ for $0\le j\le K-2$. We study exactly these vectors. A comparison spectrum can change their values by changing the continuation of the explicit formula beyond a short interval.

Here is a transition height specific to these tests. Define
$$
 A_L(w)=\frac{(w^2-1/4)(2K)!(\pi/L)^{2K}}
 {w\prod_{\ell=1}^K(w^2+(2\pi\ell/L)^2)},\qquad
 e^{L/2}|A_L(1/2+i\tau_L)|^2=1,\qquad \tau_L>4.
$$
This defines a unique height for all large $L$. In particular
$$
 \tau_L\sim \frac{2\pi}{e}\frac{L^{1/8}}{\log L}. \tag{1}
$$

**Upper bound from a verified band.** For any fixed $a>1$, if all sites through
$$
 T_a(L)=\tau_L\exp\left(\frac{aJ\log\tau_L}{2K}\right)              \tag{2}
$$
are on the line, then $u_j=o(1)$ for $0\le j\le J+2$ and $d_j=o(1)$ for $0\le j\le J$. This holds for zeta and uniformly over the comparison class in Section 2. In particular for any fixed $\epsilon>0$ the height $(1+\epsilon)\tau_L$ suffices for all large $L$.

**Limitation.** Fix $0<\varepsilon<1$ and a large reference aperture $L_0$. Set $T=T_a(L_0)$ with fixed $a<0$. Assume the actual zeta sites through $T$ are on the line. There exists **one** positive weighted discrete comparison spectrum with all of the following properties simultaneously.

* It has the usual symmetries, the weighted Riemann–von Mangoldt count with uniform $O(\log(2+Y))$ error at height $Y$, and no off-line site through $T$. It agrees with the actual divisor including multiplicities through $c_\varepsilon T/\log\log T$ for some $c_\varepsilon>0$.
* It equals the actual explicit formula as a distribution on $|x|<2\log\log T-\varepsilon$, retaining the actual prime-power jumps there. Its form is positive definite on nonzero smooth tests of support length at most $2\log\log T-\varepsilon$.
* It has just **two off-line quartets**, each of weight one. For **every** $L\ge L_0$ all $d_j<-1$. For any fixed $C\ge0$, the fraction of $0\le j<J$ with $u_j<-L^C$ is $1/2+o(1)$, uniformly as $L_0\to\infty$. The same fraction of indices satisfies $u_j>L^C$.

One can also take $T=(1-\epsilon)\tau_{L_0}$ for fixed $0<\epsilon<1$. The refined transition in (2) describes how the first $J$ orders become affected. At $T=T_a(L_0)$ with $0\le a<1$, the comparison at $L_0$ has fraction $(1-a)/2+o(1)$ below $-1$ among those orders. We give variants with a wider zero-free region and with one quartet in Section 6.

These are implications at **one finite verification height**. The comparison may depend on $L_0$. No unbounded sequence of verified heights is assumed. The real-axis weights in the extension need not be integers. Neither the global Euler product nor the explicit formula at all support lengths is imposed on the comparison. The construction therefore supplies no counterexample for zeta. It isolates a limitation of arguments using the listed short data alone.

## 2. Uniform height estimates

Use centered coordinates $w=\delta+it$ and $F_f(w)=\int f(x)e^{-wx}\,dx$. The comparison class consists of locally finite spectra invariant under conjugation and negation with positive weights $m_w$ constant on each orbit, $|\delta|<1/2$, $|t|>4$ and weighted unit-interval counts $O(\log(2+|t|))$ with a common constant. A site is on the line if $\delta=0$. The usual low-zero verification and Riemann–von Mangoldt give these assumptions for zeta. Use the paired form $W(f,f)=\sum_w m_w F_f(w)\overline{F_f(-\bar w)}$. For these real tests the second factor is $F_f(-w)$. The transform and derivative computation of Orders gives
$$
 F_{D^jg}(w)=w^j(1-e^{-wL})A_L(w).
$$
Indeed $g$ vanishes to order $2K-2$ at both ends, and the denominator of $A_L$ comes from combining the simple fractions of the finite Fourier series. Thus for an off-line quartet represented by $p=\delta+it$, $\delta,t>0$, the contribution is
$$
 4m_p\Re\big((e^{pL}+e^{-pL}-2)A_L(p)^2 z^j\big),\qquad z=-p^2. \tag{3}
$$
The sum of the line terms and all the $e^{-pL}-2$ corrections is $O(\exp(-cK\log\log L))$ for some absolute $c>0$, uniformly for $0\le j\le K$. In fact each quadratic denominator is at least $|w|^2/2$ at large $L$, giving
$$
 |A_L(w)|\le 2 |w|^{1-2K}\big(8\pi^2 K^2/L^2\big)^K.
$$
After multiplication by $|w|^{2j}$ in the squared estimate, the remaining power is at most $|w|^{-2}$ and is summable against the weighted count.

For $0\le\delta\le1/2$, $t\ge4$ define
$$
 B_j(L,\delta,t)=\delta L+2\log|A_L(\delta+it)|+2j\log|\delta+it|.
$$
Uniformly for $0\le j\le K$, writing $x=\log L$ and $p=\delta+it$,
$$
 \partial_\delta B_j=L+O(K/t^2),\qquad
 \partial_{\log t} B_j=-(4K-2j-2)\frac{t^2}{|p|^2}
                      +O((1+K/x^2)/t^2).                        \tag{4}
$$
To check the errors, split off $(2-4K+2j)\log|p|$ from the logarithm of the rational part. The remaining variable terms are $2\log|1-1/(4p^2)|$ and $-2\sum_{\ell}\log|1+(2\pi\ell/L)^2/p^2|$. Differentiating costs $O((1+K/x^2)/t^2)$ even for the logarithmic height derivative. Consequently $B_j$ increases in displacement and has logarithmic height derivative at most $-K$ throughout this range for large $L$.

In particular $B_0(L,1/2,t)$ decreases from a positive value at $t=4$ to $-\infty$, proving uniqueness. For the precise scale put $k=L/x$. Uniformly for $4\le t\le L$,
$$
 \frac{B_0(L,\delta,t)}{k}
 =\delta x +4\log\frac{2\pi}{e x |p|}+R(x,p)+O(x/k),\quad
 R(x,p)=-2\int_0^1\log|1+(2\pi v/(xp))^2|\,dv .                  \tag{5}
$$
This is Stirling's formula and a Riemann sum. The logarithm in the integral and its $v$ derivative are $O((xt)^{-2})$. The mesh is $1/k$ with at most one incomplete final cell. Replacing $K$ by $k$ in the factorial main term and the power of $|p|$ costs $O(x)$ before division by $k$. Also $\partial_x R=O(x^{-3}t^{-2})$ for fixed $p$. At $t=L$ the expression is negative for $\delta=1/2$. Solving inside this range gives (1). For higher precision, put $r_0=(2\pi/e)L^{1/8}/x$. Then
$$
 \sqrt{\tau_L^2+1/4}=r_0\big(1+(e^2/6+o(1))L^{-1/4}\big).
$$
Indeed the correction to the logarithm of this radius is $R/4+O(x/k)$. The leading term of $R$ at $p=1/2+i\tau_L$ is $2(2\pi)^2/(3x^2\tau_L^2)$. The radius and the ordinate must be distinguished at this precision.

For $T=T_a(L)$, (4) integrated from $\tau_L$ to $T$ gives
$$
 B_j(L,1/2,T)=2(j-aJ)\log\tau_L+o(J\log\tau_L)
 \qquad(0\le j\le J+2).                                       \tag{6}
$$
Indeed $J=o(K)$, $\log(T/\tau_L)=o(1)$, and the leading derivative for $B_0$ is $-(4+o(1))K$ there. All right sites at heights $t>T$ have amplitude at most $\exp(B_j(L,1/2,T))(T/t)^K$, before multiplicity. The sum of the last factors with multiplicity is $O(T^2)$ by the inverse-square mass. This polynomial allowance is negligible in (6). In particular all $u_j=o(1)$ uniformly for $0\le j\le\min(J+2,(a-\eta)J)$ and fixed $\eta>0$. This proves the claimed upper for $a>1$ and the low-order side of the transition for $0<a<1$.

## 3. Inserting a pair of quartets without changing short data

Here we apply the real extension construction of [Barrier §§3–5](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/boot/Barrier.md). We verify the packet conditions since its nonreal sites are different here.

Write $S=2\log\log T$ and $r=S-\varepsilon$. For any $1/4\le\delta<1/2$ and $t\in(T,3T]$ insert the quartets with representatives
$$
 p_1=\delta+it,\qquad p_2=\delta+i(t+\pi/S).
$$
Their physical kernel on differences $v$ is
$$
 8\cos((t+\pi/(2S))v)\cos(\pi v/(2S))\cosh(\delta v).
$$
For $|v|\le S$ the middle cosine is bounded by $\pi(S-|v|)/(2S)$. The integral of the absolute kernel on this interval is therefore $O(e^{\delta S}/S)=O(\log T/S)=o(\log T)$, uniformly even as $\delta$ approaches $1/2$. This supplies the essential small packet bound for the actual short-support construction. Each quartet alone at displacement extremely close to $1/2$ could cost order $\log T$ by absolute values.

For clarity, the following are the remaining dependencies of that construction.

* In the notation of Barrier §3 the comparison multiplier $\Phi$ uses step $1.6/T$, power parameter $p=\lfloor\varepsilon T/32\rfloor$ and truncation $n=p-\lceil(\log T)^2\rceil$. Its enlarged support has length $b=r+4p(1.6/T)\le S-\varepsilon/2$. For both new quartets $|1-\Phi(z)|\ll e^{-c(\log T)^2}(T/|\Re z|)^2$ in the Fourier coordinate $z=w/i$, since their heights exceed $T$. Each has weight one. Thus the comparison with the filtered form and with the filtered first derivative has the same negligible error as in Barrier. The strip transform bound costs only $b e^{b/2}$ in a squared product. The packet norm on the enlarged support is $o(\log T)$ by the integral just proved, for the derivative as well as the original test.
* The unchanged actual list through $T$ is used in the proof of the residual inequalities there. They apply after subtracting the packet and the actual atoms through $H=\alpha(2n+2)/b\asymp_\varepsilon T/\log\log T$, where $\alpha>0$ is sufficiently small and fixed. More explicitly the positive gamma main coefficient is $1-o(1)$ in units of $\log T$, the prime norm costs at most $e^{-\varepsilon/4}+o(1)$, and the derivative-minus-$H^2$ comparison leaves margin $(1-\alpha^2)-e^{-\varepsilon/4}(1+\alpha^2)>0$. Both margins absorb the packet cost.
* Barrier §4 uses these inequalities to extend the residual to a positive discrete real-frequency measure outside $(-H,H)$ by a self-adjoint extension of $i\partial_x$ with compact resolvent. Symmetrize it and add back the actual atoms through $H$. This retains the actual divisor through $H/2$, with no further off-line sites. In the counting argument of §5 our packet has only eight sites, so its weighted unit counts are uniformly bounded. That argument preserves the asserted Riemann–von Mangoldt error and turns the quadratic identity into distributional agreement on $(-r,r)$. For the positivity assertion use equality with the actual short-support form and the [short-interval theorem, Filter §§8–9](https://github.com/HMarcusWH/zeta-23-lean/blob/fbd709b59a68254afde03470072449ed5ec35063/research/step4-local-20261212/encabulator/filter/Filter.md) under the given verification. This avoids inferring positivity from the residual alone after adding back a possibly indefinite packet.

In particular the real part of this spectrum has no sites at height at most four, and has uniformly bounded inverse-square mass. Thus the estimates in Section 2 apply to this extension. The assumption of finite verification is used here alone in constructing the altered spectrum. The ordinary upper bound of Section 2 applies to every spectrum in the class with the stated verified band.

## 4. A single dominant rotating pair in the derivative sequence

Fix a large $L_0$ and use $T=T_a(L_0)$, $t=T+L_0^{-2}$ and $\delta=1/2-L_0^{-1}$ in Section 3. For $L\ge L_0$ write
$$
 c=e^{p_1 L}A_L(p_1)^2,\qquad z=-p_1^2=R e^{-i\theta},\quad
 R=|p_1|^2,\quad \theta=2\arctan(\delta/t)\asymp 1/T .
$$
The earlier function $R(x,p)$ always has its arguments displayed. The ratio of the second growing amplitude to the first is at most
$$
 \exp\big(-K\log(1+\pi/(St))\big)\le \exp(-c_1 K/(ST))           \tag{7}
$$
by (4) for all $0\le j\le K$, for an absolute $c_1>0$. The cancellation of their kernel at short support therefore causes no comparable cancellation in the long derivative tests.

For the next computation let $I$ be any consecutive set of indices in $[0,K]$ on which
$$
 \min_{j\in I} B_j(L,\delta,t)\ge M_L,\qquad
 M_L/\log T\longrightarrow\infty
$$
as $L_0\to\infty$. By (3), (7) and the residual bound, uniformly on $I$,
$$
 u_j=4|c|R^j\left(\cos(\arg c-j\theta)+O(\epsilon_L)\right),
 \quad
 \epsilon_L\ll e^{-c_1 K/(ST)}+e^{-M_L}=o(\sin^2\theta).
$$
For every triple $j,j+1,j+2$ in $I$, the exact identity
$\cos v\cos(v-2\theta)-\cos^2(v-\theta)=-\sin^2\theta$ yields
$$
 d_j=-(16+o(1))|c|^2 R^{2j+2}\sin^2\theta.                    \tag{8}
$$
All these determinants are below $-1$. There is no exceptional phase.

For any $0<q<1/2$, the fraction of $j\in I$ with $\cos(\arg c-j\theta)<-q$ is
$$
 \frac{\arccos q}{\pi}+O\left(\theta+\frac{1}{|I|\theta}\right). \tag{9}
$$
Compare the equally spaced points on each full turn with the length of the permitted arc. This costs $O(1)$ points per turn and at most one turn at each end. The same estimate holds for the positive arc, uniformly in the initial phase. No irrationality assumption is needed.

## 5. The transition and all later apertures

At $L=L_0$, the displacement and height perturbations used in Section 4 change (6) by $O(1)$ by (4). For $0\le a<1$ and fixed $\eta>0$ with $a+\eta<1$, all $j\ge (a+\eta)J$ through $K$ have $B_j\ge\eta J\log\tau_L$ for large $L_0$, by monotonicity in $j$. For $j<J$, this gives a block of length $(1-a-\eta)J+O(1)$ for (9). Take $q=1/\log T$. The magnitudes on both arcs exceed one, and $T=o(J)$. The preceding low-order bound through $(a-\eta)J$ leaves at most $2\eta J+O(1)$ undecided indices outside this block. Sending $\eta$ to zero gives the stated fraction $(1-a)/2+o(1)$. The same argument gives the positive fraction. At $a=0$ simply omit the low-order bound. In fact (8) holds on all triples starting at $j\ge(a+\eta)J$.

For $a<0$ one may keep the **same comparison spectrum** for the whole subsequent continuum of apertures. To see the required uniform lower bound, write $x_0=\log L_0$, $k_0=L_0/x_0$ and $J_0=\lceil\sqrt{L_0}\rceil$. The right side in (5) without its error term is an increasing function of $x$ for $x\ge x_0$ at the fixed $p_1$. Its derivative is $\delta-4/x+O(x^{-3}t^{-2})>0$. At $L_0$ its value is
$$
 (2|a|+o(1))\,J_0\log\tau_{L_0}/k_0
$$
by (6). The $O(x/k)$ error in (5) is uniformly negligible relative to this, since $x^2 e^{-x}$ decreases for $x>2$. Thus
$$
 B_j(L,\delta,t)\ge B_0(L,\delta,t)
 \ge |a|\,k\,J_0\log\tau_{L_0}/k_0
$$
for all $L\ge L_0$. This lower bound divided by $\log L$ tends uniformly to infinity. For $T=(1-\epsilon)\tau_{L_0}$ the initial main term in (5) instead tends to $-4\log(1-\epsilon)>0$, which also suffices. Apply (8) to the entire sequence and (9) with $q=1/\log T$ to the first $J$ indices. These estimates prove all the claims of Section 1. In particular even the relaxed allowance of $L^{1/2-\eta}$ negative orders in the first $J$ fails for every fixed $\eta>0$ at every later aperture in this comparison.

## 6. Other packet choices and the arithmetic information left out

**One quartet.** For $0<\epsilon<1/8$, take $T=L_0^{1/8-\epsilon}$ and a single quartet at $t=2T$, $\delta=1/2-2\epsilon$. Its kernel has absolute integral $O_\epsilon(e^{\delta S})=O_\epsilon((\log T)^{1-4\epsilon})=o(\log T)$ on $[-S,S]$. Section 3 applies unchanged. At $L_0$ the leading expression in (5) is $2\epsilon\log L_0-4\log\log L_0+O(1)$, giving $B_0(L_0,\delta,t)=(2\epsilon+o(1))L_0$. Its monotonicity argument and (8)–(9), now without the second amplitude, give the same determinant and sign failures for every $L\ge L_0$. Here the minimum growing amplitude exceeds $e^{c_\epsilon L}$ uniformly for some $c_\epsilon>0$. Indeed
$$
 \frac{B_0(L,\delta,t)}{L}
 =\delta-\frac4x\log\frac{e x|p_1|}{2\pi}+o(1)
$$
uniformly, and the subtracted term decreases with $x\ge x_0$. This version defeats any prescribed subexponential allowance $A(L)$ with $\log A(L)=o(L)$.

**A wider zero-free region.** The extreme displacement used to locate the sharp height transition in (2) is deliberately close to the edge of the strip. To avoid depending on that feature, set
$$
 T=\frac{L_0^{1/8}}{\log L_0} e^{-\sqrt{\log L_0}},\qquad
 \delta=1/2-1/\sqrt{\log T}
$$
and take the same two quartets as before. At $L_0$ the main expression in (5) is $(4-\sqrt8+o(1))\sqrt{\log L_0}$. This again gives all later determinant failures and the half fraction for every fixed polynomial allowance. Both quartets lie at distance at least $1/\sqrt{\log |\Im\rho|}$ from the outer edges of the critical strip. Since there are only two quartets, the class also meets ordinary power upper bounds on the number of sites with displacement above any fixed positive threshold. These strengthened constraints still do not restore the full zeta arithmetic.

The relevant difference between short and full data can be seen directly in the physical pairing. After pole cancellation the prime translations extend to $\log m\le L$, weighted by the autocorrelation of $D^jg$. Agreement through $r=2\log\log T-\varepsilon$ covers $m<e^r$ only. The estimates here preserve this exact short distribution while changing the longer-range correlations. A proof for zeta using the latter information is still needed.

## 7. Exact finite check

Run `python3 -IB check_quartets.py`. The [recorded output](checked.txt) uses $L=256\pi$, $K=120$, $\delta=3/8$ and $t=5,11/2$. The cutoff is checked by rational Machin and exponential series bounds. Since $e^{itL}=1$ for both sites, $e^{pL}+e^{-pL}-2$ is the same positive factor for both. Removing this factor, the factor 4 and the common positive $((2K)!(\pi/L)^{2K})^2$ leaves a rational real-part sum. The program uses exact Gaussian rational arithmetic, testing the relative amplitude and the normalized version of (8) at every order. It finds 58 negative orders, 63 positive ones, and all 119 normalized determinants below $-\sin^2\theta/2$ after dividing by the squared primary amplitude and the order powers. The toy check does not construct an extension of the short data, verify any zeta zero or establish an absolute $-1$ bound.
