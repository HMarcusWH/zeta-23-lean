# Why a one-sided test on individual derivatives suffices

**One-sided reduction.** This is a paper deduction from the spectral representation and truncation in [Orders §§1–2](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/jet/Orders.md). The new proof below uses no assumption about a largest off-line zero or minimum spacing. It does not derive the required one-sided bound on zeta.

## The claim

Take real $L\to\infty$, $K=\lfloor L/\log L\rfloor$, $g=(D^2-1/4)\sin^{2K}(\pi t/L)$ on $[0,L]$, extended by zero, and $u_j=W_L(D^j g,D^j g)$ for $0\le j\le K$. Write $\Delta=\sup_\rho|\Re\rho-1/2|$ for the nontrivial zeta zeros.

If $\Delta>0$, there is an integer $B(L)=L^{o(1)}$ such that **every consecutive block** of $B(L)$ indices in $[0,K]$ contains both a positive and a negative $u_j$ of magnitude $\exp((\Delta+o(1))L)$. All rate errors are uniform in the blocks.

Thus with $J=\lceil\sqrt L\rceil$, the following is sufficient for RH. For some fixed $\eta\in(0,1/2)$ and some fixed allowance $A(L)\ge1$ with $\log A(L)=o(L)$, find arbitrarily large $L$ for which
$$
 \#\{0\le j<J:u_j<-A(L)\}\le L^{1/2-\eta}.
$$
For example $L=n^2$, $A(L)=L^C$ with fixed $C>0$, and at most $\lfloor\sqrt n\rfloor$ failures suffice. Under RH all energies are nonnegative. Under failure, disjoint blocks give $\lfloor J/B(L)\rfloor=L^{1/2-o(1)}$ failures eventually, more than the permitted count.

## Proof

**1. Keep the significant frequencies.** Suppose $\Delta>0$. Use the truncation in Orders (3) and its notation. There are $N=L^{o(1)}$ representatives $p=\delta+i\gamma$ with $\delta\ge\Delta/2$, $\gamma>4$ and $|p|\le Y=L^{o(1)}$. Put $z_p=-p^2$, $c_p=m_pe^{pL}A(p)^2$ with $A(p)$ the rational transform factor in Orders §2, independent of the allowance above. Adjoin conjugates of all $(c_p,z_p)$ to obtain a list $\mathcal D$ of size $2N$. Uniformly for $0\le j\le K$,
$$
 u_j=2\sum_{\mathcal D} c_p z_p^j+O(e^{\beta_0-hL}),
 \qquad
 \beta_k=\max_{\mathcal D}\log|c_p z_p^k|=\Delta L+o(L),
$$
where $\beta_k\ge\beta_0$ and $hL\ge L/\sqrt{\log L}$. In particular $|u_j|\le e^{\Delta L+o(L)}$.

**2. A large absolute sample in any block.** For a starting index $k$ choose a maximizing site $*$ for $\beta_k$. Put $y_p=z_p/z_*$, $a_p=c_p z_p^k/(c_*z_*^k)$, and $H_l=\sum a_p y_p^l$. Among the $2N$ shells $L^{-m-1}\le|y-1|<L^{-m}$ for $2\le m\le2N+1$, one is empty because a site is at the center. For that $m$ form
$$
 P(X)=\prod_{|y_p-1|\ge L^{-m}}\frac{X-y_p}{1-y_p}=\sum_l b_l X^l .
$$
Here $\deg P\le2N-1$ and $\log\sum|b_l|=O((N+1)^2\log L)$. At every remaining site $P(y_p)=1+O(N/L)$. Reflected sites across the real axis from the maximizer cannot lie in the inner shell. Each $z_p$ has absolute argument $2\arcsin(\delta/|p|)\gg_\Delta Y^{-1}$ and below $\pi/6$. On the same side, $|p-p_*|\ll YL^{-3}$ follows by factoring the difference of the squares. Therefore $a_p=(m_p/m_*)(1+o(1))$ there. Indeed the exponential changes by $1+o(1)$, the power $y_p^k$ does too, and the logarithmic derivative of the rational transform factor is $O(K+1)$ along the short segment by the denominator bounds of Orders §2. Multiplicities are positive.

It follows that $\Re\sum_l b_l H_l\ge1/2$ eventually. For some $l\le2N-1$, $|H_l|\ge\exp(-L^{o(1)})$. As $|z_*|>1$, the original sum at $j=k+l$ has magnitude at least $e^{\beta_k-L^{o(1)}}$ after subtracting the discarded tail. This is the empty-shell argument of Orders §4 applied directly to the list including conjugates.

**3. Force the opposite sign.** For each conjugate pair write $z=R e^{\pm i\theta}$, $0<\theta<\pi/6$. Choose integers $m,n$ nearest to $2\pi/(3\theta),4\pi/(3\theta)$. The corresponding unit powers for the positive angle are $(-a,b)$ and $(-c,-d)$ in real coordinates. Rounding perturbs each angle by at most $\pi/12$, so $a,c\ge1/4$ and $b,d\ge1/2$. Let $D_0=ad+bc$. Then
$$
 D_0\ge1/4,\qquad 4D_0\ge b+d,\qquad
 q_p(X)=1+\frac{d}{D_0 R^m}X^m+\frac{b}{D_0 R^n}X^n .
$$
Both $z$ and $\bar z$ are roots by direct substitution. The coefficients are nonnegative, the coefficient sum is at most 5, and the degree is $O_\Delta(Y)$. The two inequalities for $D_0$ are the ones checked by the Encabulator. Substitute $a=1/4+x^2$, $c=1/4+y^2$, $b=1/2+r^2$, $d=1/2+s^2$. The remainders are
$$
 D_0-1/4=(x^2+y^2)/2+(s^2+r^2)/4+x^2s^2+y^2r^2,\quad
 4D_0-b-d=2(x^2+y^2)+4(x^2s^2+y^2r^2).
$$

Multiply one factor for each representative to get $q(X)=\sum q_i X^i$, with $q_0=1$, all $q_i\ge0$, degree $O_\Delta(NY)$ and $\sum q_i\le5^N$. Take $B(L)=2N+\deg q$. The large sample and all its forward shifts used below fit inside that block. Every retained term cancels, leaving
$$
 \left|\sum_i q_i u_{j+i}\right|\ll 5^N e^{\beta_0-hL}=o(|u_j|).
$$
Hence some forward sample has the opposite sign and magnitude at least $|u_j|/(2\cdot5^N)$ for large $L$. This proves the claim. The unknown sites enter only the proof by contradiction. No search for their positions is part of the one-sided test.

## Scope of the checks

[cone.py](cone.py) verifies the two real polynomial bounds in Step 3 with the pinned Encabulator and independently expands the identities in SymPy. This verification of two identities by itself never proves Steps 1–2 or the required upper on the actual negative energies. The proof and the analytic input in Orders should be independently reviewed before relying on the reduction.
