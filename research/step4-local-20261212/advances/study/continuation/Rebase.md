# A smaller admissible scale and an obstruction to dense thick sets

The estimate at a second time and the cost of constructing the first datum have different roles. We construct the actual [Data structure](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/AdmissibleData.lean#L30-L55) with logarithmic geometric scale $\ell$ only a power of $\log x$. The thick-place ratio will be subpower in $x$ but necessarily larger than every fixed power of $\log x$. The construction separates two constraints that were coupled in the original [DataExist](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/DataExist.lean#L54-L110). The sphere construction, tower and class-group device there are credited to the retained Alpöge / Claude / Anthropic source. Here the dimension grows, and the prime estimate is uniform over a larger range than a fixed power of the logarithmic scale.

## 1. Statement

Fix the parameters $P=(N_0,d)$ of [Different.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Data/Different.lean). Write $X=\log x$, $T=10^6X$. For all sufficiently large $x$, take **any**
$$
 T^{12}\le\ell\le x^{1/100}.
$$
There exists a datum with $\log b=\ell$, $\log x_1=T^2$ and
$$
 A_x=\frac{\mathrm{towerDeg}(s)}{\#\mathrm{thick}}
 \le \exp\!\left((2\sqrt{22}+o(1))\sqrt{X\log X}\right). \tag{1}
$$
The thick set can be chosen before $\ell$ throughout this range. All $u\in[T,T^2]$ are valid rebases with this same ratio. Conversely every such datum with a nonempty thick set satisfies, for some constant $c>0$,
$$
 A_x\ge \exp(c X^{1/9}). \tag{2}
$$
Thus the extra condition $A_x\le\ell$ of the fixed-power receiver is **not** included at $\ell=T^{12}$. It is available for $\ell=x^\epsilon$ with any fixed $0<\epsilon<1/100$, or for $\ell=\exp(C\sqrt{X\log X})$ with any $C>2\sqrt{22}$. All statements in this chapter are independent of the height, coverage and remainder bounds.

## 2. Uniform prime windows and auxiliary norm

Choose $m=2^h$ and $r=3^j$ by rounding $\sqrt x,x^5$ up to these powers. Put $s=22h$, so $s\le32X$ eventually and $s\log 2=11X+O(1)$. Write
$$
 c_s=\lfloor\log_3 s\rfloor+5,\quad
 M=N_0 3^{c_s},\quad N_1=M2^s,\quad q=(N_0d)^{2(s+6)}.
$$
Then $N_1d\mid q$ and $\log q=O_P(X)$. All five scale inequalities follow from the range for $\ell$, since $P$ is fixed, $6\log(T^2)\le\log\ell$ and $10^6 T^2\le\ell$ eventually. They persist after replacing $T^2$ by $u\in[T,T^2]$.

We show that for every $U\ge10\ell$ there is a prime $p\equiv1\bmod q$ with $\log p\in(U,U+\log 2)$. Here the modulus varies. A fixed-modulus estimate with an unspecified threshold would not justify this step.

Choose a fixed smooth nonnegative function $\omega$ supported in $(1,2)$ of integral 1. Use the classical smoothed character estimate as in [analytic number theory lectures, Theorem 30.1.1 and Proposition 33.1.1](https://bpb-us-w2.wpmucdn.com/faculty.umaine.edu/dist/1/19/files/2022/08/analyticnumbertheory.pdf#page=85). For $z=e^U$ the conductor of each primitive inducing character is $\le q\le\exp(\sqrt{\log z}/2)$. For nonprincipal characters it gives a bound $O_\omega(z e^{-c_1\sqrt U})$ for $\sum_n\Lambda(n)\omega(n/z)\chi(n)$ after separating any exceptional term $-\widehat\omega(\beta)z^\beta$ with Mellin transform $\widehat\omega$. For clarity, this estimate follows by splitting the smoothed explicit formula at height $e^{\sqrt U}$. Below this height the classical zero-free region gives $\Re\rho\le1-c_2/\sqrt U$ apart from the real exception. The sum of Mellin weights is $O_\omega(1+\log q)$ by the unit-interval zero count and rapid decay. Above the split the same count and arbitrarily high decay give $O_\omega(z(1+\log q+\sqrt U)e^{-2\sqrt U})$. The gamma and trivial terms are smaller. Inducing to $q$ costs at most $O_\omega(U\log q)$ by summing powers of divisors of $q$.

All primitive real characters arising here belong to a **fixed finite set**. At odd prime powers a homomorphism to signs kills the principal-unit subgroup of odd order, and at 2 it kills units congruent to 1 modulo 8, which are squares. All their conductors thus divide $8\prod_{p\mid N_0d,\ p>2}p$. Nonvanishing at 1 and finiteness give a common positive gap to any exceptional zero. The exceptional terms are therefore absorbed by the displayed error eventually. For the principal character the ordinary smoothed prime number theorem gives the main term $z$ with the same type of error. Character orthogonality now gives
$$
 \sum_{n\equiv1\bmod q}\Lambda(n)\omega(n/z)
 =\frac z{\varphi(q)}+O_{\omega,P}(z e^{-c_3\sqrt U}).
$$
The error is $o(z/\varphi(q))$ uniformly since $\log q=O_P(X)=o(\sqrt U)$. Proper powers cost at most $O_\omega(\sqrt z\, U^2)$ even before imposing the congruence. This proves the claimed window, hence the required test for every $U\in[100\ell,2^s]$.

Let $H_K$ be the class number of $\mathbb Q(\sqrt{-d})$. Use $U_i=10\ell+2i$, $0\le i\le H_K$, to obtain distinct auxiliary primes in $[b^{10},b^{11}]$. They split by the congruence, so write $(p_i)=I_iJ_i$ with prime factors of norm $p_i$. Two $I_i,I_j$ have the same class. Then $I_iJ_j$ is principal with an integral generator $\pi_G$ satisfying $\pi_G\overline{\pi_G}=p_i p_j$. This supplies the two ordered level auxiliaries and the precise norm, independently of the rebase.

## 3. Thick places with a growing sphere dimension

Use the source identification of infinite places with $(\mathbb Z/N_1)^\times$. Put $h_0=v_2(N_0)\ge4$. For large $s$, $1+M$ has order $Q=2^{s-h_0}$ modulo $2^s$. Indeed $v_2((1+M)^{2^j}-1)=h_0+j$ by successive squaring and multiplication of the exponent by an odd number leaves this unchanged. Use places represented by $-(1+M)^e$. They have the prescribed reduction $-1$ modulo every required divisor of $M$. The class of a quotient modulo $2^s$ is measured exactly by the exponent difference modulo $Q$.

Take $L=324s$, $W=\log Q$, and choose an integer $n$ nearest to $\sqrt{2W/\log L}$. Put
$$
 B_1=\left\lfloor Q^{1/n}/L\right\rfloor,\quad B_2=L B_1 .
$$
For all large $s$, $B_1\ge2$ and $B_2^n\le Q$. Among vectors with $n$ coordinates in $\{0,\ldots,B_1-1\}$, take one squared-radius class of size at least $B_1^n/(nB_1^2)$. Encode each vector $v$ by $e(v)=\sum_{j=0}^{n-1}v_jB_2^j$. The exponents are distinct modulo $Q$. For $0<i<j\le L$ a forbidden equation would give
$$
 j e(v)\equiv (j-i)e(w)+i e(u)\pmod Q .
$$
Both sides are nonnegative and strictly smaller than $B_2^n$ because the digits on either side are at most $L(B_1-1)<B_2$. Hence equality holds in each coordinate. On a common sphere $v=(1-i/j)w+(i/j)u$ forces equality of the three vectors by strict convexity. This is the required three-term implication.

Since $3^{c_s}=O(s)$, the cost is
$$
 \log A_x\le n\log L+\frac{2W}{n}+O(\log s+\log n)+o(1)
 =(2\sqrt{22}+o(1))\sqrt{X\log X}.
$$
In the first inequality $n\log B_1=W-n\log L+o(1)$ because $nL e^{-W/n}\to0$. This proves (1).

## 4. A converse for every admissible thick set

By the congruence modulo $M$, any thick set is contained in the coset of $-1$ inside the group of places mapping to 1 modulo $M$. This kernel has $2^s$ elements. Its image modulo $2^s$ is the cyclic group generated by $1+M$ of order $Q$ from §3, and each fiber has size $2^{h_0}$. These assertions follow by counting the lifts $1+Mj$ modulo $M2^s$ and observing that $1+M$ already has order $Q$ after projection. Represent the image of the thick set after removing the minus sign by a subset of $\{0,\ldots,Q-1\}$ in the exponent coordinate. A nontrivial ordinary integer three-term progression would violate the source condition at $i=1,j=2$, using the middle exponent in the doubled position and the endpoints in the other two. Thus its size is at most $Q\exp(-c_4(\log Q)^{1/9})$ by [Kelley and Meka](https://arxiv.org/abs/2302.05537), with the [Bloom–Sisask improvement](https://arxiv.org/abs/2309.02353). Even taking every fiber gives
$$
 \#\mathrm{thick}\le 2^s e^{-c_4(\log Q)^{1/9}}.
$$
As $\mathrm{towerDeg}(s)=3^{c_s}2^s$ and $\log Q=11X+O_P(1)$, this proves (2). The bound concerns the positive tower factor in a particular arithmetic estimate. It is not a lower bound for the signed prime discrepancy, which may have further cancellation.

## 5. Exact discrete optimization

For the fixed $s$ above, let $R_L(Q)$ be the largest size of a subset of $\mathbb Z/Q$ for which
$$
 j(v-w)=i(u-w)\ \Longrightarrow\ v=w
 \quad(0<i<j\le L)
$$
for all triples in the subset, including repeats. This is stronger than excluding ordinary progressions. Projection and then taking the **full preimage** of an optimal set in the $-1\bmod M$ coset shows
$$
 \max\#\mathrm{thick}=2^{h_0}R_L(Q),\qquad
 \min A_x=3^{c_s}Q/R_L(Q).
$$
Indeed the implication in the source is tested entirely after projection. Every preimage satisfies the other congruences, and the remaining datum fields do not involve the thick set. This also multiplies the construction in §3 by $2^{h_0}$ if desired, without changing its leading logarithmic cost.
