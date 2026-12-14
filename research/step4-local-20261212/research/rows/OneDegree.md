# One degree at the smallest admissible order of scale

This chapter joins the new arithmetic results. Sections 1–2 shorten the analytic reduction without any upper assumption on the geometric price. Sections 3–4 show exactly what the replacement arithmetic proofs buy **conditional on the retained lower inputs**. Section 5 measures dependencies separately.

## 1. A finite choice with no full-window search

Take the integer $z=z_0$ from FilteredJet §7 for any fixed $j\ge4$ and one eligible fixed prime $d$. In fact the following construction works for every sufficiently large integer $z$ with those parameters. Put $X=\log z$, $T=10^6X$, $n_*=1+\lfloor\log_2 z\rfloor$. Use the Rebase sphere set and dyadic and triadic ranks at the single point $x=z$. Set $A_z=\#\mathrm{tops}/\#\mathrm{thick}$, so $1\le A_z=z^{o(1)}$. In FixedWindow §3 one may take $b_d=.9$ here. The twisted real sites to the right of $.9$ are absent by eligibility, including the trivial character twisted by $(\cdot/d)$. The untwisted ones are excluded by [Platt, Theorem 7.1](https://arxiv.org/pdf/1305.3087#page=14) for the primitive nonprincipal characters of conductor dividing 18480, and by the alternating series for zeta. Thus at **$u_0=T$ itself** the signed mean of the second-scale difference has absolute value $\ll_d(1+A_z)e^{-T/10}$. By continuity some $u\in[T,T+W_d]$ has this bound. This uses the proof of (1) there with the smaller requested precision and actual coefficient.

We do not need $W_d$ or any zero list in the search. Take the grid of rational numbers

$$
 y=z^{10^6}(1+l/z^4),\qquad 0\le l\le(n_*-1)z^4,\qquad l\in\mathbf Z .
$$

It eventually covers the required log interval with mesh at most $z^{-4}$. At any point off the knots, the log derivative of either ramp is $e^{-v}\sum_{a\le e^v}\lambda(a)-1/\varphi(m)$, where $m$ is the relevant modulus. This is $O(1+v)$ even with the trivial estimate on $\Lambda$. The same Lipschitz bound holds across the knots by continuity. Minimize the absolute second-scale difference $|R_M(y)-A_z R_1(y)|$ on this grid using absolute evaluation error at most $z^{-4}$, breaking ties by the least index. Its actual value is $O_{d,j}(z^{-3})$.

This is a finite choice, without an efficiency claim. The centering constants in the prime errors can be approximated to any fixed requested accuracy. For a nonprincipal character of modulus $q$ the series for $L(1)$ and $L'(1)$ have tails $O(q\log(2N)/N)$ after $N$ terms by summation by parts. Enclose until the denominator excludes zero and the error in the ratio is small enough. The principal part uses the constant term of zeta at one, obtainable by harmonic sums, and finitely many Euler corrections. Exact field operations and interval refinements for elementary logs then give the grid evaluations. Eligibility is a hypothesis on the chosen prime, independent of this finite procedure.

## 2. Exactly the rounded weights in the source

Put $v_*=T+\log n_*+2$. Choose an integer $h$ with $v_*^6\le h\log 2\le v_*^6+2$, for example by taking the ceiling of a rational upper approximation to $v_*^6/\log2$ accurate within $1/2$. Let $N_1$ be the tower conductor and set

$$
 b_1=N_1 2^h,\qquad b=b_1,\qquad a_1=zb_1,\qquad
 b_2=N_1\left\lceil\frac{a_1}{N_1 y}\right\rceil,\qquad x_1=a_1/b_2 .
$$

Since $\log N_1=O(X)$ and $y\le n_*z^{10^6}$, we have $0\le\log y-\log x_1\le N_1 y/a_1=o(z^{-A})$ for every constant $A>0$. If the grid minimum is at its left boundary, rounding $b_2$ upward might break $\log x_1\ge T$. To cover this case, cap the displayed $b_2$ by $N_1\lfloor a_1/(N_1z^{10^6})\rfloor$. This number is positive eventually. After the cap the absolute log error is at most $2N_1 y/a_1$, $T\le\log x_1\le v_*$ and the second-scale bound persists. All three source roundings are now exact, because $a_1=zb$, $a_1/z=b_1$ and $a_1/x_1=b_2$ are multiples of $N_1$. With $\ell=\log b$,

$$
 \ell=(1+o(1))(10^6\log z)^6 .
$$

The scale requirements and the Rebase auxiliary-prime construction apply as in FixedWindow §4. In particular this achieves the smallest asymptotic leading coefficient allowed by $\ell\ge(\log x_1)^6\ge T^6$. The choice is a single degree. It does not impose these weights on all points of a common interval.

Write $P_z=m\,\mathrm{remainder}/(fa_1)$, with $m$ now the source dyadic parameter. Using the [exact M50 identity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean#L72-L98),

$$
 \frac{3840 A_z}{m} P_z
 = R_M(z)-R_M(x_1)+A_z R_1(x_1)
 = R_M(z)+O_{d,j}(z^{-3}). \tag{1}
$$

The factor $m/(3840 A_z)$ is $z^{1/2+o(1)}$. Substitution in FilteredJet (12) proves precisely its §7.3 equivalence for this new single degree. At each of an unbounded set of $j$, the required condition is one eligible fixed $d$ and $P_z\le z^{1/j+o(1)}$ at arbitrarily late prescribed searches. This is equivalent to RH for zeta alone. The comparison needs no separate all-height twist inequality, moving conductor, common degree interval, or Vinogradov–Korobov input for the second time. Equation (1) also makes clear why merely selecting the time cannot prove the price.

## 3. From arbitrary tagged rows to one short family

Keep the same admissible datum throughout. Write $D$ for row dimension, $C$ for column dimension, $H$ for main height, $\mathcal R=m\,\mathrm{remainder}$, $B=fa\ell^3$ for the source budget. By Rows (1), $D>0$. Use Coverage through §7, without its optional §8, and choose one set of tags $t$ with

$$
 |t|C\le(2\ell-.69)D,\qquad \dim \sum_{s\in t}\mathrm{ran}(F_s)\ge (1-2/b^2)D
$$

for the actual projected maps $F_s$. Use Transfer (1)–(2) with the literal hybrid scalar and its spanning set of integral ramified columns. Take a basis of the full selected span from the translated scaled images, and keep a preimage and tag of each vector. The rank $n$ may be greater than Transfer's specified prefix size. Its all-list statement applies unchanged, so

$$
 D-n\le 2D/b^2,\quad
 \delta=|t|C fa e^{-2\ell/5},\quad
 V=n(H-\mathcal R+100 B/\ell^{2/3}-2\log d).
$$

The first price is a valid simultaneous index. The second is an upper on log squared covolume in every required embedding by Gram–Hadamard, with a zero determinant allowed for an upper bound. These imply the weaker index, rank and ordinary fields in the literal exact short-family conclusion. Taking a smaller independent subset to meet the precise prefix size is optional. No appeal to the old short-family or enough-forms theorem enters this composition.

## 4. The hidden dependency and two height comparisons

At the pinned revision the [comparison forms with supplied positivity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S3/ComparisonFormsOfRowPos.lean) and [the long argument](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/S3/LongFormsOfRowPos.lean) expose the substitution point. If a kernel scalar $\kappa_\vartheta$ vanishes then the table integrals vanish on every good form. Separation makes the whole good space zero, contradicting Rows (1) and the transfer at the same lift. Use that positivity for every $j$ in the reciprocal product. Merely changing the final division by $D$ would leave the original positivity inside the comparison.

Here is a short bound using **only the coarser estimates at that interface**. It avoids dependence on the improved table normalization. Put $k=r+1-m$, $B_0=B/(mk)$, $U=\mathrm{dirCost}$, so $H=mkU$. Fix a single fit at all places. At each lift the determinant of the compressed Gram operator on its $D$-dimensional image has ordinary allowance $2DrB_0$ at the trivial twist, by the table norm and `norm_det_compressedGramOp_arch_le`. Its twisted valuation allowance is $Dr\gamma_p$ by `norm_det_compressedGramOp_padic_le`, with $\sum\gamma_p\le B_0$ on finite prime sets by the fit. Use the nonzero trivial determinant as clearing scalar. The determinant ratio therefore costs at most $3DrB_0$. The inverse Hecke-value allowance in `Rows/HeckeValueHeight` is $10mx^{999}+k(6B_0-U)$ per dimension. Multiplying the determinant identity by this inverse to power $D$ costs at most

$$
 D\big(3rB_0+10mx^{999}+k(6B_0-U)\big)
$$

per lift. Any level-norm power has local absolute value one by coprimality. Summing over the lifts costs $D((6+3r/k)B+10m^2x^{999}-H)$. This uses the same identities as the row-positive comparison before its enlargement to $\ell B$.

For the volume ratios $\mathfrak z$, the inverse square of the remaining constant costs $2m^2(5r)x^{999}$ before taking power $D$. For the forward calculation fix one spanning system from trace-period generation (Heights §2) and append $q=D-n$ of its projected generators to form a basis, chosen before any embeddings. Fix the same period family $c_0$ across those generators and write

$$
 \gamma_\iota=c_0(\theta_\iota)/c_0(1),\quad g=4m^2(5r)x^{999},
 \quad \beta=x^{99}+b^2 x_1^2,\quad K=\beta+g .
$$

At the trivial twist the appended vectors have squared norm at most $e^\beta$ at each conjugated metric. The squared volume of the full basis is bounded by $e^{V+q\beta}$ by orthogonal projection of these extra vectors. The conjugate of the original Gram determinant is a mixed exterior pairing, bounded by the geometric mean of the same bounds at the two conjugated metrics. The argument does not assume conjugation commutes with the field embedding.

At any embedding $\iota$ above $p$, clear the prefix by Transfer's matrices $U_j$ for $j=\iota$ and $j=\iota\circ\mathrm{conj}$, each with determinant norm at least $\exp(-e_p)$, $\sum e_p\le\delta$. Use $\mathrm{diag}(U_j,\gamma_\iota I_q)$ at **both** embeddings. Integral pairing at the fitted twist and the determinant identity then give

$$
 |\iota(\det G_{\theta_\iota})|\,|\iota(|\gamma_\iota|^2)|^q
 \le e^{2e_p},
$$

where $G$ is the Gram matrix of this one basis in the indicated lift. The common basis factor cancels between its two Gram determinants. Use the nonzero trivial determinant to clear the forward ratio. The trace-period inverse-square cost is at most $g$ per generator. Thus the height of the forward ratio is at most $V+2\delta+qK$, as in Heights (11). Since $K\le1.02 b^2 x_1^2$ and $q\le2D/b^2$, the last summand is at most $2.04D x_1^2\le Db$. The trace-period and pairing inputs remain. This derives the required inequality without invoking the old forward height theorem.

Multiply the squared reciprocal by the squared forward estimate with the **same fit**. The product is one, with nonzero volumes by injectivity. Nonnegativity of the height bound of one yields

$$
 D\left(H-(6+3r/k)B-m^2(10+5r)x^{999}\right)
 \le V+2\delta+Db. \tag{2}
$$

This does not use the historical long, star or principal upper as inputs. On expanding $V$ and dividing by $n$ the extra main-height term is $-(D-n)H/n$, bounded above by $2Dx^{99}/n$ using $|H|\le b^2x^{99}$. Since $r/k-1\le4x^{-9/2}$, $D/n\le1+4/b^2$, $B\ge xb\ell^3$, $x\ge\ell^{100}$ and $b\ge x^{10^{12}}$, the resulting bound is

$$
 \mathcal R\le (9+101/\ell^{2/3})B,\qquad
 P_z\le (9+101/\ell^{2/3})\ell^3. \tag{3}
$$

For example $m^2(10+5r)x^{999}\le100x^{1005}\le b$, $2\delta/D\le4\ell fa e^{-2\ell/5}$, and the sum of all errors after $9B+100B/\ell^{2/3}$ is below $B/\ell$ in the admissible range. The price in (3) is $O_d((\log z)^{18})$, sufficient for (1) for every fixed $j$ **if** the retained arithmetic premises are established.

For a sharper but longer comparison use the prior [Heights (10)–(11) and TableCost](../../advances/study/continuation/Heights.md) on the same basis. With $g=4m^2(5r)x^{999}$ and $K=x^{99}+b^2x_1^2+g$ their exact result is

$$
 n\mathcal R \le n(100B/\ell^{2/3}-2\log d)
 +D(4\cdot10^9 B/\ell^2+g/4)+2\delta+(D-n)(K-H).
$$

Here $K-H\le1.02 b^2x_1^2$ and $x_1^2\le b$, so $\mathcal R\le101 B/\ell^{2/3}$ and $P_z=O_d((\log z)^{14})$ at the new scale. The earlier alternative rational scale in Synthesis is separate. Its local inclusion cannot be inferred from Transfer's literal-scale proof.

Both estimates are conditional paper deductions. Among the retained results are the good-form transfer, the complementary orbital sum and restricted nonintegral second moment, the primitive Weil and period identities, the common fit including the Galois, Selmer and integral comparison inputs, and the lift-volume and pairing identities. These are substantial parts of the attributed Alpöge / Claude / Anthropic construction. No independent proof of those inputs, origin qualification, or Lean compilation follows from the numerical prices.
