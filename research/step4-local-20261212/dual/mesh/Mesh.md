# Stages B and C. Dual linear programs for the causal step grid

**Decision.** The large residual penalty forces the complete inverse on every tested grid. Removing even one observation loses the target on all 60 reduced instances. The resulting mesh bounds cannot be used directly on the continuous pairing. At $L=49/4$, $j=0$ and five cells both full optima, including their input allowances, are below $-0.06$. The [Stage A enclosure](../source/Source.md) of the actual doubled pairing is above $-0.001$. This discrepancy persists in sign at 48 cells. Any proof using these finite solves still needs quantitative control of the projection error.

## 1. Scope and measurements

We used $K=4$, $f_j=D^j(D^2-1/4)\sin^8(\pi x/L)$ on $[0,L]$, $j=0,\ldots,4$, without normalization. The main length is $49/4$. The second length $9$ uses the same rules without refitting. Let $\Pi$ project onto the $m$ normalized indicators of equal cells. We identify the range with Euclidean space and distinguish the exact projected data by tildes,
$$
 \widetilde A=\Pi U\Pi,\qquad \widetilde C=\Pi B\Pi,\qquad
 \widetilde q=\Pi f_j,\qquad B=[X,U],\quad X f(x)=x f(x).
$$
Here $C$ denotes a compressed commutator. Stage A uses the letter for the different operator $BU^{-1}$. There are two target rows,
$$
 \widetilde b_{\rm step}=\widetilde C^T\widetilde q,\qquad
 \widetilde b_{\rm direct}=\Pi B^* f_j.
$$
Both experiments bound $2\widetilde b^T\widetilde A^{-1}\widetilde q$. The direct row retains the within-cell probe variation in $B^* f_j$. The solution being tested still uses a finite inverse.

The [results](records/results.csv) have 360 rows. The [summary](records/summary.json) records the replay counts and hashes. The table shows selected finite upper bounds, rounded for reading. The last two columns use the direct row. The reduced experiment deletes observation $\lfloor m/2\rfloor$ with zero-based indexing. The short recurrence keeps only the diagonal and first subdiagonal in the solve and measures the residual against the full matrix.

| $L$ | $m$ | $j$ | Full step | Full direct | Reduced direct | Short direct |
|---:|---:|---:|---:|---:|---:|---:|
| 12.25 | 5 | 0 | −0.065668 | −0.105769 | $1.4081\cdot10^9$ | $3.7262\cdot10^8$ |
| 12.25 | 6 | 0 | 0.132972 | 0.122304 | $3.9799\cdot10^9$ | $2.4315\cdot10^9$ |
| 12.25 | 6 | 4 | 0.000320 | 0.000542 | $1.3200\cdot10^{11}$ | $4.5245\cdot10^{10}$ |
| 12.25 | 12 | 0 | 0.051037 | 0.021047 | $1.9466\cdot10^9$ | $1.2871\cdot10^{10}$ |
| 12.25 | 24 | 0 | 0.010664 | 0.000441 | $7.2062\cdot10^8$ | $4.1370\cdot10^{10}$ |
| 12.25 | 48 | 0 | −0.003166 | −0.001261 | $1.7584\cdot10^8$ | $7.9938\cdot10^{10}$ |
| 12.25 | 48 | 4 | −5.331014 | −5.336985 | $1.4197\cdot10^{11}$ | $7.3905\cdot10^{11}$ |
| 9 | 6 | 0 | −0.246282 | −0.340584 | $7.9131\cdot10^7$ | $3.1582\cdot10^7$ |

Portable LP proofs cover the full and reduced problems at $m=3,4,5,6$ on the main length and $m=4,6$ on the other length. The 24-variable cap of the pinned verifier restricts a full signed split to $m\le6$. For $m=12,24,48$ the script evaluates rational recurrences and their costs. The short rule and all larger-grid reduced costs are feasible trials, with no verifier optimality claim. Section 3 proves the full optimum directly on every tested mesh. The CSV column `lp` marks the portable proofs. Decimal columns are for inspection. All guards run before rounding or on the exact quantities.

## 2. Source without discretizing a product

Write $s$ for delay. With $S=\sum n^{-1/2}R_{\log n}$ and $K_-$ causal convolution by $e^{-s/2}$, $U=(I-K_-)S$ is convolution with the signed measure
$$
 d\nu(s)=\sum_{n\le e^L}\frac{\delta_{\log n}}{\sqrt n}
              -\lfloor e^s\rfloor e^{-s/2}\,ds,\qquad 0\le s\le L.
$$
Indeed $n^{-1/2}e^{-(s-\log n)/2}=e^{-s/2}$ after the shift starts. Then $B$ has measure $s\,d\nu(s)$. For cell width $h=L/m$, the lower triangular Toeplitz coefficients of $\widetilde A,\widetilde C$ at lag $i$ are the integrals of $(1-|s/h-i|)_+$ against these two measures. In particular a diagonal commutator entry can be nonzero. Taking a commutator only after compressing $X,U$ would give zero there.

For $k=0,1,2$ define $M_k(x)=\int_{[0,x]}s^k\,d\nu(s)$, and $P_0(t)=2$, $P_1(t)=2t+4$, $P_2(t)=2t^2+8t+16$. With $N=\lfloor e^x\rfloor$ and $t_n=\log n$, integration of each translated exponential gives
$$
 M_k(x)=N e^{-x/2}P_k(x)+
 \sum_{n\le N}\frac{t_n^k-P_k(t_n)}{\sqrt n}.
$$
Those three moments suffice on every linear piece of every triangle. Include the atom at zero in the first interval.

Take any primitive $F$ of $f_j$ on $[0,L]$. Then $\widetilde q_i=(F(x+h)-F(x))/\sqrt h$ at $x=ih$. Put
$$
 J(x)=\int_{[0,L-x]}sF(x+s)\,d\nu(s).
$$
Fubini on the cell gives
$$
 \sqrt h\,(\widetilde b_{\rm direct})_i
 =J(x+h)-J(x)+F(L)\big(M_1(L-x)-M_1(L-x-h)\big).
$$
For computing $F$, the coefficient of $\sin^8$ at $\omega_k=2\pi k/L$ is $(-1)^k\binom8{4+k}/256$ for $-4\le k\le4$. Multiply by $-(\omega_k^2+1/4)(i\omega_k)^j$ and integrate. The zero mode contributes a linear term. For each nonzero frequency $\omega$ set $\alpha=1/2-i\omega$, $V(t)=t/\alpha+1/\alpha^2$. The remaining integrals use
$$
 \int_{[0,x]}s e^{i\omega s}\,d\nu(s)
 =N e^{-\alpha x} V(x)+
 \sum_{n\le N}\frac{e^{i\omega t_n}}{\sqrt n}\big(t_n-V(t_n)\big),
$$
by $-(e^{-\alpha t}V(t))'=t e^{-\alpha t}$. Thus the direct row uses the continuous $f_j$ without a midpoint rule.

### Enclosure rules

[Source code](source.py) uses integer endpoint pairs on a grid of $10^{-44}$ and outward rounding. It checks every exponential floor at the cell boundaries with the positive series through order 150 and a geometric tail from term 151 with ratio at most $x/152$. Square roots use integer floors. Machin's formula and the 40-term alternating arctangent series enclose $\pi$. Binary reduction gives $\log n$ by the series for $2\operatorname{arctanh}z$ at $0\le z\le1/3$, ending at power 95. The tail $2z^{97}/(97(1-z^2))$ is below one grid unit. The basic phase uses 40 Taylor terms at angle divided by 16, verified in $[0,0.4]$. The complex remainder is bounded by $0.4^{40}/40!$ by the integral remainder. Four complex squarings restore the angle. Higher modes use products.

The script computes all 208,981 events on the main length and all 8,103 on the second. For every coarser mesh dividing 48, the source boxes are checked against the exact compression of the fine boxes. Each coarse normalized indicator is the sum of its $d$ fine indicators divided by $\sqrt d$. All 1,140 scalar overlaps for matrix coefficients, probe vectors and direct rows pass. This is a consistency check. The error bounds come from the interval computations.

## 3. Rational optimization and the cost of residuals

Round the Toeplitz coefficients and the two directly integrated vectors $\widetilde q,\widetilde b_{\rm direct}$ to centers with denominator dividing $10^{20}$. The code verifies the enclosure radius $\epsilon=10^{-20}$ entry by entry. Write $a,c$ for the coefficient lists of $A,C$. For the step row use the exact product $b=C^Tq$. Both target errors satisfy $\|\widetilde b-b\|_\infty\le e_b$ with
$$
 e_{b,\rm direct}=\epsilon,\qquad
 e_{b,\rm step}=\epsilon(\|c\|_1+\|q\|_1+m\epsilon).
$$
For $\widetilde z=\widetilde A^{-1}\widetilde q$ choose $H\ge\|\widetilde z\|_\infty$ as verified below. For any signed $y$ put $r=b-A^Ty$ and $\beta=\epsilon(1+mH)$. Then
$$
 2\widetilde b^T\widetilde z
 \le 2q^Ty+2\beta\|y\|_1+2H\|r\|_1+2mH e_b.                     \tag{1}
$$
This follows by substituting $A\widetilde z=\widetilde q+(A-\widetilde A)\widetilde z$. The LP minimizes the first three terms subject to $A^Ty+r=b$, with positive and negative parts for $y,r$. The last term is added outside the LP. Omitting observation $k$ means fixing $y_k=0$. Thus the full LP uses $m$ equations and $4m$ variables, the reduced one $m$ equations and $4m-2$ variables.

For comparison with the severe continuous inverse estimate, set $w$ to the computed rational upper on $8\pi/L$. We use
$$
 H=8\lceil e^{3L/2}\rceil_{\rm up}\left\lceil 4(1/4+w^2)w^j\right\rceil,
$$
where the first ceiling is taken on the upper enclosure. The second ceiling bounds $\|f_j\|_2$ by the Fourier coefficient sum and $\sqrt L\le4$. An estimate for the continuous inverse alone would not justify the same bound on a compressed inverse. Instead, put $z=A^{-1}q$, $R=\|A^{-1}\|_\infty$, $D=R/(1-m\epsilon R)$. Triangular Toeplitz inversion gives $R=\|A^{-1}e_0\|_1$ and $\kappa_\infty(A)=\|a\|_1 R$. The code checks $m\epsilon R<1/2$ and $mD(\|q\|_\infty+\epsilon)<H$, so the Neumann series bounds $\|\widetilde A^{-1}\|_\infty$ by $D$ and even $\|\widetilde z\|_1<H$.

**Why full inversion wins.** Write $y_*=A^{-T}b$. Then $y-y_*=-A^{-T}r$, and the right side of (1) at $y$ minus its value at $y_*$ is at least
$$
 2(H-\|z\|_\infty-\beta R)\|r\|_1 .                               \tag{2}
$$
Indeed $q^T(y-y_*)=-z^Tr$, and the induced 1-norm of $A^{-T}$ equals $R$. The coefficient is strictly positive by rational checks for every mesh, length and probe. Hence every full optimizer has $r=0$ and is precisely $y_*$ in signed coordinates. A still larger $H$ cannot encourage a residual while $m\epsilon R<1$. This mechanism explains the 60 exact full optima without extrapolating from them.

**Sensitivity.** The code records the bound $\delta=D\epsilon(1+m\|z\|_\infty)$ on $\|\widetilde z-z\|_\infty$ through its implications
$$
 H_f=\|z\|_\infty+\delta,\qquad
 |2\widetilde b^T\widetilde z-2b^Tz|
 \le 2(m e_b H_f+\|b\|_1\delta)<10^{-13}.                         \tag{3}
$$
The strict final inequality is checked for all tested cases. The CSV field `true_mesh_error` refers to this finite-data error. Neither (3) nor the modest observed condition numbers ($1.92$ to $2.61$ on the LP meshes) control the projection error. To see the influence of $H$, `finite_only` evaluates the same signed trial with $H_f$ substituted throughout (1), without claiming reoptimization. At $L=49/4,m=6,j=0$ the reduced direct upper falls from about $3.98\cdot10^9$ to $0.42559$. This smaller allowance uses the full finite primal solve.

## 4. A direction that the retained rows cannot see

For $k=\lfloor m/2\rfloor$, let $d=A^{-1}e_k$. Then $z$ and $z+d$ give identical observations off row $k$. Both lie within the $H$ budget. Their doubled targets differ by $2b^Td$, nonzero in all 60 LP instances. [The rational pairs](records/hidden.json) include this change and its error bound. In fact for the true mesh let $\widetilde d=\widetilde A^{-1}e_k$. Then
$$
 |\widetilde b^T\widetilde d-b^Td|
 \le mD(e_b+\epsilon\|b\|_1\|d\|_\infty)<|b^Td|,
 \qquad m(H_f+D)<H.
$$
These are checked using $\|\widetilde d-d\|_\infty\le Dm\epsilon\|d\|_\infty$. Thus the obstruction survives all source radii. It is an obstruction to recovery from the retained observations with the stated norm budget.

Any reduced trial satisfies $d^Tr=b^Td$, hence $\|r\|_1\ge |b^Td|/\|d\|_\infty$. On the replay meshes $|d_k|=\|d\|_\infty$ by exact checks. The trial $r=e_k (y_*)_k a_0$ attains this residual lower bound, and $y=A^{-T}(b-r)$ has $y_k=0$. The planner also proves optimality for the **whole** cost on those 60 reduced problems. The short trial instead replaces $a_i$ by zero for $i\ge2$ in backward substitution and uses the original $A$ in (1). Neither simplification supplies the desired estimate with the severe residual price.

## 5. What the finite upper misses

Let $h_j=U^{-1}f_j$. Even the direct row still drops two terms. In coefficient notation,
$$
 \Pi h_j-\widetilde z=-\widetilde A^{-1}\Pi U(I-\Pi)h_j,\qquad
 \langle f_j,Bh_j\rangle-\widetilde b_{\rm direct}^T\widetilde z
 =\langle B^*f_j,(I-\Pi)h_j\rangle+
 \widetilde b_{\rm direct}^T(\Pi h_j-\widetilde z).
$$
The step row drops the extra $\Pi B^*(I-\Pi)f_j$ from its right side. These formulas follow by projection of the exact equations.

The [Stage A log](../source/source.txt) places $2\langle f_0,Bh_0\rangle$ in $2[v,v+1]\cdot10^{-24}$ for $v=-114446213330061523764$ at $49/4$. The replay uses this lower endpoint as an explicit comparison datum. For both rows the complete finite right side of (1) is below $-0.06$ at $m=5$ and below $-0.001$ at $m=48$. Both are strictly below the continuous value. Thus an uncorrected upper fails even at the calibration length, with a separation much larger than the rounding error. The numerical size or direction of the correction at unbounded lengths remains unknown here.

## 6. Reproduction and verification boundary

From this directory, pass an unmodified checkout of [Encabulator at bdcc87b](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884) and a fresh output directory to [run.py](run.py). The run uses Python standard libraries, Git and Node.js. The observed end-to-end time was about 38 seconds on this worker.

~~~sh
python3 -B run.py /path/to/Encabulator /tmp/mesh-replay
cmp records/summary.json /tmp/mesh-replay/summary.json
cmp records/results.csv /tmp/mesh-replay/results.csv
~~~

Python constructs each exact expected point and value independently by the recurrences above. It orders the signed columns using the predicted basis before freezing the complete goals. This gives the planner a basis hint. Every opposing column is retained. The [Node runner](replay.mjs) passes only the original LP to the pinned planner with a two-system budget, sufficient for a primal solve and its transpose. It then invokes the engine's admission API with the separately supplied canonical goal. The [Python runner](oracle.py) calls the engine's independent Fraction checker under normal and optimized Python. All three configurations accepted 120 goals and rejected 140 changed goals each. The two Python modes use the same implementation. No Rust replay was run.

For each original goal the claimed minimum is decreased by $10^{-9}$. The other 20 changes at six cells affect the full step cases at both lengths. They delete the $n=2$ term of $S$ before multiplication by $I-K_-$, or replace $I-K_-$ by $I+K_-$. For the latter the first three moments become twice the pure shift moments less the original ones. The code checks that the modified right sides differ and the original proofs are rejected specifically as target mismatches. Rejection checks binding to the target. It makes no claim that either modified operator is impossible.

The portable proofs establish the stated rational optima. The derivation of the inputs, the interval arithmetic and the transfer formulas are separate mathematical and computational obligations. The experiment supplies no uniform bound on the omitted continuum terms or on the number of exceptional derivative orders.
