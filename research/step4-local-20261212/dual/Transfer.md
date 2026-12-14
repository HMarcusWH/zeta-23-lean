# Correcting a finite solve before using it on the continuum

**Result.** With paired primal and dual approximations, one can bound the error in the signed scalar by less than one for every sufficiently large real $L$. It suffices to use $O(L^{9/8}/\log L)$ coefficients for each trial, uniformly for the first $\lceil\sqrt L\rceil$ derivatives. This controls the error of approximation. The corrected scalar itself may still be exponentially large. A separate [vertical-line calculation](contour/Contour.md) avoids the two high-order solves altogether.

## 1. Why the grid optimum needs a correction

Use the [causal source](source/Source.md) without compression. On $H=L^2[0,L]$ take real functions or real parts of complex pairings. Let
$$
 B=[X,U],\quad C=BU^{-1},\quad f=f_j,\quad h=U^{-1}f,
 \quad b_f=B^*f,\quad y=C^* f,\quad Z_j=\langle b_f,h\rangle .
$$
Here $U^* y=b_f$ and $Z_j=\langle f,Cf\rangle$. On a step space with orthogonal projector $\Pi$ and invertible $A=\Pi U|_{\operatorname{ran}\Pi}$, set $h_m=A^{-1}\Pi f$ and $y_m=A^{-*}\Pi b_f$. With cell width $d=L/m$, write $D=\|U\|$, $R=\|U^{-1}\|$, $Q=\|C\|$, $a=\|A^{-1}\|$. Then
$$
 |Z_j-\langle b_f,h_m\rangle|
 \le (d/\pi)^2 Q D(1+aD) R\|f'\|^2.                       \tag{1}
$$
Indeed $h-h_m=(I-A^{-1}\Pi U)(I-\Pi)h$, and $\Pi U(h-h_m)=0$. Thus the difference is $\langle (I-\Pi)y,U(h-h_m)\rangle$. Apply the cell mean Poincaré inequality to $y,h$. Endpoint vanishing gives $h'=U^{-1} f'$, $y'=C^* f'$ in the interval. These derivative identities follow by zero extension at the input end of each causal or adjoint convolution.

Using $\Pi B^*\Pi f$ in the finite objective additionally costs at most
$$
 (d/\pi)^2\big(Q+\|B\|(1+aD)R\big)\|f'\|^2.
$$
Split $\langle(I-\Pi)f,Bh_m\rangle$ using $Bh=Cf$, $(Cf)'=C f'$. The actual LPs include a factor of two. Double both estimates for their objective. They require no stability conjecture on $a$, which must be bounded for the chosen mesh. The finite [five-cell and 48-cell failures](mesh/Mesh.md) demonstrate why dropping these costs is unsafe. The inequalities here can be very loose.

## 2. Use two residuals

Let $b=\lceil\log L\rceil$, $\sigma=1/2+1/b$, and let $W$ multiply by $e^{-\sigma t}$. We use the elementary weighted bounds
$$
 \|WUW^{-1}\|\le D_b=2(1+b),\qquad
 \|WU^{-1}W^{-1}\|\le R_b=(1+b)^2,\qquad
 \|WCW^{-1}\|\le Q_b=4b^2 .                                \tag{2}
$$
They follow by summing absolute convolution weights on an absolutely convergent line. For $S$ and its Möbius inverse the sums are bounded by $\sum n^{-1-1/b}\le1+b$. For $I-K_-$ the bound is 2 and for $I+K_+$ it is $1+b$. The logarithmic channel costs at most $1+b^2$ by comparing the unimodal summand $\log t/t^{1+1/b}$ with its integral plus its maximum, and $K_+,K_-$ cost at most $b+1$. This uses the ordinary absolutely convergent zeta identities only. No cancellation estimate for primes or Möbius sums is invoked.

For any trials $H_0,Y_0$ let
$$
 r=f-UH_0,\qquad s=b_f-U^*Y_0,\qquad
 Z_j^{\rm corr}=\langle b_f,H_0\rangle+\langle Y_0,r\rangle.
$$
The exact correction and its error bound are
$$
 Z_j-Z_j^{\rm corr}=\langle s,U^{-1}r\rangle,\qquad
 |Z_j-Z_j^{\rm corr}|\le R_b\|W^{-1}s\|\,\|Wr\| .             \tag{3}
$$
This avoids a full inverse norm on the unweighted space. It does not bound either of the two terms in the corrected value separately.

## 3. A finite dimension sufficient for absolute error one

Set $K=\lfloor L/\log L\rfloor$, $0\le j<\lceil\sqrt L\rceil$, $\Omega=2\pi K/L$ and $r_0=2K-j-2$. Use $m$ equal cells with arbitrary, possibly discontinuous polynomials of degree below $r_0$ on each cell. Choose the two trials by minimizing $\|Wr\|$ and $\|W^{-1}s\|$ independently over this space. Both residuals refer to the full operator. Their squared norms are finite strictly convex quadratic functions because $U$ is invertible. This formulation requires integrating against the actual source, including the off-grid remainder. Simply minimizing the norms after projection changes the problem.

The probe vanishes to order $r_0$ at the endpoints. Hence $h^{(r_0)}=U^{-1} f^{(r_0)}$ and $y^{(r_0)}=C^* f^{(r_0)}$ on the interval. These functions belong to the required Sobolev spaces by (2). Approximate $h$ by its Taylor polynomial from the left endpoint of each cell and $y$ from the right. In the weighted integral remainders the weight ratio is $e^{-\sigma |t-v|}\le1$ in each of these directions. The convolution kernel $x^{r_0-1}/(r_0-1)!$ on $[0,d]$ has integral $d^{r_0}/r_0!$. Thus the least residuals satisfy
$$
 \|Wr\|\le D_b R_b \frac{d^{r_0}}{r_0!}\|W f^{(r_0)}\|,\qquad
 \|W^{-1}s\|\le D_b Q_b \frac{d^{r_0}}{r_0!}\|W^{-1} f^{(r_0)}\|.
$$
The Fourier coefficients of the sine power have absolute sum one. Equation (3) gives
$$
 \boxed{ |Z_j-Z_j^{\rm corr}|
 \le D_b^2 R_b^2 Q_b L(\Omega^2+1/4)^2\Omega^{2j}
 e^{\sigma L}\left(\frac{(\Omega L/m)^{r_0}}{r_0!}\right)^2 .} \tag{4}
$$
The unknown solutions were used only to prove a bound for the minimizers. They are unnecessary for defining either minimization.

Take $m=\lceil16 L^{1/8}\rceil$. By $r_0!\ge(r_0/e)^{r_0}$, $r_0=2K+O(\sqrt L)$, $\sqrt L\log L=o(K)$ and $L/b\le K+1$, the log of the right side is at most
$$
 \big(1+4\log(\pi e/16)+o(1)\big)K<-K
$$
eventually, since $(K/2)\log L=L/2+O(\log L)$. This proves the claimed uniform dimension and error. The proof holds with any fixed constant greater than $\pi e^{5/4}$ in place of 16 for a negative exponent.

For the measured lengths [upper.py](contour/upper.py) computes conservative cell counts for (4) below one by replacing $\pi$ with $22/7$ and $e^{\sigma L}$ by $(68/25)^{\lceil\sigma L\rceil}$. At $L=400$, choosing the mesh separately for each derivative, at most 37 cells and at most 4,144 coefficients per trial suffice for all 20 probes. These are size bounds. The measured values in [upper.txt](contour/upper.txt) come from independent contour evaluations, not from solving two 4,144-variable systems.

## 4. What this removes

A coarse step-grid optimum can have the wrong inequality on the true target. Equation (3) permits certified corrections with explicit errors. Equation (4) proves that a finite number of coefficients of the indicated order suffices at every large length, even if a right zero exists. What remains is an upper on the signed **value**, with the error already charged. A theorem that only certifies convergence of the discretization cannot supply this.
