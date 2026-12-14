# Finite bounds beyond the event enumeration

The production [ramp routine](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/17da209ab139cbec3857474d0581d849d62e5606/companions/discovery/analysis/ramp.py) accepts integer endpoints up to 125. It can therefore handle exactly two members of the specific sequence $[2^{2j},2^{3j}]$ with $j\ge1$. Other canonical windows such as $[9,27]$ are also accepted. This chapter uses an analytic bound instead of enumerating events, with the published [Platt–Trudgian height verification, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) as an input. It establishes
$$
 \boxed{J_1(2^{2j},2^{3j})<2^{-j}\quad(1\le j\le51),\qquad
 J_2(2^{2j},2^{3j})<j\quad(1\le j\le39).} \tag{1}
$$
The endpoint heights here are values of $x$, not heights of zeros. The constants are convenient targets. Neither last index is claimed optimal. The proof does not extend the software limit or prove a bound on an unbounded sequence.

## 1. Two elementary zero estimates

Let $H=3\cdot10^{12}$. Use the completed xi function and write $\rho=\beta+i\gamma$ with copies repeated. For $\sigma>1$ the paired logarithmic derivative gives
$$
 \sum_\rho\frac{\sigma-\beta}{(\sigma-\beta)^2+(t-\gamma)^2}
 =\Re\frac{\xi'}{\xi}(\sigma+it).
$$
This follows by pairing the centered Hadamard product under reflection. In particular at $H$ real the terms with $|\gamma|>H$ are at least $(H-1)/(2\gamma^2)$. Also
$$
 2\xi'(H)/\xi(H)
 \le 2/H+2/(H-1)+\log(H/(2\pi))<26.91,
$$
using $\psi(x)\le\log x$ for the digamma by log convexity of gamma and the nonpositive real zeta logarithmic derivative. Hence
$$
 \sum_{|\gamma|>H}\gamma^{-2}<9\cdot10^{-12}. \tag{2}
$$

For $|t|\ge H$ one also has
$$
 \sum_\rho\frac{1}{1+(t-\gamma)^2}\le
 2\Re\frac{\xi'}{\xi}(2+it)\le\log |t|+5 . \tag{3}
$$
The first inequality uses $1\le 2-\beta\le2$. For the second, use
$\Re\psi(1+iy)=-\gamma_E+\sum_{n\ge1}y^2/(n(n^2+y^2))$.
The sum to $\lfloor |y|\rfloor$ is at most $1+\log |y|$, and its remaining tail is at most $y^2/(2\lfloor |y|\rfloor^2)<1$ here. The zeta logarithmic derivative is bounded in absolute value by $\sum_{n\ge2}(\log n)/n^2<1.1$, by the first term and the integral starting at 2. Including the rational terms gives (3).

## 2. Local mean square of the unknown tail

Let
$$
 T(u)=\sum_{|\gamma|>H} c_\rho e^{(\rho-1)u},\qquad
 c_\rho=1/(\rho(1-\rho)).
$$
The key gain comes from integrating before bounding the cross terms. For $v\ge1$ put $v_0=v-0.58$. The weight $se^{-s}$ is greater than $0.32$ on $[0.58,1.58]$. Thus
$$
 0.32\int_v^{v+1}|T(u)|^2\,du
 \le\int_0^\infty se^{-s}|T(v_0+s)|^2\,ds
 \le \sum_{|\gamma|,|\gamma'|>H}
       \frac{|c_\rho|\,|c_{\rho'}|}{1+(\gamma-\gamma')^2}.
$$
Indeed integration gives $(3-\rho-\overline{\rho'})^{-2}$ times the starting exponentials. Its modulus is bounded as displayed since $3-\beta-\beta'\ge1$ and $v_0>0$. Absolute convergence allows integration of the double sum. Apply $2ab\le a^2+b^2$, (3), $|c_\rho|\le\gamma^{-2}$, monotonicity of $(\log t+5)/t^2$ and (2). The resulting bound is
$$
 \int_v^{v+1}|T(u)|^2\,du
 \le \frac{34\cdot9\cdot10^{-12}}{0.32 H^2}
 <\delta^2,\qquad \delta=1.08\cdot10^{-17}. \tag{4}
$$
This uses no independent spacing or simplicity assumption on the high zeros.

## 3. Returning to the two integrals

The verified zeros at $|\gamma|\le H$ are on the critical line. Their absolute coefficient mass is below $c=0.047$. In fact the sum over all zeros of the real parts of $1/(\rho(1-\rho))$ is $2+\gamma_E-\log(4\pi)<c$ by the explicit formula at 1. Each real part is positive. Write $a=2^{2j}, b=2^{3j}, D=\log(b/a)=j\log2$ and $C=1.84$. Hence
$$
 [G(x)]_+\le C+c\sqrt{x}+x|T(\log x)|.
$$
For $J_1$ use Cauchy–Schwarz on at most $\lceil D\rceil$ unit intervals, since $\log a>1$. For $J_2$ use the triangle inequality in $L^2(dx/x^2)$ and partition log time **backwards** from $\log b$. Bound each factor $e^u$ in the squared tail integral by its value at the right endpoint and sum the geometric series. The last short piece can be covered forward from $\log a$ for (4). This gives
$$
 \begin{aligned}
 \sqrt a\, J_1 &\le C(1-a/b)/\sqrt a
       +2c(1-\sqrt{a/b})+\sqrt a\,\lceil D\rceil\delta,\\
 \sqrt{J_2}&\le C\sqrt{1/a-1/b}+c\sqrt D
       +\delta\sqrt{b/(1-e^{-1})}.
 \end{aligned} \tag{5}
$$
The rational checks use $\log 2<0.694$, $(1-e^{-1})^{-1}<1.59$ and discard the subtractive factors except where helpful. This proves (1). For example, at $j=51$ the normalized first-moment upper is below $0.970$. At $j=39$ the energy upper is below 35. The finite inputs can be strengthened separately from the asymptotic question.
