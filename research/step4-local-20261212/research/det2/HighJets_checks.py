"""Exact integer and rational guards for HighJets.md. Python 3, standard library.

The checks use analytic inequalities in the note, the elementary estimates
3.14 < pi < 22/7 and 2.718 < e < 2.72, and the two cited zero results.
There is no zeta zero computation or floating point arithmetic here.
"""
from fractions import Fraction as F
from math import comb, factorial, prod
from collections import Counter

counts = Counter()


def guard(name, ok):
    if not ok:
        raise ArithmeticError(name)
    counts[name] += 1


def log_bounds(x):
    """Enclose natural log(x) for rational x>=1 by scaling and atanh."""
    def part(y):
        # y in [1,2], log y = 2 atanh t, 0 <= t <= 1/3.
        t = (y-1)/(y+1)
        n = 20
        a = 2*sum(t**(2*i+1)/(2*i+1) for i in range(n))
        b = a + 2*t**(2*n+1)/((2*n+1)*(1-t*t))
        return a, b
    x = F(x)
    guard("log domain", x >= 1)
    n = 0
    while x >= 2:
        x /= 2
        n += 1
    a, b = part(F(2))
    c, d = part(x)
    return n*a+c, n*b+d


lo = lambda x: log_bounds(x)[0]
hi = lambda x: log_bounds(x)[1]
H = 3*10**12
B = F(58,25)
ep = F(272,100)
em = F(2718,1000)
pimax = F(22,7)
guard("e lower", sum(F(1,factorial(i)) for i in range(10)) > em)
guard("e upper", sum(F(1,factorial(i)) for i in range(10)) + F(2,factorial(10)) < ep)
guard("count", 2*12363153437138 < 3*10**13)
guard("strip", F(5573412,1000000) < F(28,5))
guard("grid", 4*pimax < 13 and 2*pimax/em/(1-F(13,H)) < B)
guard("tail", (1-F(13,H))**-2 < 4)
guard("tail", F(5,28)*271 < 2*lo(H)**2)
guard("norm", 48*ep*9**3 < 2*10**5)
guard("norm", F(2*271,9) < 61)
guard("norm", F(1,4)+F(271,200000) < F(1,2))
guard("norm", 61*ep < 180)
guard("norm", hi(2*10**5)+4*hi(61*H**2) < 260)
guard("norm", hi(180*200000*H**2) < 75)
guard("norm", F(2,4)+F(1,200000) < 180*H**2/ep)
guard("slope derivative", 4-4*lo(H/(2*B)) < -100)
for r,b in ((267,F(0)),(271,F(5,28))):
    upper = F(1,2)-b/hi(H)-F(4,r)*lo(r*H/B)
    guard("slope envelope", upper < -F(1,2000))
    guard("tail", F(1,2)-b/lo(H) > 2*F(246,1000))
    guard("short range", 4*10**7 < (F(3,10)*r)**4)
guard("short range", 380+10*hi(16) < 56*8)
guard("short range", 10 < 56*F(3,4)*8)
guard("long range", 380+10*hi(4*10**7) < 3*F(4*10**7,40000))
guard("long range", 10 < 3*F(4*10**7,40000))
guard("bidegree", 13**2*(13**2+F(1,4)) < 30000)
guard("bidegree", 2*30000**2 < 2*10**9)
guard("bidegree", 2*10**9*(3*10**13+1) < 10**23)
guard("bidegree", hi(2*10**32) < 120)
guard("aperture", 271**4 == 5393580481)
guard("aperture", (271*272)**4 == 29522476096133595136)
guard("physical barrier", F(2,271)-F(1,200000)-F(4,20000) > F(7,1000))
guard("physical barrier", ep*13/70 < F(51,100))
guard("physical barrier", F(7,1000)*lo(F(100,51)) > F(4,1000))
guard("physical barrier", 4*F(20000,90000)**2 < F(1,5))
guard("physical barrier", hi(10000) < F(19,2))
guard("physical barrier", F(19,90000) < F(4,1000))
guard("physical barrier", 3*(30000+1) < 10**5)
a = F(4,1000)-F(19,90000)
guard("physical barrier", hi(40*10**5)+hi(20000)/2 < a*20000)
guard("physical barrier", F(1,2*20000) < a)

# The synthetic quartet satisfies the input strip. Its score is positive.
T = H+10**9
delta = F(4928,10000)
c = F(1,272)
guard("comparison quartet", T > 3000175332800)
guard("comparison quartet", F(1,2)-delta > 1/(F(5573412,1000000)*lo(T)))
guard("comparison quartet", (1+F(4,H*H))*F(3,2)+F(4,T*T) < 3)
guard("comparison quartet", delta-4*c*hi(ep*(T+1)/(2*F(314,100)*c)) > F(15,100000))

# Verify the polynomial construction directly over the rationals, independently
# of the closed form for R_M. Include cases 0, N and interior values.
for N in range(1,19):
    for M in range(N+1):
        def rodrigues(x):
            total = 0
            for i in range(M+1):
                y = x+i
                if M <= y <= N:
                    total += ((-1)**i * comb(M,i) * factorial(M)**2
                              * comb(y,M) * comb(N+M-y,M))
            return total*F(factorial(M),factorial(2*M))
        P = [rodrigues(x) for x in range(N+1)]
        for a in range(M):
            guard("polynomial moments", sum(v*x**a for x,v in enumerate(P)) == 0)
        norm = F(factorial(N+M+1),factorial(N-M)*(2*M+1)*comb(2*M,M)**2)
        guard("polynomial norm", sum(v*v for v in P) == norm)
        for z in (F(-1,3),F(2*N+1,2)):
            # Taking x_n=P(n) in the exact residual identity.
            pz = sum(P[i]*F((-1)**(M-i),factorial(i)*factorial(M-i))
                     * prod(z-a for a in range(M+1) if i!=a)
                     for i in range(M+1))
            guard("rational residual",
                  pz*sum(v/(z-x) for x,v in enumerate(P))
                  == sum(v*v/(z-x) for x,v in enumerate(P)))
for label in sorted(counts):
    print(label, counts[label])
print("PASS",sum(counts.values()),"exact checks")
print("No validation of the external zero computations or the unbounded-j condition.")
