"""Independent finite sanity checks for Saddle.md.

Python 3.11+ and mpmath 1.3.0. No estimates about the asymptotic error
or the zeta zero list are certified by this numerical diagnostic.
"""
from math import exp, log, isqrt, ceil, fsum
import mpmath as mp
mp.mp.dps = 60
c = mp.mpf('0.995')
h = mp.log(2/(c*mp.log(2)))
B = c*(1+h)
J = mp.e1(2*h)
J2 = mp.quad(lambda x: mp.exp(-2*h*x)/x, [1, 2, 4, mp.inf])
if abs(J-J2) > mp.mpf('1e-49'):
    raise ArithmeticError('E1 and integral differ')
for label, x in [('h',h), ('B',B), ('2B',2*B), ('J',J), ('coprime ratio',mp.exp(-J)),
                 ('loss percentage',100*(1-mp.exp(-J)))]:
    print(label, mp.nstr(x, 17))

def primes(y):
    sieve = bytearray(b'\x01')*(y+1)
    for p in range(2, isqrt(y)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((y-p*p)//p+1)
    return [p for p in range(2, y+1) if sieve[p]]

print('log Z, y, (alpha-.5) log y, Phi(alpha) log y / log Z, V/(log Z log y)')
for T in (50,100,200,400,800):
    y = ceil(T/log(2))**2
    Y = log(y)
    logs = [log(p) for p in primes(y)]
    def f(x):
        return (.995+(x-.5)*1e-8)*T - fsum(t/(exp(x*t)-1) for t in logs)
    lo, hi = .5, .99
    if not f(lo)<0<f(hi):
        raise ArithmeticError('stationary point is not bracketed')
    for _ in range(60):
        x = (lo+hi)/2
        if f(x)<0:
            lo=x
        else:
            hi=x
    if abs(f(x))>1.e-10*T:
        raise ArithmeticError('residual too large')
    phi = (.995*(x-.5)+.5e-8*(x-.5)**2)*T-fsum(log(1-exp(-x*t)) for t in logs)
    V = 1.e-8*T+fsum(t*t*exp(-x*t)/(1-exp(-x*t))**2 for t in logs)
    print(T, y, round((x-.5)*Y,7), round(phi*Y/T,7), round(V/(T*Y),7))
print('These are finite Euler product checks only.')
