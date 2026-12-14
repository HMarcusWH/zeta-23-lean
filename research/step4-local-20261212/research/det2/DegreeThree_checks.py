"""Exact guards for DegreeThree.md. No sampling of actual zero positions."""
from fractions import Fraction as R
from math import factorial
from collections import Counter

count=Counter()
def check(k,b):
    if not b: raise ArithmeticError(k)
    count[k]+=1

def exp_upper(x):
    t=64
    return sum(x**i/factorial(i) for i in range(t))+x**t/factorial(t)/(1-x/(t+1))

check('Euler', exp_upper(sum(R(1,k) for k in range(1,31))-R(3,5))<30)
check('pi', exp_upper(R(5,2))<4*R('3.14'))
check('sign', 1-(R(10,8)+R(2,63))**2/2>R(1,6))
P=R(22,7)
check('poles', 6*P/4<5)
check('R', (6*P/64)**2<R(1,10))
check('R', R(10,9)**6<2)
check('R', 6*R(10,9)**7<13)
check('R', 13*(6*P)**2<5000)
check('window', exp_upper(R('.69'))<2)
check('window', sum(R('.7')**i/factorial(i) for i in range(6))>2)
check('window', 16*R(11,10)*6<=128)
# (pi N+1)2^(-N) <= 2 exp(-.15n) for N>=n>=1280.
check('arc', 4*1280+1 < 2*(1+R('.54'))**1280)
check('arc', R(1281,1280)<1+R('.54'))
for n in (2,4,10,1280,10**20):
    q1=R(n+1,n)
    q2=q1*R(n+2,n)
    check('variance',q2-q1*q1==R(n+1,n*n))
for a in (-7,0,9):
    for b in (-3,1,7):
        for c in (-2,1,8):
            for d in (-4,3):
                check('det',a*(a*(c*c-d*d)-2*b*c*d)-(a*c-b*d)**2==-(a*a+b*b)*d*d)
H=3*10**12
h=3000175332800
J=10000*h*h//9851
check('J', J==9137196251691798554299055)
check('J', J+1<10**25)
check('J', R('1.1')**2*H*H-J-1>1)
check('J', h*h-R('.8')*(J+1)>1)
check('J',h*h+R('.16')-R('.9851')*(J+R(1,10**53))>R('.1'))
check('error',6*(32*10**102+2*10**4*(1+10**25)**2+80/R('.15')**2)<10**105)
check('error',12*10**105<10**107)
for label in sorted(count): print(label,count[label])
print('PASS',sum(count.values()),'rational guards, J =',J)
