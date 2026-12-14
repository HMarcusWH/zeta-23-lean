"""One-pair extremal certificate. Python 3 standard library only."""
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
import sys

def require(test, name):
    if not test:
        raise ArithmeticError(name)

def add(A, B, k=1):
    return [[x+k*y for x,y in zip(row1,row2)] for row1,row2 in zip(A,B)]

def shift(A,t):
    return [[z-t*(i==j) for j,z in enumerate(row)] for i,row in enumerate(A)]

def inverse_pd(A):
    n=len(A)
    B=[list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        p=B[i][i]
        require(p>0, 'nonpositive pivot')
        B[i]=[x/p for x in B[i]]
        for j in range(n):
            if i!=j:
                B[j]=[x-B[j][i]*y for x,y in zip(B[j],B[i])]
    return [r[n:] for r in B]

def last_negative(A):
    B=[list(r) for r in A]
    while len(B)>1:
        require(B[0][0]>0,'unexpected leading minor')
        B=[[B[i][j]-B[i][0]*B[0][j]/B[0][0] for j in range(1,len(B))] for i in range(1,len(B))]
    require(B[0][0]<0,'last pivot')

def strict_pair(A,a,b):
    inverse_pd(shift(A,a))
    last_negative(shift(A,b))

def run(path):
    raw=Path(path).read_bytes()
    require(hashlib.sha256(raw).hexdigest()=='92871c6d4eb086a8296b7a5cab26e0ce0482fe809b11501e3f411d162ac3261f','box digest')
    B=json.loads(raw)
    n=len(B)
    require(n==9 and all(len(r)==n for r in B),'shape')
    A=[[(-1)**(i+j)*(Q(x)+Q(y))/2 for j,(x,y) in enumerate(row)] for i,row in enumerate(B)]
    R=[[(Q(y)-Q(x))/2 for x,y in row] for row in B]
    require(all(R[i][j]>=0 and (A[i][j],R[i][j])==(A[j][i],R[j][i]) for i in range(n) for j in range(n)), 'symmetry')
    lower=add(A,R,-1)
    upper=add(A,R)
    N=inverse_pd(A)
    X=inverse_pd(lower)
    require(min(map(min,N))>0,'nonpositive midpoint inverse')
    p=max((X[i][j]-N[i][j])/N[i][j] for i in range(n) for j in range(n))
    require(0<=p<1,'inverse drift')
    print('positive midpoint inverse entries',n*n)
    print('maximum relative drift upper bound times 10^24, rounded up',-((-p*10**24)//1))
    u=Q(1,10**70)
    for endpoint,a in [(lower,'27742965823188060854166070061506580405850218'),(upper,'27742965823188060997886161620235913677409733')]:
        m=int(a)
        strict_pair(endpoint,m*u,(m+1)*u)
        print('open bracket, units 10^-70',m,m+1)
    print('PASS two extremal matrices, exact rational signs and pivots')

if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('box.json'))
