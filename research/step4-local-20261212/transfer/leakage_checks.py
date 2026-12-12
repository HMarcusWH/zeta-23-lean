"""Small rational controls for Leakage, using SymPy. No zero estimate is tested."""
from sympy import I, Matrix, Rational as Q, eye, cancel, expand, prod, symbols, Poly, conjugate, binomial
z = symbols('z')
checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

def test(sites, n):
    # sites lists distinct interior points with selected multiplicities.
    poly = Poly(prod(((1-z/a)*(1-z*a))**m for a, m in sites), z)
    d = poly.degree()
    f = [cancel(poly.nth(i)) for i in range(d+1)]
    check(f[0]==1 and f==f[::-1] and all(x.is_Rational for x in f))
    g = [1]
    for j in range(1,n):
        g.append(-sum(f[k]*g[j-k] for k in range(1,min(d,j)+1)))
    A = Matrix(n,n,lambda i,j: f[i-j] if 0<=i-j<=d else 0)
    first = eye(n)[:,0]
    check(A * Matrix(g) == first)
    for h in (1, 16, 2**(n.bit_length()**3)):
        check((A*A.T-first*first.T/h).det() == 1-Q(1,h)*sum(x*x for x in g))
    B = Matrix(d,n,lambda i,j: f[n+i-j] if 0<=n+i-j<=d else 0)
    L = Matrix(d,n,lambda i,j: sum(f[i+k+1]*g[j-k] for k in range(min(j+1,d-i))))
    R = L[:,::-1]
    check(B == R*A)
    for i in range(d):
        for j in range(n):
            check(L[i,j] - (L[i+1,j-1] if i+1<d and j else 0) == f[i+1]*g[j])
    T = A.T*A+B.T*B
    check(T == A.T*(eye(n)+R.T*R)*A)
    for t in (0,Q(1,4),1):
        check((A.T*A+t*B.T*B).det()==(eye(d)+t*L*L.T).det())
    rows = [(a,i) for a,m in sites for i in range(m)]
    def jets(r):
        return Matrix([[binomial(j,i)*a**(j-i) for j in range(r)] for a,i in rows])
    V=Matrix([[a if (a,i)==(b,j) else int(a==b and i==j+1)
               for b,j in rows] for a,i in rows])
    check((jets(n)+V**n*jets(d)*R).applyfunc(cancel).is_zero_matrix)
    # Jet kernel Gram via convergent derivatives of the geometric series.
    u,v=symbols('u v')
    G=Matrix([[cancel((1/(1-u*v)).diff(u,i).diff(v,j).subs({u:a,v:conjugate(b)}) /
                      prod(range(1,i+1))/prod(range(1,j+1))) for b,j in rows] for a,i in rows])
    C=G+jets(d)*R*R.T*jets(d).H
    check((V**n*C*(V**n).H-G).applyfunc(cancel).is_zero_matrix)
    check(cancel(C.det()/G.det()*(V.det()*conjugate(V.det()))**n)==1)
    check(cancel(T.det()-C.det()/G.det())>=0)
w=Q(1,4)+15*I
a=cancel((w-10)/(w+10))
for sites in [[(a,1),(conjugate(a),1)],[(Q(-2,3),2)],[(Q(1,2),1),(Q(4,5),2)]]:
    for n in (1,2,4,7,10):
        test(sites,n)
print(checks,"exact rational identities and bounds passed")
