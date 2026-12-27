#!/usr/bin/env python3
"""Finite checks for Appendix B of binary.pdf. Standard library only, no transcendental evaluation."""
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, factorial
from collections import Counter

def divisor_constants():
    for s,cap in [(4,9),(6,140)]:
        acc=Fr(1)
        for p in range(2,2**s):
            if any(p%d==0 for d in range(2,isqrt(p)+1)):
                continue
            acc*=max(Fr((k+1)**s,p**k) for k in range(2*s+1))
        assert (cap-1)**s<acc<cap**s if s==4 else 138**s<acc<cap**s
        print("PASS divisor cap",s,cap)
    for j in [3,4]:
        # 3.14 < pi < 22/7 and 2.71 < exp(1) < 2.72.
        assert 8*j*10000 < 4*314*271
        assert 4*4**(j-1)<=86*(j-1)
        assert 5*(Fr(11,5)*14**j+146)<=12*14**j
        assert (Fr(44,7)**j)/factorial(j-1) < 60*Fr(9,2)
    assert Fr(628,100)**3/2/128>Fr(9,10)
    assert Fr(628,100)**4/6/2>120
    assert 7*(3*54**2+3*54)<=63000
    assert 49*(6*840**2+4*840)<=21*10**7
    assert 63000+12*14**3<=96000
    assert 21*10**7+12*14**4<=211*10**6
    assert Fr(9,10)**2*10**11>96000**2
    assert (120**3)*10**22>(211*10**6)**3

def div_monic(poly,base):
    a=poly[:]
    b=[0]*(len(a)-len(base)+1)
    for i in reversed(range(len(b))):
        b[i]=a[i+len(base)-1]
        for j,c in enumerate(base):
            a[i+j]-=c*b[i]
    return b,a[:len(base)-1]

@lru_cache(None)
def cyclo(q):
    f=[-1]+[0]*(q-1)+[1]
    for k in range(1,q):
        if q%k==0:
            f,r=div_monic(f,cyclo(k))
            assert not any(r)
    return f

def check_gauss():
    N=C=0
    forms=[(1,1,1),(1,0,1),(1,2,7),(2,2,3),(2,1,8),
           (3,1,7),(4,2,5),(5,5,7),(1,0,24),(2,0,15)]
    for q in range(1,13):
        ring=list(product(range(q),repeat=2))
        for a,b,c in forms:
            D=4*a*c-b*b
            def f(x,y):
                return a*x*x+b*x*y+c*y*y
            def H(x,y):
                return ((2*a*x+b*y)%q,(b*x+2*c*y)%q)
            g=gcd(D,q)
            ker=[t for t in ring if H(*t)==(0,0)]
            h=len(ker)
            image={H(*t) for t in ring}
            assert h*len(image)==q*q and h<=2*g and D%h==0
            assert all((c*x*x-b*x*y+a*y*y)%g==0 for x,y in image)
            coset=None
            for s in range(q):
                if gcd(s,q)>1:
                    continue
                support=set()
                for u,v in ring:
                    # Exact |G|^2 as a polynomial modulo the q-th cyclotomic.
                    coeff=[0]*q
                    for x,y in ring:
                        coeff[(s*f(x,y)+u*x+v*y)%q]+=1
                    residue=[sum(coeff[i]*coeff[(i-k)%q] for i in range(q)) for k in range(q)]
                    hit=all((s*f(x,y)+u*x+v*y)%q==0 for x,y in ker)
                    residue[0]-=q*q*h if hit else 0
                    assert not any(div_monic(residue,cyclo(q))[1])
                    if hit:
                        support.add((u,v))
                        assert ((2*u)%q,(2*v)%q) in image
                    N+=1
                u,v=min(support)
                assert support=={((u+x)%q,(v+y)%q) for x,y in image}
                assert coset is None or coset==support
                coset=support
                C+=1
    print("PASS exact complete sums",N,"cosets",C)

def sqsum(q,j):
    counts=Counter(x*x%q for x in range(q))
    A=[1]+[0]*(q-1)
    for _ in range(j):
        A=[sum(k*A[(u-v)%q] for v,k in counts.items()) for u in range(q)]
    return A

def check_two():
    for j in (3,4):
        for q in (8,16,32,64,128,256):
            F=sqsum(q,j)
            for x in range(1,q):
                k,z=0,x
                while z%4==0:
                    k+=1
                    z//=4
                if q//(4**k)>=8 and (z%8 in [1,2,3,5,6] or j==4):
                    assert 2**(k*(j-2))*F[x]>=q**(j-1)
    N=0
    q=128
    for j in (3,4):
        F=sqsum(q,j)
        for d in range(1,q):
            if (j==3)!=(d%8!=0):
                continue
            scale=16 if j==3 else 2*(d&-d)
            for n in range(q):
                total=sum(F[y]*F[(n-d*y)%q] for y in range(q))
                assert total*scale>=q**(2*j-1),(j,d,n)
                N+=1
    print("PASS dyadic targets and coefficients",N)

def check_odd():
    N=0
    for p in (3,5,7,11,13,17,19):
        for j in (3,4):
            q=p*p
            F=sqsum(q,j)
            for d in range(0,q,p):
                for n in range(q):
                    total=sum(F[y]*F[(n-d*y)%q] for y in range(q))
                    assert total*p>=(p-1)*q**(2*j-1)
                    N+=1
    print("PASS odd prime square counts",N)

def check_reps():
    N=0
    m=360
    divisors=[0]*(m+1)
    for t in range(1,m+1):
        for x in range(t,m+1,t):
            divisors[x]+=1
    for a in range(1,13):
        for b in range(a+1):
            for c in range(a,45):
                if gcd(a,b,c)!=1:
                    continue
                R=Counter(a*x*x+b*x*y+c*y*y
                          for x in range(-isqrt(2*m//a),isqrt(2*m//a)+1)
                          for y in range(-isqrt(2*m//c),isqrt(2*m//c)+1))
                assert R[0]==1
                assert all(R[t]<=6*divisors[t] for t in R if 1<=t<=m)
                N+=1
    print("PASS binary representation bounds, forms",N,"through",m)

if __name__=="__main__":
    assert __debug__
    divisor_constants()
    check_gauss()
    check_two()
    check_odd()
    check_reps()
