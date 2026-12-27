#!/usr/bin/env python3
"""Independent finite tests for the membership stopping test in oracle.pdf."""
from itertools import product,combinations
from math import gcd,isqrt,prod
from random import Random
from fractions import Fraction as Fr
from pathlib import Path
from runpy import run_path
api=run_path(str(Path(__file__).with_name("threshold.py")))
sufficient=api["sufficient"]
first=api["first"]


def values2(a,b,c,N):
    A=set()
    # Independent bounds by completing first and second squares.
    d=4*a*c-b*b
    X=isqrt((4*c*N)//d)
    Y=isqrt((4*a*N)//d)
    for x,y in product(range(-X,X+1),range(-Y,Y+1)):
        t=a*x*x+b*x*y+c*y*y
        if 0<t<=N:
            A.add(t)
    return A


def check_binaries():
    bad={(1,1,1),(1,0,3),(1,1,3),(1,0,5),(1,0,10),(2,2,3),(2,0,5)}
    good2={(1,0,1),(1,1,2),(1,0,2)}
    counts=[0,0,0,0,0]
    N=310
    for a in range(1,9):
        for c in range(a,27):
            for b in range(a+1):
                if gcd(a,b,c)!=1:
                    continue
                A=values2(a,b,c,N)
                h=2 if (a,b,c) in bad|good2 else 4 if (4*a*c-b*b)%32==0 else 3
                r=first(A,N,h)
                if (a,b,c) in bad:
                    assert r is None
                    counts[0]+=1
                    continue
                assert r and r["m"]>=4,(a,b,c)
                t=r["T"]
                assert t==2 or sufficient([u for u in A if u<t],t-1,h) is None
                counts[h]+=1
    assert counts[0]==7 and counts[2]==3
    assert first([x*x for x in range(1,31)],900,4) is None
    print("PASS binary negative classes and positive orders 2/3/4",counts[0],*counts[2:])
    for a in range(1,9):
        for b in range(a+1,19):
            u=set().union(*(values2(a,l,c,120)
                      for c in range(a,b+1) for l in range(a+1)))
            assert api["binary_union"](a,b,120)==u
    print("PASS independent enumeration of binary unions")


def matdet(H):
    a,b,c=H[0]
    d,e,f=H[1]
    g,h,i=H[2]
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)


def dot(H,v,w):
    return sum(H[i][j]*v[i]*w[j] for i,j in product(range(3),repeat=2))


def norm(H,v):
    return dot(H,v,v)//2


def gminors(H):
    R=list(combinations(range(3),2))
    return gcd(*(H[i][k]*H[j][l]-H[i][l]*H[j][k]
                 for i,j in R for k,l in R))


def twofold_local(H):
    # Enumerate actual values modulo powers for the dyadic and odd tests.
    G=gminors(H)
    p=3
    while p*p<=G:
        if p%4==3 and G%(p*p)==0 and all(p%q for q in range(2,isqrt(p)+1)):
            return False
        p+=2
    R={norm(H,v)%4 for v in product(range(4),repeat=3)}
    return len({(x+y)%4 for x in R for y in R})==4


def check_ternaries():
    # Orthogonal extensions of reduced binary pairs, verified through a
    # finite cutoff. The order used is assessed independently of threshold.py.
    N=240
    count=[0]*5
    crt=[0,0,0]
    examples=[(1,0,27,19),(1,0,27,37),(3,2,11,7),(9,3,10,19),
              (1,0,27,55),(2,0,9,13),(2,1,2,5),(3,0,3,7),
              (1,0,24,16),(2,0,5,11),(3,0,16,24),(1,0,49,131)]
    rng=Random(338)
    for _ in range(185):
        a=rng.randrange(1,10)
        examples.append((a,rng.randrange(a+1),rng.randrange(a,31),rng.randrange(1,33)))
    for a,b,c,m in examples:
        if gcd(a,b,c,m)!=1:
            continue
        H=[[2*a,b,0],[b,2*c,0],[0,0,2*m]]
        reps={}
        # 2F(x,y,z) >= a*x*x + c*y*y + 2*m*z*z
        u=isqrt(2*N//a)
        for v in product(range(-u,u+1),range(isqrt(2*N//c)+1),range(isqrt(N//m)+1)):
            t=norm(H,v)
            if 1<=t<=N:
                reps.setdefault(t,v)
        X={t%8 for t in reps}|{0}
        if twofold_local(H):
            h=2
        else:
            h=3 if len({x+y+z & 7 for x,y,z in product(X,repeat=3)})==8 else 4
        cert=first(reps,N,h)
        if not cert:
            count[0]+=1  # a finite prefix is allowed to be too short
            continue
        count[h]+=1
        T=cert["T"]
        assert T==2 or sufficient([t for t in reps if t<T],T-1,h) is None
        if h!=2 or cert["m"]==4:
            continue
        v,w,s=(reps[cert[k]] for k in ("a","b","s"))
        assert matdet([v,w,s])
        d=4*norm(H,v)*norm(H,w)-dot(H,v,w)**2
        mods=[q for q in cert["witnesses"] if q==4 or d%q==0]
        Q=prod(mods)
        assert Q<=4*d
        z=[0,0,0]
        for q in mods:
            u,t=cert["witnesses"][q]
            coeff=(Q//q)*pow(Q//q,-1,q)
            z=[x+coeff*y for x,y in zip(z,reps[t])]
        forced=not matdet([v,w,z])
        if forced:
            z=[x+Q*y for x,y in zip(z,s)]
        crt[0]+=1
        crt[1]+=int(forced)
        crt[2]+=int(len(mods)>1)
        assert matdet([v,w,z])
        P=[v,w,z]
        G=[[dot(H,x,y) for x in P] for y in P]
        assert twofold_local(G)
        assert matdet(G)<=2**15*T**9
        assert sum(G[i][i] for i in range(3))<=2**14*T**7
    assert crt[0] and crt[2]
    print("PASS ternary prefixes (pending, h=2,3,4)",count[0],*count[2:])
    print("PASS reconstructed sublattices (total, extra vector needed, odd repair)",*crt)


def check_bounds():
    # Compare powers of 2 and of T separately, allowing fractional exponents.
    for j in (2,3):
        k=Fr(3*j,2)
        d0,d1,p0,p1=(15,9,14,7) if j==2 else (3,3,3,1)
        for a,b,delta,E in [(49,0,k/2-1,0),(19+(2 if j==2 else 3)+(j-2)+12*j,0,1-Fr(j,6),Fr(5*j,6))]:
            x=a+(1+Fr(j,2))*d0+2*E
            y=b+(1+Fr(j,2))*d1+2*E
            if not E:
                x+=k*p0
                y+=k*p1
            assert 320*delta>x and 80*delta>y
    # No-h obstruction and h-same masked negative prefixes.
    for k in range(1,6):
        n=2*9**k
        A=values2(1,0,27,n)|{0}
        assert {x for x in A if n-x in A}=={n//2}
    for t in range(2,49):
        u=values2(1,0,27,t)
        assert 1 in u
        # The extra variable with coefficient M>t is invisible through t.
        M=6*t+1
        assert M>t and M%6==1
    print("PASS exponents and the first five lacunary labels")


if __name__=="__main__":
    assert __debug__
    check_bounds()
    check_binaries()
    check_ternaries()
