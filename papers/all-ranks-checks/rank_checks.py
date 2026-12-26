#!/usr/bin/env python3
"""Independent finite checks for the residue rules in Sections 4 and 6."""
from itertools import product, combinations
from math import gcd
from random import Random

def add(X,Y,q):
    return {(x+y)%q for x in X for y in Y}

def represented(a,b,c,d,e,f,q):
    # F = ax^2 + bxy + cy^2 + dxz + eyz + fz^2. Use all triples.
    Z=range(q)
    out=set()
    zterms=[[((u+f*z)*z)%q for z in Z] for u in Z]
    for x,y in product(Z,repeat=2):
        v=(a*x*x+b*x*y+c*y*y)%q
        out.update((v+i)%q for i in zterms[(d*x+e*y)%q])
        if len(out)==q:
            break
    return out

def looks(X,q):
    Y={x%q for x in X}
    S={x*x%q for x in range(q)}
    return any(Y<={u*x%q for x in S} for u in range(q) if gcd(u,q)==1)

def minors(a,b,c,d,e,f):
    H=[[2*a,b,d],[b,2*c,e],[d,e,2*f]]
    P=list(combinations(range(3),2))
    return gcd(*(H[i][k]*H[j][l]-H[i][l]*H[j][k] for i,j in P for k,l in P))

def main():
    S={0,1,4,9}
    for b in range(16):
        V=add(S,{b*x%16 for x in S},16)
        R=set(range(16))
        VV=add(V,V,16)
        assert R-VV==({3,6,7,11,12,14,15} if b==0 else {3,6,7,11,14,15} if b==8 else {3,7,11,15} if b%4==0 else set())
        assert R-add(V,VV,16)==({7,15} if b%8==0 else set())
    rng=Random(33826)
    for p,samples in [(2,4096),(3,4096),(7,150)]:
        q=16 if p==2 else p*p
        seen=[0,0]
        def examples():
            for a,b,c in product(range(q if p!=7 else 9),repeat=3):
                yield (a,b,c,0,0,0)
            for _ in range(samples):
                yield tuple(rng.randrange(q) for _ in range(6))
                # Include congruences that remain effectively unary after pivoting
                a,x,y=(rng.randrange(q) for _ in range(3))
                yield tuple((a*t)%q for t in (1,2*x,x*x,2*y,2*x*y,y*y))
        for T in examples():
            if gcd(p,*T)>1:
                continue
            X=represented(*T,q)
            XX=add(X,X,q)
            fail=len(XX)!=q
            if p==2:
                assert fail==looks(X,4), T
                assert (len(add(X,XX,q))!=q)==looks(X,8), T
            else:
                assert fail==looks(X,q)==(minors(*T)%q==0), T
                assert len(add(X,XX,q))==q, T
            seen[int(fail)]+=1
        print("PASS p",p,"cover by two",seen[0],"fail by two",seen[1])
    for j in range(2,8):
        for M in range(1,21):
            l=1+M*2**(j+1)
            assert gcd(l,M)==1
            X={2**i for i in range(j+1)}
            Y=set(sorted(set(range(l))-X)[:j-2])
            Z=set(range(l))-X-Y
            assert len(add(X,Z,l))==l and len(Y)==j-2
    print("PASS all 16 dyadic rows and 120 partition parameters")

if __name__=="__main__":
    main()
