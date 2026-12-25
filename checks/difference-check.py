#!/usr/bin/env python3
"""Finite checks for the sparse refinement and false-spike suppression. No packages."""
from math import isqrt, comb
from random import Random

def split(n):
    assert n >= 0
    z = ((1 << (n.bit_length() + (n.bit_length()&1))) - 1) // 3
    return n & z, n & ~z

def single(L,G,c,extra):
    d = c + 1 - int(extra)
    B = G + comb(c,2)*int(extra)
    T = c*G
    D = B - (c+1)
    A = set(range(B-(c+3)**2+1,B+1))
    for k in range(D-L+1):
        for u in split(k):
            A.add(L+u)
            A.add(D-u)
    assert min(A) >= L and max(A)==B
    assert (c-1)*B < T
    # Compute independently all sums with and without repetition as bitsets.
    mask = (1 << (T+1)) - (1 << (2*L+1))
    for distinct,h in ((True,d),(False,c)):
        rows=[1]+[0]*h
        for a in sorted(A):
            for i in (range(h,0,-1) if distinct else range(1,h+1)):
                rows[i] |= (rows[i-1]<<a)
        assert not any((x>>T)&1 for x in rows[:h])
        covered=0
        for x in rows: covered |= x
        assert covered & mask == mask, (L,G,c,d,B,T,h)
    return 2*(T-2*L)

def cross(G,c,L):
    U=c*G
    H=isqrt(U-1)+1
    old=set()
    new=set()
    q=G//64
    k=max(c-3,0)
    W=(k+1)*q
    a=list(range(q,q+k))
    S=[i*q+comb(i,2) for i in range(k+1)]
    for t in range(1,U+3):
        if t <= H:
            row=[U+t]
        elif t < G//2:
            r=1<<((t//4).bit_length()-1)
            u,v=split(t-r-1)
            row=[r+u,U+1+v]
        else:
            e,b=divmod(t-1-G//4,W)
            assert e < 194
            i=k
            while S[i]>b: i-=1
            u,v=split(b-S[i])
            assert u+v<2*q
            row=a[:i]+[G//4+u,U+1+e*W+v]
        assert len(row) <= max(2,c-1)
        assert sum(row)==U+t and len(set(row)) == len(row)
        assert all(L<=x<=G for x in row[:-1]) and U < row[-1] <= 2*U+2
        old.update(row[:-1])
        new.add(row[-1])
    for i,x in enumerate(sorted(old),1):
        assert i*i<=40**2*x
    assert len(new)**2<=40**2*U
    return U+2

def stream_cost_tests():
    # Closed pieces represented by a first killing time, or infinity if never killed.
    r=Random(338)
    trials=0
    for _ in range(240):
        C=[(r.randrange(7),r.randrange(1,37)) for _ in range(14)]
        goal=r.randrange(9)
        for _ in range(4):
            C.insert(r.randrange(len(C)+1),(goal+r.randrange(3),1000))
        K=min(i for i,t in C if t==1000)
        costs=[[min([s+1]+[l for l,(j,t) in enumerate(C) if j<=i and s<t])
                for i in range(60)] for s in range(61)]
        out=[max([0]+[i+1 for i in range(s)
             if costs[s][i]>max(costs[s-1][i],i)]) for s in range(1,61)]
        assert all(k==K for k in out[-16:])
        trials+=1
    # Specific bad encoding. x belongs to every column, but isolated
    # enumeration makes the cost in column i stabilize only after i+bound steps.
    for bound in range(3,46):
        first=[i+bound for i in range(2*bound)]
        raw=[max([0]+[i+1 for i,m in enumerate(first) if i<s<=m])
             for s in range(1,2*bound)]
        assert raw[-1]>=bound
    return trials

if __name__=="__main__":
    total=sum(single(L,G,c,extra)
              for G,L in ((4096,29),(8192,63)) for c in range(2,11) for extra in (False,True))
    transitions=sum(cross(4096,c,8) for c in range(2,25))
    print("PASS",total,"independent interval checks,",transitions,"transition rows,",
          stream_cost_tests(),"synchronized witness trials, 43 uncapped controls")
