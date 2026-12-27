#!/usr/bin/env python3
"""A sufficient four-vertex size from a prefix plus the ordinary order.

Requires the promise in oracle.pdf. None means that the supplied prefix is
inconclusive. The returned witnesses let a reader audit the finite test. This is separate from the
exact-minimum algorithm, which needs more information.
"""
from math import gcd,isqrt


def primes_upto(n):
    for p in range(2,n+1):
        if all(p%d for d in range(2,isqrt(p)+1)):
            yield p


def binary_union(a,b,T):
    """Positive values through T of all the indicated reduced forms."""
    out=set()
    for c in range(a,b+1):
        for x in range(-isqrt(2*T//a),isqrt(2*T//a)+1):
            for y in range(isqrt((2*T-a*x*x)//c)+1):
                u=a*x*x+c*y*y
                for l in range(a+1):
                    v=u+l*x*y
                    if 0<v<=T:
                        out.add(v)
    return out


def sufficient(entries,T,h):
    """Use the COMPLETE prefix A intersect [1,T]. Missing bits mean absence."""
    if type(T) is not int or T<2 or type(h) is not int or h not in (1,2,3,4):
        raise ValueError("use a complete prefix through T>=2 and h in {1,2,3,4}")
    E=set(entries)
    if any(type(x) is not int or not 1<=x<=T for x in E):
        raise ValueError("a supplied value is outside the prefix")
    if h==1:
        return {"T":T,"h":h,"m":1}
    if not E:
        return None
    a=min(E)
    b=min((t for t in E if gcd(t,a)==1 and
           not (t%a==0 and isqrt(t//a)**2==t//a)),default=None)
    if b is None:
        return None
    ans={"T":T,"h":h,"a":a,"b":b}
    if h==2:
        if {1,2}<=E:
            return dict(ans,L=1,m=4)
        s=min(E-binary_union(a,b,T),default=None)
        if s is None:
            return None
        ans["s"]=s
    if h in (2,3):
        tests=[(2,4 if h==2 else 8)]
        if h==2:
            tests+=[(p,p*p) for p in primes_upto(isqrt(4*a*b)) if p%4==3]
        ans["witnesses"]={}
        for p,q in tests:
            unit=a if a%p else b
            squares={unit*x*x%q for x in range(q)}
            w=min((t for t in E if t%q not in squares),default=None)
            if w is None:
                return None
            ans["witnesses"][q]=(unit,w)
    L=(16*T)**80
    return dict(ans,L=L,m=L+3)


def first(entries,T,h):
    """Find the earliest passing endpoint in the available prefix."""
    E=tuple(entries)
    ans=sufficient(E,T,h)
    if ans is None:
        return None
    lo,hi=1,T
    while lo+1<hi:
        mid=(lo+hi)//2
        test=sufficient((x for x in E if x<=mid),mid,h)
        if test is None:
            lo=mid
        else:
            ans=test
            hi=mid
    return ans


if __name__=="__main__":
    for prefix,T,h in [([1,4,9,10],10,3),([1,2],2,2),([1,3,4,7,9],11,2),
                       ([1,2,3,4,5,6,8,9],9,2),([1,4,8,9],9,4)]:
        print(first(prefix,T,h))
