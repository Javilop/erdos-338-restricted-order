"""Arithmetic spot checks for the article on triangular numbers.

These check local statements and deliberately broken variants. They do
not estimate the analytic thresholds. No dependency outside Python.
"""

from fractions import Fraction as Q
from itertools import product
from math import gcd, prod, isqrt


def require(expr, why):
    if not expr:
        raise ValueError(why)


def prime(p):
    return p >= 2 and all(p % n for n in range(2, isqrt(p) + 1))


def square_root(a, p):
    return next(x for x in range(1, p) if (x*x - a) % p == 0)


def crt(pairs):
    x, period = 0, 1
    for p, r in pairs:
        x += period * ((r - x)*pow(period, -1, p) % p)
        period *= p
    require(all(x % p == r % p for p, r in pairs), "CRT residual")
    return x, period


def divisible_once(n, p):
    return n % p == 0 and n % (p*p) != 0


def lift_root(a, p, k):
    x = square_root(a, p)
    m = p
    for _ in range(1, k):
        x += m * (((a-x*x)//m)*pow(2*x, -1, p) % p)
        m *= p
    require((x*x-a) % m == 0, "root lift")
    return x


def pair(a, p, k):
    require(a % p, "unit required")
    x, y = next((x, y) for x in range(p) for y in range(1, p) if (x*x+y*y-a) % p == 0)
    return x, lift_root(a-x*x, p, k) if k > 1 else y


def intervals():
    # Bound using independent numerator and denominator intervals.
    input_ranges = [(1000*c-1, 1000*c+1) for c in (-10, 30, 31)]
    corners = list(product(*input_ranges))
    norms = [sum(x*x for x in v) for v in corners]
    lim = [(150,155), (-58,-50), (-65,-59)]
    for j in range(3):
        ratios = [1-Q(2*s*x,d) for s,x,d in product([sum(c) for c in corners],
                                                        input_ranges[j], norms)]
        lo, hi = lim[j]
        require(lo < 100*min(ratios) and 100*max(ratios) < hi, "real ratios")
    require(4*Q(7,80) + Q(1,86) < Q(1,2), "label space")
    require(Q(3,10) < Q(7,20)*Q(9,10), "common pool")
    require(Q(3,40)-Q(2,101) > Q(1,20) > 3*Q(1,86), "three groups")
    require(1-6*Q(1,86) > Q(9,10), "old-coordinate cost")
    # Errors X^a R^b versus X/R^2.
    terms = [(Q(13,14), Q(1,21)), (Q(7,8), Q(5,24)), (Q(1,2), -Q(1,6)),
             (Q(13,14), Q(90,28))]
    bounds = [(1-a)/(2+b) for a,b in terms]
    require(bounds == [Q(3,86), Q(3,53), Q(3,11), Q(1,73)], "thresholds")
    require((bounds[0]/6, bounds[3]/6) == (Q(1,172), Q(1,438)), "label counts")


def reflect(small, primes):
    P = prod(small+primes)
    mods = [(p,(1,0,0)) for p in small] + [(p,(1-square_root(3,p),1,1)) for p in primes]
    a = [1000*t*P + crt([(p,r[i]) for p,r in mods])[0] for i,t in enumerate((-10,30,31))]
    d = sum(x*x for x in a)
    u,v,w = (d-2*sum(a)*x for x in a)
    require(gcd(d,P)==1 and u*u+v*v+w*w == 3*d*d, "reflection")
    require(all(z%2 for z in [u,v,w,d]), "odd")
    require(all(v%p==w%p==0 for p in primes), "axis")
    return d,u,-v,-w


def cycle(small, primes):
    d,u,v,w = reflect(small,primes)
    require(150*d<100*u<155*d and 50*d<100*v<58*d and 59*d<100*w<65*d,
            "marker bands")
    P = prod(small+primes)
    period = d*P*P
    T = 4**(period.bit_length()+2)
    tags = [b for b in range(300,1000) if prime(b)][:30]
    require(max(tags)-min(tags)<prod(primes), "separated tags")
    values = []
    for b in tags:
        r,m = crt([(d,0)] + [(p*p,1) for p in small] + [(p*p,1+p*b) for p in primes])
        t = T + (r-T) % m
        values.append(t)
        require(4*(t-T)**2 <= T and m==period, "short interval")
        h,k,l = (t//d*x for x in (u,v,w))
        require(all(x%2 for x in (h,k,l,t)) and len({h,k,l,t})==4, "distinct terms")
        require(h*h+k*k+l*l == 3*t*t, "explicit sum")
    n = 0
    for t,s in product(values, repeat=2):
        if t==s:
            continue
        r = 3*s*s - (u*(t//d))**2
        require(any(divisible_once(r,p) for p in primes), "private membership")
        n += 1
    return n


def local(primes):
    n = 0
    for p in primes:
        require(p%12==11, "progression")
        require(sum(divisible_once(3-i*i,p) for i in range(p*p))==2*(p-1), "sieve")
        for v in [0,1,2,7,30,100]:
            for a in range(1,9):
                if not v and a==3:
                    continue
                q = p**v * a
                k = v+2
                x = lift_root(3,p,k)
                y,z = pair(q-3,p,k)
                require((x*x+y*y+z*z-q) % p**k == 0, "lift to a line")
                # All scalar classes modulo p^2 on a line of norm q.
                for lam in range(p*p):
                    if (q*(lam*lam-1)) % p**k:
                        continue
                    require(lam in (1,p*p-1), "high valuation")
                    for b in range(1,p):
                        require(divisible_once(3*(1+p*b)**2-(lam*x)**2,p), "first case")
                        n += 1
        for serial in range(1,p):
            target = 3*(1+p*serial)**2
            for b in range(1,p):
                diff = target-3*(1+p*b)**2
                require(divisible_once(diff,p) == (b!=serial), "second case")
                n += 1
            q = target + 1
            u = lift_root(target+p,p,2)
            v,w = pair(q-target-p,p,2)
            require((u*u+v*v+w*w-q)%(p*p)==0 and divisible_once(target-u*u,p),
                    "last prime")
    return n


def controls():
    # Lowering the exponent by one fails to force the scalar modulo p^2.
    p, v = 11, 3
    q, lam = p**v, 1+p
    require((q*(lam*lam-1)) % p**(v+1)==0 and (lam*lam-1)%(p*p), "lost digit")
    # A serial number divisible by the coding prime permits the forbidden equality.
    x = lift_root(3,p,2)
    require(not divisible_once(3*(1+p*p)**2-x*x,p), "bad serial number")
    # Distinct but congruent serial numbers leave two candidates after the pack.
    b, g = 7, 11*23*47
    require(all((3*(1+p*b)**2-3*(1+p*(b+g))**2) % (p*p)==0
                for p in (11,23,47)), "short pack")
    # Omitting the exclusion of the label itself would remove the diagonal.
    require(3*17**2-17**2==17**2+17**2, "lost diagonal")


if __name__ == "__main__":
    intervals()
    ps = [p for p in range(11,241,12) if prime(p)]
    number = sum(cycle([2,3,5,7], ps[:length]) for length in range(2,len(ps)+1))
    print("Private marker comparisons passed:", number)
    print("Local divisibility tests passed:", local(ps[:6]))
    controls()
    print("Reflection intervals, exponent bounds and four broken variants checked.")
