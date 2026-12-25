"""Finite tests for the fixed-pattern criterion. Run with Python 3.11+.

All arguments about infinite sets, analytic estimates and the halting
problem are in the paper. These tests are separate from the Lean proofs.
"""

from collections import Counter
from itertools import combinations as choose, combinations_with_replacement as repeat
from itertools import product
from math import comb, isqrt


def require(expr, why):
    if not expr:
        raise ValueError(why)


def negative(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError("alteration was accepted")


def pattern(k, tamper=False):
    E, F = set(range(k)), set(range(k, 2*k))
    z = 2*k
    L = [(E-set(range(j))) | set(range(k, k+j)) for j in range(k+1)]
    D = [E-{i} | {k+i} for i in range(k)]
    A = [E-{i} | {z} for i in range(k)]
    B = [F-{k+i} | {z} for i in range(k)]
    C = [E-{i} | {k} for i in range(k)]
    if tamper:
        B[0] = B[1]
    incid = lambda a, b: Counter(a)+Counter(b)
    for i in range(k):
        require(incid(E,L[i+1]) == incid(D[i],L[i]), "diagonal")
        require(incid(D[i],B[i]) == incid(F,A[i]), "two cores")
        require(incid(A[0],C[i]) == incid(C[0],A[i]), "stars")
    groups = set(map(frozenset, L+D+A+B+C))
    require(len(groups) <= 5*k-1 and all(len(g) == k for g in groups), "count")
    require(set().union(*groups) == set(range(2*k+1)), "width")
    return groups


def failed_rows(h, k, tamper=False):
    m = (h-1)*k
    tags = [r+m*u for r in range(1,k+1) for u in range(h)
            if r != k-2 and (r != k-1 or not u)]
    # Independent DP on lifted labels. Large weights must use a multiple.
    ordinary, simple = [{0}], [{0}]+[set() for _ in range(h)]
    for _ in range(h):
        ordinary.append({(r+a) % m for r in ordinary[-1] for a in tags})
    for a in tags:
        for i in range(h,0,-1):
            simple[i].update((r+a) % m for r in simple[i-1])
    U = set(range(m))
    require(set.union(*ordinary[:h-1]) != U == set.union(*ordinary[:h]), "order")
    require(set.union(*simple[:h]) == U-{m-2} and set.union(*simple) == U, "gap")
    root = [k]*(h-3)+[k-1]*2
    require(sum(root)==m-2 and set(root)<=set(tags), "bad root")
    start = 2*h*h+100
    evens = list(range(start,start+2*(2*k+1),2))
    outputs = [[m*(i+1)]+([h-3] if h>3 else []) for i in evens]
    require(all(v%m==0 or v in tags for y in outputs for v in y), "label")
    require(all(len(y)==len(set(y))<=h and sum(y)%m!=m-2 for y in outputs), "single")
    images = set()
    for T in choose(range(2*k+1),k):
        chosen = [evens[p] for p in T]
        chosen[0] += 2 if tamper else 1
        src = root*k+[m*i for i in chosen]
        dst = [a for p in T for a in outputs[p]]
        require(sum(src)==sum(dst), "weights")
        require(len(Counter(src)-Counter(dst))>=k, "private support")
        images.add(tuple(chosen))
    require(len(images)==comb(2*k+1,k),"distinct images")
    return len(images)


def packet(h, spaced=False, tamper=False):
    # The compressed example and the separated example have the same size.
    R = 4*h*h
    J, m, H = 4*R, 4*R*h-R+1, comb(h,2)
    L = 100*h*(H+1)+1
    U = [L+sum(e*3**i for i,e in enumerate(v)) for v in product(range(2),repeat=3)]
    if spaced:
        U = [L**i for i in range(1,len(U)+1)]
    if tamper:
        U[1] = L+2
    added = [m*u+R//2 for u in U]
    rmd = {2*c for c in added}

    def member(n):
        u,a = divmod(n,m)
        return n in added or (R<=a<=J and n not in rmd) or (1<=a<R and u<=H)

    require(all(member(n) and not member(2*n) for n in added), "switch")
    require(all((y>h*x)==spaced for x,y in choose(sorted(added),2)), "spacing")
    # At raw tag sum R the only large candidates are the added labels.
    for u in U:
        require(all((x+y!=2*u) or x==y==u for x,y in repeat(U,2)), "AP")
        require(all(x+h*H<2*u or x>2*u for x in U), "one large tag")
    # All other residue routes, checked including quotient carries.
    achieved = {0}
    layers = [{0}]+[set() for _ in range(h)]
    for tag in range(R+1,J+1):
        for v in range(h,0,-1):
            layers[v].update(n+tag for n in layers[v-1])
    for v in range(1,h+1):
        lo,hi = v*(R+1)+comb(v,2), v*J-comb(v,2)
        require(layers[v]==set(range(lo,hi+1)), "consecutive lifts")
        achieved.update(layers[v])
    require(set(range(R+1,m+1))<=achieved and (h-1)*J<m, "residues")
    for a in range(1,R):
        for v in [H+1,H+2,*[2*u for u in U]]:
            tags = [J-(R-1-a)]+[J]*(h-1)
            quotients = list(range(h-1))+[v-1-comb(h-1,2)]
            labels = [m*q+b for q,b in zip(quotients,tags)]
            require(all(map(member,labels)) and len(set(labels))==h, "membership")
            require(sum(labels)==m*v+a, "carry")
    return (R-1)*(len(U)+2)

def tri(n):
    return n*(n+1)//2


def bit_dp(labels, j, cutoff, reuse=False):
    """Bit t of layer k records reachability of t using exactly k labels."""
    mask = (1 << cutoff)-1
    layers = [1]+[0]*j
    for v in labels:
        ks = range(1,j+1) if reuse else range(j,0,-1)
        for k in ks:
            layers[k] |= (layers[k-1] << v) & mask
    return layers


def cascade(j, tamper=False):
    s = j-3
    S = lambda n: sum(tri(i) for i in range(n,n+s))
    L = lambda n: S(n)+79+n+s
    U = lambda n: S(n)+tri(n)-1
    n0 = next(n for n in range(1,3*s+15) if L(n+1) <= U(n)+1)
    if tamper:
        n0 -= 1
    for n in range(n0,n0+200):
        require(L(n+1)<=U(n)+1, "intervals")
        lo,hi = S(n),S(n)+n+s
        require(79<=L(n)-hi and U(n)-lo<tri(n) and hi>lo, "two lifts")
    return L(n0)


def triangular_table():
    start = [cascade(j) for j in range(4,17)]
    top = max(start)
    labels = [tri(i) for i in range(isqrt(2*top)+1) if tri(i)<top]
    layers = bit_dp(labels,16,top)
    last = []
    for j,L in enumerate(start,4):
        missing = ((1<<L)-1) & ~layers[j]
        last.append(missing.bit_length()-1)
        require(not(layers[j] & ((1<<comb(j+1,3))-1)),"minimum")
    require(last==[51,51,72,97,145,187,239,314,387,486,564,709,859], "last")
    require(start[0]==215, "four threshold")
    naive = {sum(y) for y in choose([tri(i) for i in range(21)],4) if sum(y)<215}
    require(naive=={i for i in range(215) if layers[4]>>i & 1}, "enumeration")
    # Checks only the indicated initial interval for the external three-square result.
    require([i for i in range(top) if not(layers[3]>>i & 1)] ==
            [0,1,2,3,5,6,8,12,15,20,23,33,78], "small three-term exceptions")
    print("Triangle minima checked for j=4..16. Last misses", last)
    print("Three distinct triangular numbers tested through", top-1)


def residue(m, tags, extras, distinct):
    tags = sorted(tags)
    if not distinct:
        extras = [x+m*v for x in extras for v in range(m)]
    caps = [set() for _ in range(m)]
    caps[0] = {0}
    for x in extras:
        for i in range(m-1,0,-1):
            caps[i].update((x+r)%m for r in caps[i-1])
    tab = [None]*m
    for i,rs in enumerate(caps):
        for j in range(3,m+3-i):
            for f in repeat(tags,j):
                for r in rs:
                    q=(sum(f)+r)%m
                    tab[q] = min(tab[q] or m+3,i+j)
    return tab


def ray_check(m, tags, extras, N):
    rays = {b+m*tri(i) for b in tags for i in range(1+isqrt(2*N//m)) if b+m*tri(i)<N}
    require(not(set(extras)&rays), "extra intersection")
    for distinct in (False,True):
        predicted = residue(m,tags,extras,distinct)
        dp = bit_dp(sorted(rays|set(extras)),m+2,N,not distinct)
        for i,expected in enumerate(predicted):
            mask = sum(1<<n for n in range(N//2+i-(N//2)%m,N,m) if n>=N//2)
            cum=0
            found=None
            for k,layer in enumerate(dp):
                cum |= layer
                if cum&mask==mask:
                    found=k
                    break
            require(found==expected,"finite residue check %r" % ((m,i,tags,extras,distinct,found,expected),))
    return 2*m


def aligned(b, tamper=False):
    N = 8192
    # Maximal aligned alphabet for the indicated residues at levels 0 and above.
    def good(x):
        if x%4:
            return x%8==(1+2*b)%8
        while x%4==0:
            x//=4
        return x%8==1
    A = [v for v in range(1,N) if good(v)]
    counts=bit_dp(A,4,N,reuse=tamper)
    reach=counts[1]|counts[2]|counts[3]|counts[4]
    for v in [4**i for i in range(7) if good(4**i)]:
        for j in (3,7,11):
            if j*v<N:
                require(not (reach>>(j*v) & 1), "simple cost floor")
    X=[i*i+2*b*(i%2) for i in range(1,1+isqrt(N)) if i*i+2*b*(i%2)<N]
    require(set(X)<=set(A), "aligned subclass")
    lo=max(6*b,1)
    reach=0
    for level in bit_dp(X,4,N,True):
        reach|=level
    require(reach>>lo == (1<<(N-lo))-1, "shifted ordinary reach")


if __name__ == "__main__":
    total = sum(len(pattern(k)) for k in range(2,81))
    tests = sum(failed_rows(h,k) for k in range(4,9) for h in range(3,k))
    print("Group identities",total,"groups. Failed-row displays",tests,"groups")
    print("Compressed and spaced residue routes",sum(packet(h,s) for h in range(2,10) for s in (False,True)))
    triangular_table()
    cases=[(1,[0],[]),(2,[0],[]),(2,[0],[1]),(3,[0],[1]),(3,[0,1],[]),
           (4,[0,2],[5]),(4,[1],[]),(5,[0],[1,2,6,11,16]),
           (5,[0],[1,2,6,11,16,7]),(6,[1,3,5],[2,4])]
    print("Finite ray comparisons",sum(ray_check(*c,20000) for c in cases))
    for b in range(12):
        aligned(b)
    print("Twelve shifted alphabets and their maximal aligned supersets")
    negative(lambda:pattern(3,True))
    negative(lambda:failed_rows(3,4,True))
    negative(lambda:packet(3,False,True))
    negative(lambda:cascade(4,True))
    negative(lambda:aligned(0,True))
    print("PASS five deliberately altered cases rejected")
