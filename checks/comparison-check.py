"""Independent finite checks for papers/comparison.tex.

The graph test enumerates triangles by incident weights. It tests *all*
possible fourth vertices above the smallest one, without assuming the
six witnessing label pairs come from a single quartet. Python 3.10+.
"""
from itertools import combinations as choose
from collections import Counter


def has_clique(X, holes):
    """For three vertices a,b,c the weights give 2a=(a+b)+(a+c)-(b+c)."""
    P = {x+y for x, y in choose(X, 2)}
    possible = {(r+s-t)//2 for r, s in choose(P, 2) for t in P
                if r+s >= t and (r+s-t)%2 == 0}
    for a in possible-holes:
        neighbors = sorted({r-a for r in P if r > 2*a} - holes)
        for i, b in enumerate(neighbors):
            common = [c for c in neighbors[i+1:] if b+c in P]
            if any(c+d in P for c, d in choose(common, 2)):
                return True
    return False


def reflected(X, holes):
    """Check all six equalities for this quartet."""
    r = sum(X)
    if r % 2:
        return False
    V = [r//2-x for x in X]
    if min(V) < 0 or holes.intersection(V):
        return False
    assert len(set(V)) == 4
    for i, j in choose(range(4), 2):
        assert V[i]+V[j] == sum(X[h] for h in range(4) if h not in (i, j))
    return True


def verify(t):
    M = 3*16**(2*t+2)
    G = {M+48*16**i for i in range(2*t)}
    B = {M+48+48*j for j in range(2*t-1)} | {max(G)}
    assert (min(B),max(B)) == (min(G),max(G))
    assert len(B) == len(G) == 2*t
    p = M+65
    shared = []
    for C in (G, B):
        holes = {2} | {b+17 for b in C}
        for U in (C, G | B):
            omissions = {b+d for b in U for d in (3,6,12 if b in C else 18)}
            assert len(omissions) == 3*len(U)
            assert all(b+15 not in omissions for b in U)
            marks = {a+d for a in omissions if a-3 in omissions for d in (9,10,11)}
            assert marks == {b+d for b in U for d in (15,16,17)}
            # At large totals of residue 2, the three tag pairs are exhaustive.
            assert {z for z in marks if z%3==2 and all(z-h in omissions for h in (5,11,14))} == holes-{2}
            distances = {b-M for b in marks}
            k = max(sum(d <= y <= 8*d for d in distances) for y in distances)
            if U == C:
                assert len(marks) == 6*t
                assert (k == 3 if C == G else 3*t <= k <= 6*t)
            else:
                shared.append((marks,omissions))
        large = []
        last = 2*M
        for _ in range(3):
            last = 18*(5*last//18 + 1)
            large.append(last)
        if C == G:
            X = {b+17 for b in sorted(G)[:3]} | {2} | set(large)
            assert len(X) == 7
            assert all(reflected(q, holes) for q in choose(holes-{2},4))
            assert max(Counter(sum(q) for q in choose(holes-{2},2)).values()) == 1
        else:
            X = {p+96*j for j in range(t)} | {2} | set(large)
            assert len(X) == t+4
            # Every (t+1)-set of high failures gives at least one reflected quartet.
            for S in choose(holes-{2},t+1):
                assert any(reflected(q,holes) for q in choose(S,4))
        assert not has_clique(X,holes)
        assert has_clique(X | {last*6},holes)
        assert has_clique(X,set())
    (m1,o1),(m2,o2) = shared
    assert m1 == m2
    delta = 0
    for u in sorted(o1|o2):
        delta += int(u in o1)-int(u in o2)
        assert abs(delta) <= 1
    assert delta == 0
    print("PASS t =",t,"common marks",len(m1),"lower witnesses",7,t+4)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for t in range(4,9):
        verify(t)
