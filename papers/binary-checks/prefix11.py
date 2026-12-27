"""Membership tests and graph bound for primitive definite binary value sets.

Run python3 -IB prefix11.py. The order classification and the cubic
cutoff are proved in the paper. Enumeration here verifies the reductions
and optimizes the probes.
"""
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run without -O.")

UNEQUAL = {
    (1, 3, 4, 7, 9): {(1, 1, 1), (1, 0, 3)},
    (1, 3, 4, 5, 9, 11): {(1, 1, 3)},
    (1, 4, 5, 6, 9): {(1, 0, 5)},
    (1, 4, 9, 10, 11): {(1, 0, 10)},
    (2, 3, 7, 8, 10): {(2, 2, 3)},
    (2, 5, 7, 8): {(2, 0, 5)},
}
BAD = set.union(*UNEQUAL.values())
TWO = {(1, 0, 1), (1, 1, 2), (1, 0, 2)}
RESIDUES = [{0, 4, u} for u in (1, 3, 5, 7)]


def values(f, stop):
    """The reduction inequality bounds the box. Both signs of x are needed."""
    a, b, c = f
    assert 0 <= b <= a <= c and a > 0
    X, Y = isqrt(2*stop//a), isqrt(2*stop//c)
    attained = {a*x*x+b*x*y+c*y*y
                for y in range(Y+1) for x in range(-X, X+1)}
    return tuple(sorted(n for n in attained if 0 < n <= stop))


def reduced(a, ceiling):
    for c in range(a, ceiling+1):
        for b in range(a+1):
            if gcd(a, b, c) == 1:
                yield a, b, c


def first_extra(A, a):
    return min((n for n in A if a*isqrt(n//a)**2 != n), default=None)


def different(first11):
    """Input is the set of members in [1,11]. This is a promise problem."""
    return tuple(sorted(set(first11))) in UNEQUAL


def decision(members, endpoint):
    """Return (ordinary, restricted, sufficient_m) from a complete prefix.

    Supply all positive members through endpoint. A None bound means no
    finite m exists. A prefix cannot validate the infinite-set promise.
    The guard detects some violations. Large inputs can be expensive.
    """
    A = tuple(sorted(set(members)))
    if not A or any(n <= 0 or n > endpoint for n in A):
        raise ValueError("Supply the nonempty set of positive values through endpoint.")
    a = min(A)
    r = first_extra(A, a)
    if r is None or endpoint < max(11, 3*r):
        raise ValueError("Extend the prefix through max(11, 3r).")
    H = max(11, 3*r)
    A = tuple(n for n in A if n <= H)
    if gcd(*A) != 1:
        raise ValueError("The prefix violates primitivity.")
    candidates = [f for f in reduced(a, r) if values(f, H) == A]
    if not candidates:
        raise ValueError("No matching reduced primitive form.")
    if different(n for n in A if n <= 11):
        return 2, 3, None
    if 1 in A and 2 in A:
        return 2, 2, 4
    residues = {n % 8 for n in A if n <= 3*r}
    j = 4 if any(residues <= R for R in RESIDUES) else 3
    upper = 4*a*r
    lam = 1 + (upper-1).bit_length()  # 1 + ceil(log2(upper))
    return j, j, 10**11 * upper**3 * lam**2 + 3


def check_table():
    seen = set()
    for P, row in UNEQUAL.items():
        a = min(P)
        r = first_extra(P, a)
        assert a <= 2 and r <= 10
        matches = {f for f in reduced(a, r) if values(f, 11) == P}
        assert matches == row
        print(P, "matches", sorted(matches))
        seen |= matches
    assert seen == BAD and len(seen) == 7
    f, g = (1, 0, 10), (1, 1, 10)
    assert values(f, 10) == values(g, 10) == (1, 4, 9, 10)
    assert different(values(f, 11)) and not different(values(g, 11))
    assert {f for f in reduced(1, 2) if 2 in values(f, 2)} == TWO


def check_residues():
    # The four residues and divisibility by 32 of 4ac-b^2 depend only
    # on a,c modulo 8 and b modulo 8 (odd b is automatically excluded).
    count = 0
    for a, b, c in product(range(8), repeat=3):
        if not (a % 2 or b % 2 or c % 2):
            continue
        residues = {n % 8 for n in (a, c, a+c+b, a+c-b)}
        assert any(residues <= R for R in RESIDUES) == ((4*a*c-b*b) % 32 == 0)
        count += 1
    assert count == 448
    print(count, "primitive residue triples at 2")


def mask(P):
    return sum(1 << (i-1) for i in P)


@lru_cache(None)
def depth(no, yes):
    if not no:
        return 0, "equal"
    if not yes:
        return 0, "unequal"
    options = []
    for i in range(11):
        n1 = frozenset(n for n in no if n >> i & 1)
        y1 = frozenset(y for y in yes if y >> i & 1)
        if not (n1 or y1) or (n1 == no and y1 == yes):
            continue
        d0, t0 = depth(no - n1, yes - y1)
        d1, t1 = depth(n1, y1)
        options.append((1 + max(d0, d1), (i+1, t0, t1)))
    return min(options, key=lambda x: x[0])


def evaluate(tree, n):
    if isinstance(tree, str):
        return tree
    i, absent, present = tree
    return evaluate(present if n >> (i-1) & 1 else absent, n)


def optimize():
    # Empty prefix via [12,1,12]. For c>11 and a<=11 use [a,1,12].
    no = frozenset(map(mask, UNEQUAL))
    yes = frozenset(mask(values(f, 11)) for a in range(1, 13)
                    for f in reduced(a, 12) if f not in BAD)
    assert not no & yes and (len(no), len(yes)) == (6, 142)
    print("Different and equal prefixes", len(no), len(yes))
    for k in range(12):
        fixed = []
        for probes in combinations(range(1, 12), k):
            M = mask(probes)
            if {n & M for n in no}.isdisjoint(y & M for y in yes):
                fixed.append(probes)
        if fixed:
            break
    assert k == 8 and (1, 2, 3, 5, 6, 7, 10, 11) in fixed
    print("Shortest fixed lists inside [1,11]", fixed)
    d, tree = depth(no, yes)
    assert d == 5
    assert all(evaluate(tree, n) == "unequal" for n in no)
    assert all(evaluate(tree, n) == "equal" for n in yes)
    print("Minimum depth", d, "tree (probe, absent, present)", tree)



def shorter(A, r):
    """Refinement in Remark 4. Caller ensures the binary-form promise."""
    H0 = max(11, 3*r-4)
    seen = {n for n in A if 0 < n <= H0}
    a = min(seen)
    if different(n for n in seen if n <= 11):
        return 2, 3
    if {1, 2} <= seen:
        return 2, 2
    if r >= 5 and a == r-1 and seen == {a, r}:
        four = (a*(3*a+4)) % 32 == 0
    else:
        four = any({n % 8 for n in seen} <= R for R in RESIDUES)
    return (4, 4) if four else (3, 3)


def check_shorter():
    count = 0
    for a in range(1, 33):
        for f in reduced(a, 32):
            a0, b, c = f
            # Find r without assuming where the first off-axis value occurs.
            endpoint = 2*c
            while True:
                A = values(f, endpoint)
                r = first_extra(A, a0)
                if r:
                    break
                endpoint *= 2
            assert c <= r
            observed = values(f, max(11, 3*r-4))
            h = 4 if (4*a0*c-b*b) % 32 == 0 else 3
            expected = (2, 3) if f in BAD else (2, 2) if f in TWO else (h, h)
            assert shorter(observed, r) == expected
            count += 1
    for t in range(1, 65):
        a = 8*t
        r = a + 1
        f, g = (a, a, r), (a, a-1, a)
        H0 = 3*r-4
        assert values(f, H0) == (a, r)
        assert values(g, H0) == (a, r, H0)
        assert shorter(values(f, H0), r) == (4, 4)
        assert shorter(values(g, H0), r) == (3, 3)
    print("Shorter bound checked on", count, "classes and 64 sharpness pairs")


def examples():
    # These are examples of the algorithm, not evidence for the classification.
    for f, target in [((1, 1, 1), (2, 3)), ((1, 1, 2), (2, 2)),
                      ((1, 0, 10), (2, 3)), ((1, 1, 10), (3, 3)),
                      ((2, 1, 2), (3, 3)), ((1, 0, 8), (4, 4))]:
        prefix = values(f, 120)
        r = first_extra(prefix, min(prefix))
        H = max(11, 3*r)
        h, hr, m = decision([x for x in prefix if x <= H], H)
        assert (h, hr) == target
        assert (m is None) == (h != hr)
        if m is not None:
            assert m >= 4
            if h > 2:
                upper = 4*min(prefix)*r
                power, bits = 1, 0
                while power < upper:
                    power *= 2
                    bits += 1
                assert m == 10**11 * upper**3 * (1+bits)**2 + 3
        print(f, "H", H, "orders", target, "m bits", m and m.bit_length())
    try:
        decision(values((2, 0, 2), 20), 20)
    except ValueError as exc:
        assert "primitivity" in str(exc)
    else:
        raise AssertionError("Imprimitive prefix accepted")


if __name__ == "__main__":
    check_table()
    check_residues()
    optimize()
    check_shorter()
    examples()
    print("PASS")
