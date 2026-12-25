#!/usr/bin/env python3
"""Check positive Hausdorff variation with exact dyadic arithmetic, no packages."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random


def observe(A, h, m, d, defect=""):
    """Read the input as elements. Compute column values via elementary polynomials.
    The j-th row uses only degrees 0,...,h. Output is scaled by 2**(d*m*max(h,1)).
    """
    base = m * max(1, h)
    cols = []
    for j in range(1, d + 1):
        p = [1] + [0]*h
        for a in A:
            if a > m:
                continue
            order = range(1, h + 1) if defect == "ascending" else range(h, 0, -1)
            for i in order:
                p[i] += p[i - 1] << (j * (m - a))
        ways = sum(v << (j * (base - m * i)) for i, v in enumerate(p))
        geo = sum(1 << (j * (base - i)) for i in range(m + 1))
        cols.append((geo - ways) << ((d - j) * base))
    cells = []
    for k in range(d, 0, -1):
        cells.append(cols[-1] * (1 if defect == "choose" else comb(d, k)))
        cols = [(y - x if defect == "sign" else x - y)
                for x, y in zip(cols, cols[1:])]
    return cells[::-1], 1 << (d * base)


def direct(A, h, m, d):
    """Independent enumeration of subsets and integer binomial probabilities."""
    base = m * max(1, h)
    diff = Counter(range(m + 1))
    for k in range(h + 1):
        diff.subtract(sum(S) for S in combinations([a for a in A if a <= m], k))
    cells = [comb(d, k) * sum((v * ((1 << n) - 1)**(d - k)) << ((base - n) * d)
                             for n, v in diff.items() if v)
             for k in range(1, d + 1)]
    holes = [n for n, v in diff.items() if v == 1]
    return cells, holes


def check(A, h, m, d, stats):
    actual, denom = observe(A, h, m, d)
    expect, holes = direct(A, h, m, d)
    assert actual == expect
    total = sum(v for v in actual if v > 0)
    assert total <= denom * len(holes)
    nxt, den2 = observe(A, h, m, d + 1)
    assert total * den2 <= denom * sum(v for v in nxt if v > 0)
    # Deleting one random trial maps the degree d+1 signed cells to degree d.
    for k in range(1, d + 1):
        assert ((d+1-k)*nxt[k-1]+(k+1)*nxt[k])*denom == (d+1)*actual[k-1]*den2
    for K in range(m + 1):
        F = sum(n <= K for n in holes)
        # 16(2 + exp(2)) < 151
        assert d * (F * denom - total) <= 151 * 4**K * denom
        assert 2**K * (total - F * denom) <= d * denom
    stats["cases"] += 1
    stats["cells"] += d
    for defect in ("ascending", "choose", "sign"):
        if observe(A, h, m, d, defect)[0] != expect:
            stats[defect] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    stats = Counter()
    for m in range(8):
        for mask in range(2**(m+1)):
            A = [a for a in range(m+1) if mask >> a & 1]
            for h in range(5):
                check(A, h, m, (m+mask+3*h) % 12, stats)
    rng = Random(338)
    for _ in range(140):
        m, h, d = rng.randrange(3, 32), rng.randrange(1, 7), rng.randrange(1, 30)
        A = rng.sample(range(m+10), rng.randrange(15))
        check(A, h, m, d, stats)
    for h in (2,3,4):
        for d in (1,4,8,16,24,32,49):
            check([i*i for i in range(1,8)], h, 49, d, stats)
            check([i*(i+1)//2 for i in range(1,11)], h, 49, d, stats)
    assert min(stats[k] for k in ("ascending", "choose", "sign")) > 1000
    print("Exact rational checks", stats["cases"], "prefixes and parameters,", stats["cells"], "cells")
    print("Altered recurrences detected", *(k + "=" + str(stats[k]) for k in ("ascending", "choose", "sign")))


if __name__ == "__main__":
    main()
