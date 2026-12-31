#!/usr/bin/env python3
"""Finite checks for the star construction. Python 3.11+, standard library.

The small columns are computed from the actual summands through a stated
cutoff. The large digital examples use exact residue-two membership tests
at the queried integers. A finite pool is used for each upper-bound test.
These computations do not establish the general order or threshold theorems.
Run with python3 checks/lens-star.py. No files or network access are required.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations as choose, combinations_with_replacement as repeat
from math import comb


def check(ok, context):
    if not ok:
        raise ValueError(context)


def weights(labels):
    return {a + b for a, b in choose(labels, 2)}


def cliques(W):
    """Enumerate nonnegative a<b<c<d with all six weights in W.

    Opposite edges have equal total s. Their smaller weights are a+b,
    a+c, min(a+d,b+c), strictly increasing. Try both orientations of
    the third pair, including equality. No uniqueness of witnesses is used.
    """
    if len(W) < 5:
        return
    groups = defaultdict(list)
    for x, y in repeat(sorted(W), 2):
        groups[x + y].append(x)
    for s, low in groups.items():
        for u, v, p in choose(low, 3):
            for w in {p, s - p}:
                a, odd = divmod(u + v - w, 2)
                if odd or a < 0:
                    continue
                b, c = u - a, v - a
                d = s - a - b - c
                if a < b < c < d:
                    yield (a, b, c, d)


def search_controls():
    for X in choose(range(8), 5):
        W = weights(X)
        direct = {Y for Y in choose(range(max(W) + 1), 4) if weights(Y) <= W}
        check(set(cliques(W)) == direct, ("search", X))
    ap = (3, 6, 9, 12)
    W = weights(ap)
    check(len(W) == 5 and ap in cliques(W), "repeated opposite weight")
    check(all(not list(cliques(W - {w})) for w in W), "lost a necessary weight")
    for summands in choose(range(1, 9), 4):
        levels, _, _, C = extend(([1, 0, 0, 0, 0], 1, 0, 0), summands, (1 << 33) - 1)
        for k, bits in enumerate(levels):
            direct = {sum(S) for S in choose(summands, k)}
            check(bits == sum(1 << x for x in direct), ("bit sums", summands, k))
        direct = {2 * a + b for a in summands for b in (0,) + summands}
        check(C == sum(1 << x for x in direct), ("bit collisions", summands))


def label(i):
    """The residue-two total at index i. Actual tags have residue one."""
    return 3 * i + 2


def core(n):
    return tuple(map(label, range(n)))


def starts(n, t):
    """Five consecutive labels starting at i give four vertices in progression."""
    for i in range(1, n - 4):
        f = label(i)
        if (t + f) % 2:
            v = (t + f - 3) // 2
            yield i, (v, v + 3, v + 6, v + 9)


def window_check(n, r):
    """Certify disjoint usable windows, allowing 2r+3 missing core labels.

    For t=3u+2 the four indices start at (u+i-1)/2. A forbidden multiple
    of M occurs only at u = 1-i-2j mod 2M, j=0..3. Check all these phases.
    For the other phases, or t outside residue two, only parity matters.
    """
    M = 200 * n
    phases = {(1 - i - 2 * j) % (2 * M) for i in range(1, n - 4) for j in range(4)}
    minimum, worst = n, 0
    for t in [3, 6] + [label(2 * M + u) for u in sorted(phases)]:
        end = blocked = count = 0
        for i, Y in starts(n, t):
            if any(v % (3 * M) == 2 for v in Y):
                blocked += 1
            elif i > end:
                count += 1
                end = i + 4
        minimum, worst = min(minimum, count), max(worst, blocked)
    check(minimum > 2 * r + 3 and worst == 4, ("windows", n, r, minimum, worst))
    return minimum


def extend(state, values, mask):
    """Bit i records a represented total i. Update by new, distinct summands."""
    V, A, doubles, C = state
    V = V.copy()
    for a in values:
        for j in (4, 3, 2, 1):
            V[j] |= (V[j - 1] << a) & mask
        A |= 1 << a
        # A includes the optional zero. The new repeated term can be a,
        # or a can be the new singleton beside a previously repeated term.
        C |= ((A << (2 * a)) | (doubles << a)) & mask
        doubles |= (1 << (2 * a)) & mask
    return V, A, doubles, C


def has(bits, value):
    return bool((bits >> value) & 1)


def challenge_check(n, J, C, V, cap):
    """Test a losing set and every threshold-size subset of a three-point extension."""
    X = core(n) + tuple(map(label, J))
    high = label(34 * n)
    exterior = (3, high, label(2 * 200 * n))
    check(all(has(C, x) for x in X + exterior), "challenge outside C")
    # Weights of X are 1 mod 3, forcing every vertex to be 2 mod 3.
    # Drop weights below the first two available distinct such vertices.
    bound = label(n) + label(n + 1)
    check(has(V, label(n)) and has(V, label(n + 1)), "first available vertices")
    check(not list(cliques({w for w in weights(X) if w >= bound})), "lower bound")
    pool = X + exterior
    witnesses = []
    for t in exterior:
        for i, Y in starts(n, t):
            labels = X[i:i + 5]
            check(weights(Y) == {t + x for x in labels}, ("star", t, i))
            check(max(Y) <= cap, "vertex lookup outside prefix")
            if all(has(V, y) for y in Y):
                witnesses.append({t, *labels})
    for omitted in choose(pool, 2):
        check(any(Z.isdisjoint(omitted) for Z in witnesses), ("pool", n, J, omitted))

    # For the initial choices of J, exhaust every clique on X plus high.
    # Each used weight must have a unique witness, all sharing high.
    if J != tuple(range(n, n + len(J))):
        return 0
    if len(J) == 3:
        check(all(has(V, x) for x in X[-3:] + (high,)), "four-original control")
        return 0
    sources = defaultdict(list)
    for x, y in choose(X + (high,), 2):
        sources[x + y].append((x, y))
    check(max(sources) <= cap, "weight lookup outside prefix")
    V &= (1 << (max(sources) + 1)) - 1
    count, minimum = 0, len(X) + 1
    for Y in cliques({w for w in sources if w >= bound}):
        if not all(has(V, y) for y in Y):
            continue
        needed = set()
        for w in weights(Y):
            pairs = sources[w]
            check(len(pairs) == 1 and high in pairs[0], ("non-star weight", Y, w))
            needed.update(pairs[0])
        minimum = min(minimum, len(needed))
        count += 1
    check(count and minimum == 6, ("minimum support", n, J, count, minimum))
    return count


def prefix_check(n):
    """P={2}, Q={1,2}, all eight choices of J. Rank one on one address."""
    M = 200 * n
    cap = label(2 * M + 12 * n)
    mask = (1 << (cap + 1)) - 1
    I = set(range(1, n)) | set(range(2 * n, cap // 3 + 1))
    I.remove(2 * M - n)
    for q in (1, 2):
        I.difference_update(range(q * M - 8 * n + 1, q * M - n))
    A = {3 * a for a in I} | {1} | {3 * a + 1 for a in range(n, 4 * n + 1)}
    base = extend(([1, 0, 0, 0, 0], 1, 0, 0), sorted(A), mask)
    late = label(2 * M)
    missing = sum(1 << x for x in core(n) + (late,))
    # Restore a single summand from either column and recompute its effect.
    for offset in (n, n + 1):
        changed = extend(base, [3 * (2 * M - offset)], mask)
        check(has(changed[0][3], late), ("failed repair", offset))
    counts, multiplicities = [], []
    for k in range(4):
        for J in choose(range(n, n + 3), k):
            levels, summands, doubles, C = extend(base, [3 * j for j in J], mask)
            V = levels[0] | levels[1] | levels[2] | levels[3]
            check(V ^ mask == missing and V | C == mask, ("V,F", n, J))
            check(not has(summands | doubles | levels[2], late), "two-term control")
            check((V | levels[4]) >> label(n) == mask >> label(n), "four-term coverage")
            check(C ^ base[3] == sum(1 << label(j) for j in J), ("collision change", J))
            check(has(summands, 3 * (M - n)) and not has(summands, 3 * (M - n - 1)),
                  "partial deletion at address one")
            # With 2,3 the first two collisions and 4 absent, 6 is impossible.
            # Three fixed first summands already witness every required sum.
            check(C & 31 == 12, "first collisions")
            support = 0
            for a in (2, 3, 7):
                check(has(C, a), ("absent anchor", a))
                support |= (C ^ (1 << a)) << a
            check(support & mask == (mask ^ 127) | (1 << 5), "pair support")
            s = 3 * n + 10
            rc = sum(has(C, a) and has(C, s - a) for a in range((s + 1) // 2))
            check(rc + 2 - n % 2 == n + k + 1, ("multiplicity", n, J, rc))
            multiplicities.append(rc)
            count = challenge_check(n, J, C, V, cap)
            if count:
                counts.append(count)
    # The entire F wins, while its n-element core loses (J empty above).
    # Thus b=n in the bound b+1 <= mu <= b+4 for these common failures.
    check(any(all(has(V, v) for v in Y) for _, Y in starts(n, late)), "F should win")
    check(len(counts) == 3 and len(set(multiplicities)) == 4, "incomplete tests")
    print(f"n={n} cutoff={cap} choices=8 |F|={n+1} b={n} r_C={multiplicities} "
          f"minimum support 6 for k=0,1,2 (admissible cliques {counts})")


def cells(r):
    a, result = 1, []
    for _ in range(r + 1):
        b = a + 3
        result.append(tuple(34 * (32**b + 32**(a + j)) for j in range(3)))
        a = b + 2
    return result


def zero_entries(P, sparse):
    # All queried weights are multiples of 17. Filler plus filler or a
    # shifted point cannot contribute in this residue (checked below).
    D = weights(sparse)
    return {(y, t) for y, t in choose(sorted(P), 2) if y + t in D
            if any(x + y + z < t for x in P | {0} if x < y for z in P if y < z < t)}


def digital_check(r):
    """Check a completion and a matching triangular minor on a finite section."""
    n = 12 * r + 33
    M = 200 * n
    blocks = cells(r)
    P = set().union(*blocks)
    K = P - set(blocks[-1])
    S = {v for block in blocks[:-1] for v in block[:2]}
    check(len({sum(t) for t in repeat(P | {0}, 6)}) == comb(len(P) + 6, 6), "B6")
    fill = {4, 6, 9, 10, 12, 14}
    check({(x + y) % 17 for x in fill for y in fill} == set(range(1, 17)), "filler")
    check(not fill.intersection({0, 1, 16}), "filler crossing")
    shifts = {p + d for p in K for d in (-1, 1)}
    target = {p + q for p in K for q in K}
    for size in range(len(K) + 1):
        for subset in choose(K, size):
            projected = {w for w in weights(shifts.union(subset)) if w % 17 == 0}
            check(projected == target, ("mask", r, subset))

    Q = shifts | S
    Z = zero_entries(P, Q)
    color = {p: i % r for i, block in enumerate(blocks) for p in block}
    # Equality of colors gives an admissible matrix with r row types.
    minor = [block[0] for block in blocks]
    check(all(color[y] != color[t] for y, t in Z), "completion")
    check(all(pair in Z for pair in choose(minor[:-1], 2)), "triangular minor")
    more = zero_entries(P, Q.union(blocks[-1]))
    check(Z < more and all(pair in more for pair in choose(minor, 2)), "tail extension")

    def index(i, sparse):
        if i < 2 * n:
            return 0 < i < n  # J empty
        address = (i + M - 1) // M
        offset = M * address - i
        if offset == n:
            return address not in P
        if n < offset < 8 * n:
            return address not in sparse and address % 17 not in fill
        return True

    # These challenges have all labels 2 mod 3. Test large vertices from
    # the actual distinct tag offsets, without calling the predicted F.
    marks = [0, *range(n, 4 * n + 1)]
    offsets = weights(marks)
    check(offsets == set(range(n, 8 * n)), "distinct tag offsets")

    @cache
    def vertex(x, extended=False):
        check(x % 3 == 2, ("unexpected residue", x))
        u = x // 3
        sparse = Q.union(blocks[-1]) if extended else Q
        return any(u == d or index(u - d, sparse) for d in offsets)

    def line(p):
        return label(M * p)

    check(all(vertex(line(p)) == (p not in S) for p in P), "mask vertices")
    check(all(not vertex(line(p), True) for p in blocks[-1]), "new failures")
    check(all(vertex(line(p), True) == vertex(line(p)) for p in K), "old vertices")
    late = tuple(map(line, sorted(S)))
    extras = tuple(line(max(P) * 20**j) for j in range(1, 4))
    outside = late + extras
    check(all(index(x // 3, Q) for x in outside), "missing repeated-tag collision")
    check(all(vertex(x) for x in extras), "large extras")
    check(not any(vertex(x) for x in core(n)), "core failures")

    # Exhaust all four-label supports in the n+2r+3 example. With at most
    # one exterior label only three edges can reach the minimum viable sum.
    lower = label(n) + label(n + 1)
    check(max(weights(core(n))) < lower, "core bound")
    checked = comb(n, 4) + comb(n, 3) * len(outside)
    for k in (2, 3, 4):
        for outer in choose(outside, k):
            for inner in choose(core(n), 4 - k):
                W = {s for s in weights(inner + outer) if s >= lower}
                check(not any(all(map(vertex, Y)) for Y in cliques(W)),
                      ("unexpected four-label win", r, inner, outer))
                checked += 1
    check(checked == comb(n + 2 * r + 3, 4), "incomplete support search")
    # Positive control. Admit the third point of the first cell as an
    # extra challenge label. A four-label solution now exists with 2.
    added = line(blocks[0][2])
    check(index(added // 3, Q), "added point is not a collision")
    W = weights((2, late[0], late[1], added))
    check(any(all(map(vertex, Y)) for Y in cliques(W)), "failed extra-point control")
    print(f"n={n} rank={r} masks={2**len(K)} four-label losses={checked} "
          f"disjoint windows>={window_check(n, r)} tail minor={r+1}")


def large_rank_control():
    """Dropping the size condition would predict a false small threshold.

    Use n=19 and P=Q on twelve cells. Two failed labels per cell and
    three extra collisions lose even with unrestricted witness support.
    """
    n, r = 19, 12
    M = 200 * n
    blocks = cells(r)[:r]
    P = set().union(*blocks)
    Z = zero_entries(P, P)
    check(all(pair in Z for pair in choose([b[0] for b in blocks], 2)), "large minor")
    rows = {label(M * p) for b in blocks for p in b[:2]}
    extras = {label(M * max(P) * 20**j) for j in range(1, 4)}
    # All labels are repeated-1 collisions. Their multiple indices are
    # positive multiples of M, outside every deletion interval.
    offsets = weights([0, *range(n, 4 * n + 1)])
    check(offsets == set(range(n, 8 * n)), "fully deleted distinct offsets")
    deleted = {M * p - d for p in P for d in range(n, 8 * n)}
    check(all(x // 3 - d in deleted for x in rows for d in offsets), "control rows")
    check(all(x // 3 not in deleted for x in rows | extras), "control collisions")
    X = rows | extras
    check(len(X) == 2 * r + 3 > n + 4, "control size")
    # Allow every nonnegative vertex except the explicitly failed rows.
    count = 0
    for Y in cliques(weights(X)):
        check(rows.intersection(Y), ("large-rank loss", Y))
        count += 1
    check(count >= comb(len(X), 4), "missed some raw cliques")
    print(f"n={n} rank minor={r} unrestricted losing size={len(X)} raw cliques={count}")


if __name__ == "__main__":
    search_controls()
    for n in (45, 46):
        prefix_check(n)
    for r in (1, 2, 3):
        digital_check(r)
    large_rank_control()
    print("Finite checks passed.")
