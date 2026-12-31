#!/usr/bin/env python3
"""Finite rank examples, using only Python 3.11+ and exact integers.

For m=2r, r=1..4 and every s=1..r, recover the data from the deletions,
check all prefix rank certificates, and search for four-cliques by weights.
The search pool consists of the m+1 missing labels and four large collisions.
We test every quartet of missing labels, a losing challenge with three extras,
and every challenge of size 2s+5 in the pool. This is not a test of all bases
or of arbitrarily large collision labels.
"""

from itertools import combinations as choose, combinations_with_replacement as repeat, product
from math import comb


def check(ok, message):
    if not ok:
        raise ValueError(message)


def line(p):
    return 600 * p + 2


def weights(xs):
    return {a + b for a, b in choose(xs, 2)}


def deleted(P, Q, H):
    return ({200 * p - k for p in P for k in (1, 5)}
            | {200 * q - 4 for q in Q}
            | {200 * h - k for h in H for k in (0, 1, 2, 4, 5, 8)})


def recover(holes):
    # Every test has a missing index of the form 200n-k with 0 <= k < 200.
    candidates = {(x + 199) // 200 for x in holes}
    H = {p for p in candidates if 200 * p in holes}
    P = {p for p in candidates - H if 200 * p - 1 in holes}
    Q = {p for p in candidates - H if 200 * p - 4 in holes}
    return P, Q, H


def represented(n, holes, distinct=True):
    """Test membership using the actual summands 1,4,13 and 3B."""
    m, residue = divmod(n, 3)
    if residue == 2:  # exactly two tags and optionally one multiple
        pairs = choose if distinct else repeat
        return any(n == a + b or (n > a + b and (n - a - b) // 3 not in holes)
                   for a, b in pairs((1, 4, 13), 2))
    # Use 0 or the tag 1, then at most two distinct multiples.
    if m in holes:
        check(any(2 * a < m and a not in holes and m - a not in holes
                  for a in range(1, 6)), ("missing explicit witness", n))
    return True


def clique_weights(pool, holes):
    """Exhaust all a<b<c<d. The six weights need not be distinct."""
    W = weights(pool)
    found = set()
    for x, y, z in choose(sorted(W), 3):  # a+b, a+c, b+c
        a, odd = divmod(x + y - z, 2)
        b, c = x - a, y - a
        if odd or a < 0 or not a < b < c:
            continue
        for w in W:  # a+d
            d = w - a
            if d > c and b + d in W and c + d in W:
                if all(represented(v, holes) for v in (a, b, c, d)):
                    found.add(frozenset((x, y, z, w, b + d, c + d)))
    return found


def zeros(P, D, E):
    """Upper triangular prescribed zeros from the two sumsets."""
    L = P | {0}
    doubled = {2 * e for e in E}
    return {(y, t) for y, t in choose(sorted(P), 2) if y + t in D
            if any(x + z < t - y or x + z + y + t in doubled
                   for x in L if x < y for z in L if y < z < t)}


def rank(rows):
    """Binary Gaussian elimination on bit rows."""
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length()
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def certificates(P, Z, s):
    ps = sorted(P)
    expected = {(y, t) for i, y in enumerate(ps[:2*s]) for t in ps[i+2:2*s]}
    check(Z == expected, ("zero pattern", Z ^ expected))
    color = {p: i // 2 if i < 2*s else 0 for i, p in enumerate(ps)}
    for length in range(len(ps) + 1):
        prefix = ps[:length]
        rows = [sum(1 << j for j, t in enumerate(prefix) if color[y] == color[t])
                for y in prefix]
        check(all((rows[i] >> i) & 1 for i in range(length)), "diagonal")
        check(all((rows[i] >> j) & 1 == 0 for i, y in enumerate(prefix)
                  for j, t in enumerate(prefix) if (y, t) in Z), "color completion")
        # Every legal completion has a unit lower triangular minor here.
        minor = prefix[:2*s:2]
        check(all(edge in Z for edge in choose(minor, 2)), "triangular witness")
        check(rank(rows) == len(minor) == min(s, (length + 1) // 2), "rank")
    if len(ps) <= 4:
        # Enumerate even the nonsymmetric completions. Independently measure
        # dimension by counting all XORs of subsets of the rows.
        options = [[bits for bits in range(1 << len(ps)) if (bits >> i) & 1
                    and all(not (bits & (1 << j)) for j, t in enumerate(ps) if (y, t) in Z)]
                   for i, y in enumerate(ps)]

        def span_size(matrix):
            span = {0}
            for row in matrix:
                span |= {row ^ v for v in span}
            return len(span)

        check(min(map(span_size, product(*options))) == 1 << s, "exhaustive minrank")


def example(r, s):
    m = 2 * r
    labels = [0] + [32**(2*m) + 32**(2*i+1) for i in range(m)]
    check(len({sum(t) for t in repeat(labels, 6)}) == comb(m + 6, 6), "B6")
    prefix = labels[:2*s+1]
    quartets = list(choose(labels, 4))
    blocked = set(choose(prefix, 4))
    midpoint = {T: sum(T) // 2 for T in quartets}
    refs = {midpoint[T] - v for T in quartets for v in T}
    check(len(refs) == 4 * len(quartets) and not refs.intersection(labels)
          and all(v > 0 and v % 16 == 0 for v in refs), "reflections")
    # A replacement is 1 mod 16, irrespective of its parity.
    marks = {midpoint[T] - max(T) + int(T not in blocked) for T in quartets}
    check(len(marks) == len(quartets) and not marks.intersection(labels), "marks")
    holes = deleted(labels[1:], labels[1:], marks)
    P, Q, H = recover(holes)
    check(P == Q == set(labels[1:]) and H == marks, "column recovery")
    check(all(not represented(line(h), holes, False) for h in H), "ordinary holes")
    D, E = weights(Q), {h + p for h in H for p in P | {0}}
    check({T for T in quartets if midpoint[T] in E} == blocked, "mixed support")
    Z = zeros(P, D, E)
    certificates(P, Z, s)

    missing = list(map(line, labels))
    check(all(represented(x, holes, False) and not represented(x, holes)
              for x in missing), "collision failures")
    pool = missing.copy()
    for _ in range(4):
        b = 5 * max(pool) + 1
        while b in holes:
            b += 1
        pool.append(9 * b)  # 3b + 3b + 3b
    extras = pool[len(missing):]
    candidates = clique_weights(pool, holes)

    def wins(xs):
        W = weights(xs)
        return any(required <= W for required in candidates)

    check(all(wins(map(line, T)) == (T not in blocked) for T in quartets), "quartets")
    losing = list(map(line, prefix)) + extras[:3]
    check(not wins(losing), "three extras should lose")
    check(all(wins(X) for X in choose(pool, 2*s+5)), "upper bound on the pool")
    # Negative controls. Corrupt an actual marker and recompute from scratch.
    if blocked:
        T = min(blocked)
        h = midpoint[T] - max(T)
        mutated = deleted(P, Q, (H - {h}) | {h + 1})
        check(clique_weights(losing, mutated), "moving a blocker should repair the loss")
        check(zeros(P, D, set()) != Z, "ignoring E should change the rank certificate")
    if s < r:
        T = max(set(quartets) - blocked)
        h = midpoint[T] - max(T)
        mutated = deleted(P, Q, (H - {h + 1}) | {h})
        check(not clique_weights(list(map(line, T)), mutated), "false blocker should kill a win")
    print(f"m={m} s={s} H={len(H):3} zeros={len(Z):2} rank={s} "
          f"loss={len(losing)} wins[{2*s+5}]={comb(len(pool), 2*s+5)}")


def periodic(b, s):
    """Section 8. Every head and every period through b=3.

    Only residues adding to zero are relevant to the matrix. Omitting
    the filler when searching for a winning quartet enlarges V, so a
    negative result still certifies loss in the actual basis.
    """
    R = {2, 3, 5, 7, 8, 9, 10, 12, 13, 14, 21}
    check({(i+j) % 32 for i in R for j in R} == set(range(1, 32)), "sum residues")
    check(not R & {0, 1, 16, 17, 31}, "unavailable residues")
    U = 32**(4*b)
    K = [U + 32**(2*i+1) for i in range(2*b)]
    tail = [U + 32**(2*(2*b+i)+5) for i in range((2*s+1)*b)]
    P = set(K + tail)
    head = [0] + K
    H = {sum(T)//2 - max(T) + int(max(T) > K[2*s-1]) for T in choose(head, 4)}
    check(max(H, default=0) < 3*U and max(K) < 10000*U < min(tail), "local cut")
    base = {p+j for p in K for j in (-1, 1)}
    check(not H & (P | base), "columns")
    E = {h+y for h in H for y in P | {0}}
    good = 0
    for word in range(1 << (3*b)):
        S = {v for i, v in enumerate(K) if word & (1 << i)}
        S.update(v for i, v in enumerate(tail) if word & (1 << (2*b+i % b)))
        Q = base | S
        D = {w for w in weights(Q) if w % 32 == 0}
        Z = zeros(P, D, E)
        head_zeros = {(i,j) for i,j in Z if j in K}
        certificates(set(K), head_zeros, s)
        if word >> (2*b):
            j = min(i for i, v in enumerate(tail) if v in S)
            minor = tail[j::2*b]
            check(len(minor) == s+1 and all(e in Z for e in choose(minor, 2)), "tail rank")
        else:
            check(Z == head_zeros, "rank through the empty period")
            check(D == {x+y for x in K for y in K}, "masked sums")
            good += 1
        if set(K) <= S:
            holes = deleted(P, Q, H)
            extras = [1800*a*U for a in (5, 30, 180)]
            lost = [line(v) for v in head[:2*s+1]] + extras
            check(max(lost) < line(10000*U), "extras under cutoff")
            check(all(200*a*U not in holes for a in (5, 30, 180)), "repeated extras")
            check(not clique_weights(lost, holes), "sharp local threshold")
    check(good == 1 << (2*b), "answer count")
    print(f"period={b} head rank={s} good={good} bad={(1 << (3*b))-good}")


if __name__ == "__main__":
    # A progression needs only five weights. A test requiring six would miss it.
    ap = [3, 6, 9, 12]
    check(weights(ap) in clique_weights(ap, set()), "repeated edge weight")
    check(not clique_weights(ap[:3], set()), "too few weights")
    for r in range(1, 5):
        for s in range(1, r + 1):
            example(r, s)
    for b in (1, 2, 3):
        for s in range(1, b+1):
            periodic(b, s)
