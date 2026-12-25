"""Finite consistency checks for overlap.tex. Requires only Python 3.9+.

These tests do not establish the asymptotic statements. Each checks a
finite identity, a small instance, or a numerical constant used in a proof.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, isqrt

if not __debug__:
    raise SystemExit("Run Python without -O so that all assertions are tested.")


def cube_check(k):
    """Enumerate all Boolean functions and test square-face rigidity."""
    n = 1 << k
    literals = {sum(((x >> i) & 1) << x for x in range(n)) for i in range(k)}
    full = (1 << n) - 1
    literals |= {0, full} | {full ^ v for v in literals}
    faces = [
        (x, x + (1 << i), x + (1 << j), x + (1 << i) + (1 << j))
        for i, j in combinations(range(k), 2)
        for x in range(n)
        if not (x & ((1 << i) + (1 << j)))
    ]
    count = 0
    for v in range(1 << n):
        affine = all(
            ((v >> a) & 1) + ((v >> d) & 1) == ((v >> b) & 1) + ((v >> c) & 1)
            for a, b, c, d in faces
        )
        assert affine == (v in literals)
        count += affine
    return (1 << n), count


def weak_compositions(n, parts):
    if parts == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for t in weak_compositions(n - i, parts - 1):
                yield (i, *t)


def exact_constants():
    """Check all explicit rational estimates and the crossing in Figure 1."""
    values = [F(913, 2401), F(803, 2048), F(245, 729), F(17429, 50000)]
    for k, expected in enumerate(values, 4):
        r, z = k // 2, F(k, k + 3)
        upper = sum(
            comb(r, j) ** 2 * z ** (2 * r - 2 * j) * (1 - z) ** (2 * j)
            for j in range(r + 1)
        )
        assert upper == expected < F(k - 1, k) ** (k - 1)
    terms = [F(9, 16) ** j / factorial(j) ** 2 for j in range(6)]
    upper = sum(terms[:5]) + F(64, 63) * terms[5]
    assert upper == F(1208700091, 734003200) < F(211, 128)
    assert sum(F(1, 2) ** j / factorial(j) for j in range(5)) == F(211, 128)

    def five(z):
        return z**5 + 5 * z**3 * (1 - z) ** 2 + F(15, 8) * z * (1 - z) ** 4

    assert five(F(7821803, 10**7)) < F(256, 625) < five(F(7821804, 10**7))


def concentration():
    """Exhaust five-point laws of denominator 12 and inspect all ties."""
    denominator = 12
    count, ties = 0, 0
    for w in weak_compositions(denominator, 5):
        row = {0: 1}
        law = {x: F(c, denominator) for x, c in zip(range(-2, 3), w) if c}
        for k in range(1, 13):
            nxt = defaultdict(int)
            for x, a in row.items():
                for step, b in zip(range(-2, 3), w):
                    nxt[x + step] += a * b
            row = nxt
            if k < 3:
                continue
            z = law.get(0, F(0))
            tri = sum(
                comb(k, 2 * j) * comb(2 * j, j)
                * ((1 - z) / 2) ** (2 * j) * z ** (k - 2 * j)
                for j in range(k // 2 + 1)
            )
            gamma = F(k - 1, k) ** (k - 1)
            value = F(row[0], denominator**k)
            assert value <= max(gamma, tri), (w, k, row)
            if value == max(gamma, tri) and z < 1:
                ties += 1
                first = any(
                    law == {d: F(k - 1, k), -(k - 1) * d: F(1, k)}
                    for d in (-2, -1, 1, 2)
                )
                second = any(
                    law == {0: z, d: (1 - z) / 2, -d: (1 - z) / 2}
                    for d in (1, 2)
                )
                assert (first and value == gamma) or (second and value == tri)
            count += 1
    return count, ties


def three_shifts():
    """Check the balancing identity and integral group sizes in Section 5."""
    count = 0
    for v, a, c in product((1, 17, 10**6), range(1, 21), range(1, 21)):
        u = v + a
        w = u + c
        for multiplier in (1, 3, 8):
            k = 2 * (a + c) * multiplier
            left, middle, right = c * multiplier, k // 2, a * multiplier
            assert left + middle + right == k
            assert left * v - middle * u + right * w == 0
            count += 1
    return count


def order_two():
    """Test the shift pigeonhole and pair-loss estimates in Section 5.1."""
    count = 0
    for e in (2, 4):
        # For each opposing pair, select an absent neighbour and then one
        # of the two ways to obtain a two-element lift avoiding the centre.
        choices = [(s, -s, s + e, -s + e) for s in range(1, 4 * e, 2)]
        assert len(set().union(*choices)) == 4 * e + e // 2
        for shifts in product(*choices):
            assert len(set(shifts)) >= e
            assert all(d % 2 for d in shifts)
            count += 1
    pairs = 0
    for d in (-7, -5, -3, -1, 1, 3, 5, 7):
        minus = defaultdict(set)
        for a in range(8, 36):
            total = 2 * a - d
            lifts = [(total,)] + [(b, total - b) for b in range(1, (total + 1) // 2)]
            for lift in lifts:
                minus[frozenset(lift) - {a}].add(a)
        for a in range(8, 36):
            total = 2 * a + d
            for b in range(1, (total + 1) // 2):
                c = total - b
                if a in (b, c):
                    continue
                bad = minus[frozenset({b})] | minus[frozenset({c})]
                bad |= minus[frozenset({b, c})]
                assert len(bad) <= 5
                pairs += 1
    return count, pairs


def jacobi_special():
    """List unordered padded square representations of six successive levels."""
    out = []
    for j in range(6):
        n = 3 * 4**j
        squares = [i * i for i in range(isqrt(n) + 1)]
        square_set = set(squares)
        words = []
        for a, b, c in combinations_with_replacement(squares, 3):
            d = n - a - b - c
            if d in square_set and d >= c:
                words.append((a, b, c, d))
        assert words
        assert all(sum(x > 0 for x in w) - len(set(w) - {0}) == 2 for w in words)
        out.append(len(words))
    return out


def primary_tags(h, r):
    """Bitset enumeration of the single-deletion bases of Section 6."""
    root = 2 * h * h * r
    top = 4 * root
    modulus = h * top - root + 1
    staircase = comb(h, 2)
    first = 2 * h * (staircase + 1) + 1
    hole = modulus * r * first + root
    bound = hole + 2 * modulus

    def included(n):
        q, a = divmod(n, modulus)
        return (
            (root <= a <= top and n != hole)
            or (1 <= a < root and q <= staircase)
            or (q == first and a == root // r)
        )

    # A bit at index n records a representation of n with the given
    # length and defect. Update from a snapshot so each label is new.
    bits = defaultdict(int)
    bits[0, 0] = 1
    mask = (1 << (bound + 1)) - 1
    for a in range(1, bound + 1):
        if not included(a):
            continue
        old = list(bits.items())
        for (c, e), v in old:
            for j in range(1, min(bound // a, h + 1 - c) + 1):
                bits[c + j, e + j - 1] |= (v << (a * j)) & mask

    def at(k, defect):
        u = 0
        for (s, z), v in bits.items():
            if s <= k and z <= defect:
                u |= v
        return u

    assert at(h, r - 1) == mask
    assert at(h, r - 2) == mask ^ (1 << hole)
    assert at(h, 0) == mask ^ (1 << hole)
    assert at(h + 1, 0) == mask
    assert not (at(h - 1, h) >> modulus) & 1
    return bound + 1


def general_tags(h, r):
    root = 2 * h * h * r
    top = 4 * root
    modulus = h * top - root + 1
    staircase = comb(h, 2)
    assert (h - 1) * top < modulus
    assert h * top < modulus + root
    assert h * top - staircase >= modulus
    for k in range(1, h):
        assert k * top - comb(k, 2) + 1 >= (k + 1) * (root + 1) + comb(k + 1, 2)
    assert (h + 1) * (root + 1) + comb(h + 1, 2) <= modulus + root
    assert modulus + root <= (h + 1) * top - comb(h + 1, 2)
    d = modulus // 2
    for f in (root + d, modulus + root - d):
        assert h * (root + 1) + staircase <= f <= h * top - staircase


def module_check(h, t, j):
    """Test all residue and defect windows with the given parameters."""
    r = h - 1
    seen = {(0, 0, 0, 0)}
    for a in range(1, t + 1):
        for u in range(j):
            old = list(seen)
            for c, b, w, e in old:
                for i in range(1, r + 1 - c):
                    seen.add((c + i, b + i * a, w + i * u, e + i - 1))
    count = 0
    for e in range(r):
        low = comb(r - e, 2)
        desired = set(range(low, r * (j - 1) - low + 1))
        assert len(desired) == r * (j - 1) + 1 - (r - e) * (r - e - 1)
        for tag in range(t * r + 1):
            if tag <= t * (r - 1):
                assert any(c < r and s == tag and d == 0 for c, s, u, d in seen)
            else:
                actual = {u for c, s, u, d in seen if s == tag and c == r and d <= e}
                assert desired <= actual
                if tag == t * r:
                    assert actual == desired
            count += 1
    return count


def grouped_shifts(k, size, alpha, z):
    """Direct enumeration of group-sum matches for an explicit B_(2k) set."""
    assert z == 0 or alpha == 1
    neg = (size - z) // (alpha + 1)
    pos = size - z - neg
    shifts = [0] * z + [1] * pos + [-alpha] * neg
    totals = [(2 * k + 1) ** i for i in range(1, size + 1)]
    values = [x + d for x, d in zip(totals, shifts)]
    source = {sum(totals[i] for i in group) for group in combinations(range(size), k)}
    count = sum(
        sum(values[i] for i in group) in source for group in combinations(range(size), k)
    )
    predicted = sum(
        comb(neg, i) * comb(pos, i * alpha) * comb(z, k - (alpha + 1) * i)
        for i in range(k // (alpha + 1) + 1)
    )
    assert count == predicted
    return comb(size, k)


def full_score(h, k):
    """Check the all-failed, score-one examples of Section 7.1."""
    m = (h - 1) * k
    tags = [
        a for a in range(1, k + 1) if a != k - 2
        for _ in range(1 if a == k - 1 else h)
    ]
    available = {(0, 0)}
    for a in tags:
        available |= {(c + 1, t + a) for c, t in available if c < h}
    assert set(range(m)) - {t for c, t in available if c < h} == {m - 2}
    assert set(range(m)) <= {t for c, t in available}
    start = 2 * (m * len(tags) * h + 2)
    rowid = range(start, start + 2 * (k + 4), 2)

    def x(i):
        return (h - 3) * k + 2 * (k - 1) + i * m

    def y(i):
        return m * (1 + i) + (h - 3)

    images = set()
    for group in combinations(rowid, k):
        image = (group[0] + 1,) + group[1:]
        assert image not in images
        images.add(image)
        assert sum(map(x, image)) == sum(map(y, group))
        inputs = {m * i for i in image} | {k - 1}
        outputs = {m * (1 + i) for i in group} | {h - 3}
        assert len(inputs - outputs) == k
        assert all(x(i) % m == m - 2 for i in image)
    return len(images)


def residue_family():
    """Test descent for the full congruence class, beyond the squares."""
    def inside(n):
        while n % 4 == 0:
            n //= 4
        return n % 8 == 1

    def coverage(bound, excluded):
        bits = defaultdict(int)
        bits[0, 0] = 1
        mask = (1 << (bound + 1)) - 1
        for a in range(1, bound + 1):
            if a == excluded or not inside(a):
                continue
            for (length, defect), v in list(bits.items()):
                for j in range(1, min(4 - length, bound // a) + 1):
                    bits[length + j, defect + j - 1] |= (v << (a * j)) & mask
        return bits

    for j in range(7):
        a = 4**j
        regular = coverage(3 * a, None)
        assert {(s, e) for (s, e), v in regular.items() if (v >> (2 * a)) & 1} == {(2, 1)}
        assert min(e for (s, e), v in regular.items() if (v >> (3 * a)) & 1) == 2
        deleted = coverage(2 * a, a)
        assert not any((v >> (2 * a)) & 1 for v in deleted.values())
    count = 0
    for m in range(1, 100):
        if m % 8 not in (2, 4, 6):
            continue
        for j in range(6, 12):
            n = m * 4**j
            for z in range(1, 257):
                if inside(z):
                    continue
                scale = 1
                while z % (4 * scale) == 0:
                    scale *= 4
                assert (n - z) % scale == 0
                assert ((n - z) // scale) % 8 in (1, 2, 3, 5, 6)
                count += 1
    return count


def janson_finite():
    """Check all conditional bounds for subfamilies of twelve four-sets.

    The eight independent fair bits have 256 possible configurations.
    A Python integer stores a subset of these configurations.
    """
    edges = [0x0F, 0xF0, 0x33, 0xCC, 0x55, 0xAA, 0x87, 0x78, 0x96, 0x69, 0x5C, 0xA3]
    assert all(bin(s).count("1") == 4 for s in edges)
    probability_space = (1 << 256) - 1
    survives = {
        e: sum(1 << x for x in range(256) if x & e == e)
        for e in edges
    }
    count = 0
    for mask in range(1 << len(edges)):
        prior = []
        remaining = probability_space
        for i, e in enumerate(edges):
            if (mask >> i) & 1:
                successes = bin(survives[e] & remaining).count("1")
                population = bin(remaining).count("1")
                error = sum(
                    bin(survives[e] & survives[f]).count("1")
                    for f in prior if e & f
                )
                assert successes * 256 >= (16 - error) * population
                prior.append(e)
                remaining &= ~survives[e]
                count += 1
    return count


def column_law():
    """Exhaust layouts, preferred columns, blanking and the placement criterion."""
    arrays, profiles, deletions = 0, 0, 0
    for h, length in ((2, 3), (3, 2)):
        labels = (1, 2, 3)
        colours = list(product(range(h), repeat=len(labels)))
        best, costs = {}, {}
        # Zero is a blank, not a fourth index.
        for slots in product(range(4), repeat=h * length):
            rows = tuple(slots[i:i + h] for i in range(0, len(slots), h))
            occupied = [(u, i % h) for i, u in enumerate(slots) if u]
            hist = [[column.count(u) for column in zip(*rows)] for u in labels]
            cost = sum(sum(a) - max(a) for a in hist)
            assert cost == min(
                sum(pi[u - 1] != j for u, j in occupied) for pi in colours
            )
            costs[slots] = cost
            shape = tuple(tuple(sorted(u for u in row if u)) for row in rows)
            best[shape] = min(best.get(shape, len(slots)), cost)
            defect = sum(len(row) - len(set(row)) for row in shape)
            agreement = all(
                any(all(u not in row or row[j] == u for row in rows) for j in range(h))
                for u in labels
            )
            assert cost >= defect and (cost == defect) == agreement
            arrays += 1
        for slots, cost in costs.items():
            for i, value in enumerate(slots):
                if value:
                    assert costs[slots[:i] + (0,) + slots[i+1:]] <= cost
                    deletions += 1
        for shape, cost in best.items():
            defect = sum(len(row) - len(set(row)) for row in shape)
            rainbow = any(
                all(len({pi[u - 1] for u in row}) == len(set(row)) for row in shape)
                for pi in colours
            )
            assert (cost == defect) == rainbow
            profiles += 1
        if h == 2:
            assert best[((1, 2), (2, 3), (1, 3))] == 1
    return arrays, profiles, deletions


def root_and_budget():
    """Check the subfamily restriction and a row budget above ordinary order."""
    def defect(row):
        return len(row) - len(set(row))

    # Same petal size and repetition status, different defects.  Only the
    # first representative contains its own petal, so reuse is limited.
    # These small labels also occur in Theorem 10 with h=5 and r=3.
    root, petals = (10, 10), ((1, 1, 2), (3, 3, 3))
    reps = (root + petals[0], (29,))
    for petal, rep in zip(petals, reps):
        assert len(petal) == 3 and defect(petal) > 0
        assert sum(root + petal) == sum(rep) and defect(rep) <= 2
    assert defect(root + petals[0]) == 2 < defect(root + petals[1])

    # The sign and rainbow probability in Lemma 7, with h-1 input labels.
    for h in range(2, 21):
        c = F(factorial(h), 2 ** (2 * h + 1) * h**h)
        for size in range(1, h + 1):
            chance = F(factorial(h), factorial(h - size) * h**size * 2 ** (h - 1 + size))
            assert chance >= 4 * c
            if size == h:
                assert chance == 4 * c

    # Independent direct search on {2} union the classes 0, 1 modulo six.
    # Budget 3 forces a repetition at residue 5, budget 4 removes the cost.
    bound = 180
    labels = [a for a in range(1, bound + 1) if a == 2 or a % 6 in (0, 1)]
    costs = [5] * (bound + 1)
    for h in range(1, 5):
        for row in combinations_with_replacement(labels, h):
            n = sum(row)
            if n <= bound:
                costs[n] = min(costs[n], defect(row))
        for n in range(60, bound + 1):
            if h == 2 and n % 6 == 5:
                assert costs[n] == 5
            if h == 3:
                assert costs[n] == int(n % 6 == 5)
            if h == 4:
                assert costs[n] == 0
    return bound - 59


def triangular_small():
    """Exhaust the elementary part of the untrimmed triangular argument."""
    labels = [i * (i + 1) // 2 for i in range(1, 13)]
    assert labels[-1] == (627 - 3) // 8
    good = {sum(row) for size in range(1, 4) for row in combinations(labels, size)}
    failures = sorted(set(range(1, 79)) - good)
    assert failures == [2, 5, 8, 12, 20, 23, 33]
    assert sum(a <= 33 for a in labels) == 7
    for n in failures:
        pairs = [(x, y) for x in range(3, 26, 2) for y in range(1, 26, 2)
                 if 2*x*x + y*y == 8*n + 3]
        assert pairs
        rows = [row for s in (2, 3) for row in combinations_with_replacement(labels, s)
                if sum(row) == n]
        assert len(pairs) == len(rows)
    return failures


def finite_extensions():
    """Check the three rows of Theorem 18 and an infinite deletion pattern."""
    bound = 1 << 16
    powers = {4**j for j in range(9)}
    assert max(powers) == bound
    common = {i*i for i in range(1, isqrt(bound) + 1)} - powers - {9, 25}
    end, mask = 1 << 14, (1 << (bound + 1)) - 1
    late = mask ^ ((1 << end) - 1)
    examples = (
        common | {2},
        common | powers,
        common | {4**j for j in range(0, 9, 2)},
        (common | powers) - {9 * 4**j for j in range(0, 7, 2)},
    )
    for which, labels in enumerate(examples):
        ordinary, simple = [1] * 6, [1] * 6
        for a in sorted(labels):
            for j in range(1, 6):
                ordinary[j] |= (ordinary[j - 1] << a) & mask
            for j in range(5, 0, -1):
                simple[j] |= (simple[j - 1] << a) & mask
        assert simple[5] & late == late and ordinary[5] & late == late
        assert (ordinary[4] & late == late) == (which < 2)
        assert (simple[4] & late == late) == (which == 0)
        if which == 3:
            assert powers <= labels
            for j in range(7):
                lift = (ordinary[4] >> (14 * 4**j)) & 1
                assert lift == int(9 * 4**j in labels)
        elif which == 2:
            assert not (ordinary[4] >> (2 * 4**7)) & 1
        elif which == 1:
            assert not (simple[4] >> (3 * 4**7)) & 1
    return len(examples), bound - end + 1


def packing_bound():
    """Check the maximal collection argument on all subfamilies of eight sets."""
    # Each bit of an integer records one of 2^8 equally likely configurations.
    edges = [0x0F, 0xF0, 0x33, 0xCC, 0x55, 0xAA, 0x87, 0x78]
    omega = (1 << 256) - 1
    survives = {e: sum(1 << x for x in range(256) if x & e == e) for e in edges}
    count = 0
    for mask in range(1 << len(edges)):
        family = [e for i, e in enumerate(edges) if mask & (1 << i)]
        for t in (1, 2, 3):
            success, maximal, union_bound, worst = 0, 0, 0, 0
            for size in range(t + 1):
                for packing in combinations(family, size):
                    union, event = 0, omega
                    for member in packing:
                        union |= member
                        event &= survives[member]
                    if bin(union).count("1") != 4 * size:
                        continue
                    if size == t:
                        success |= event
                        continue
                    avoid = omega
                    for member in family:
                        if not (member & union):
                            avoid &= ~survives[member]
                    hits = bin(event & avoid).count("1")
                    miss = bin(avoid).count("1")
                    assert hits * 16**size == miss
                    worst = max(worst, miss)
                    union_bound += hits
                    maximal |= event & avoid
            assert success | maximal == omega
            poly = sum(F(len(family)**s, factorial(s) * 16**s) for s in range(t))
            assert bin(omega ^ success).count("1") <= union_bound <= worst * poly
            tilt = sum(F(len(family)**s, factorial(s) * 32**s) for s in range(t))
            assert poly <= 2**t * tilt
            count += 1
    return count


def main():
    exact_constants()
    print("Dyadic obstruction and repair congruences", residue_family())
    print("Conditional bounds in the avoidance argument", janson_finite())
    print("Disjoint collection bounds", packing_bound())
    print("Array layouts, row profiles and single deletions", column_law())
    print("Root reuse, sign bound and budget checks on totals", root_and_budget())
    print("Triangular failures through 78", triangular_small())
    print("Extensions and late totals per extension", finite_extensions())
    print("Explicit rational constants and Figure 1 checked")
    print("Boolean functions and affine counts", [cube_check(k) for k in (2, 3, 4)])
    print("Exact iid inequalities and nontrivial maximizers", concentration())
    print("Integral balanced three-shift groups", three_shifts())
    print("Order-two local configurations and pairs", order_two())
    print("Four-square tower multiset counts", jacobi_special())
    small = ((2, 2), (3, 2), (3, 3), (4, 2))
    print("All degrees tested in single-deletion bases", sum(primary_tags(*t) for t in small))
    cases = [(h, r) for h in range(2, 31) for r in range(2, h + 1)]
    for h, r in cases:
        general_tags(h, r)
    print("General tag profiles", len(cases))
    modular = sum(
        module_check(h, t, j)
        for h in range(3, 8) for t in (2, 3, 5) for j in (h - 1, h, h + 2)
    )
    print("Modular cost rows", modular)
    shifted = sum(
        grouped_shifts(k, 15, alpha, z)
        for k in range(3, 10) for alpha, z in ((k - 1, 0), (1, 3), (1, 8), (1, 13))
    )
    print("Explicit shifted groups", shifted)
    matched = sum(full_score(h, k) for h in range(3, 11) for k in (h + 1, h + 3, 2 * h - 1))
    print("Full-score matches with all rows failing", matched)


if __name__ == "__main__":
    main()
