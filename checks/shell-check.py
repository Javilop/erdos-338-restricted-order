"""Finite checks for the two-probe shell examples and the digital family.

Python 3.10 or later, standard library only. Run with no arguments.
The checks exercise finite examples. They do not prove the uniform theorems.
"""

from functools import cache
from itertools import accumulate, combinations, combinations_with_replacement, product
from math import comb
from random import Random


@cache
def indices(h):
    return (0, 1, *range(3, 3 * (h - 1), 3))


@cache
def parameters(h):
    S = sum(indices(h))
    d, L = h * (S - 1), h * S + 1
    return S, d, L, L + d + 2 * h


@cache
def low_failures(h):
    minima = tuple(accumulate(indices(h), initial=0))
    return frozenset(h * t + r for r in range(h) for t in range(minima[r]))


def label(h, b):
    return h * (b + sum(indices(h)) + 2) - 1


def deletions(h, centres, selected):
    """selected contains the indices of the variable labels that should fail."""
    T = indices(h)
    holes = set()
    for i, b in enumerate(centres):
        holes.update(b + 1 + j for j in T[:-1])
        holes.add(b + T[-1] + (1 if i in selected else 3))
    assert len(holes) == h * len(centres)
    return holes


def two_probe_marks(h, holes):
    """Enumerate the complete marked set via all possible failed first probes."""
    _, d, _, N = parameters(h)
    marks = set()
    for v in holes:
        left = h * v + d
        if v - 1 in holes:
            marks.update(range(max(N, left), left + h))
    return marks


def shell_maximum(marks, M):
    # Between consecutive marks the count cannot increase.
    points = sorted(marks)
    first = best = 0
    for last, y in enumerate(points):
        while 8 * (points[first] - M) < y - M:
            first += 1
        best = max(best, last - first + 1)
    return best


def sums(terms, h, cap, *, repeated):
    """Bitset dynamic programming, including zero and all smaller term counts."""
    layers = [1] + [0] * h
    mask = (1 << (cap + 1)) - 1
    order = range(1, h + 1) if repeated else range(h, 0, -1)
    for a in terms:
        for j in order:
            layers[j] |= (layers[j - 1] << a) & mask
    result = 0
    for layer in layers:
        result |= layer
    return result


@cache
def check_prefix(h):
    S, d, L, N = parameters(h)
    T = indices(h)
    assert len(T) == h and S == 1 + 3 * comb(h - 1, 2)
    assert N + 8 * h + 8 == 2 * h * S + 9 * h + 9
    prefix = {1 + h * j for j in T} | set(range(h, L, h))
    assert max(prefix) < L
    hits = sums(sorted(prefix), h - 1, d + 2 * h - 1, repeated=False)
    assert hits >> d == (1 << (2 * h)) - 1
    if h == 3:
        assert (d, L, N, N + 8 * h + 8) == (9, 13, 28, 60)
        assert prefix == {1, 3, 4, 6, 9, 10, 12}
    return frozenset(prefix)


def check_direct(h, holes, failed):
    """Reconstruct both sumsets independently of the two probes and the tags test."""
    cap = h * (max(holes, default=20) + sum(indices(h)) + 10)
    terms = [1 + h * j for j in indices(h)]
    terms.extend(h * b for b in range(1, cap // h + 1) if b not in holes)
    ordinary = sums(terms, h, cap, repeated=True)
    distinct = sums(terms, h, cap, repeated=False)
    assert ordinary == (1 << (cap + 1)) - 1
    assert ordinary ^ distinct == sum(1 << x for x in failed)


def check_pattern(h, centres, selected, common, *, direct=False):
    """Check all variable labels, their repeated witnesses and all probe failures."""
    holes = deletions(h, centres, selected)
    _, d, L, N = parameters(h)
    assert all(h * v >= L for v in holes)
    assert two_probe_marks(h, holes) == common
    # Test the original probe predicates also on marks and their neighbours.
    for z in common | {z + 1 for z in common} | {z - 1 for z in common}:
        a = z - z % h - d
        assert (z in common) == (z >= N and a // h in holes and a // h - 1 in holes)
    tags = tuple(1 + h * j for j in indices(h))
    repeated_tags = tags[2:] + (tags[2],)
    distinct_totals = [sum(t) for t in combinations(tags, h - 1)]
    failed = set(low_failures(h))
    for i, b in enumerate(centres):
        x = label(h, b)
        assert b - 1 not in holes and sum(repeated_tags) + h * (b - 1) == x
        assert len(repeated_tags) == h - 1 > len(set(repeated_tags))
        if h == 3:
            assert tags == (1, 4, 10) and x == 3 * b + 17
            assert b + 5 not in holes and 1 + 1 + 3 * (b + 5) == x
            assert (b + 4 in holes) == (i in selected)
            assert (b + 6 in holes) == (i not in selected)
        # Residue h-1 forces exactly h-1 tags and at most one multiple.
        remainders = [x - value for value in distinct_totals]
        assert all(r > 0 and r % h == 0 for r in remainders)
        absent = all(r // h in holes for r in remainders)
        assert absent == (i in selected)
        if absent:
            failed.add(x)
    assert len(failed) == len(low_failures(h)) + len(selected)
    if direct:
        check_direct(h, holes, failed)
    return failed


def common_marks(h, Q, centres, *, lacunary):
    check_prefix(h)
    M = h * Q
    marks = {label(h, b) - j for b in centres for j in range(h)}
    assert len(marks) == h * len(centres)
    assert 2 * parameters(h)[3] <= M
    assert all(M < z <= 2 * M for z in marks)
    if lacunary:
        assert shell_maximum(marks, M) == (h if centres else 0)
    return marks


def check_shells():
    lean = general = direct = 0
    for h in range(3, 13):
        for n in range(1, 5):
            D = sum(indices(h)) + 3
            Q = D * 16**n
            centres = [Q + D * 16**i for i in range(n)]
            common = common_marks(h, Q, centres, lacunary=True)
            for mask in range(1 << n):
                selected = {i for i in range(n) if mask >> i & 1}
                exact = n == 1 or (h == 3 and n == 2)
                check_pattern(h, centres, selected, common, direct=exact)
                general += 1
                direct += exact

    # In the order-three examples the sites are on the original summand scale.
    for t in range(8):
        anchor = 3 * 16 ** (t + 2)
        sites = [anchor + 3 * 16 ** (i + 1) for i in range(t)]
        centres = [s // 3 for s in sites]
        common = common_marks(3, anchor // 3, centres, lacunary=True)
        assert common == {s + r for s in sites for r in (15, 16, 17)}
        for mask in range(1 << t):
            selected = {i for i in range(t) if mask >> i & 1}
            expected = {s + r for i, s in enumerate(sites)
                        for r in (3, 6, 12 if i in selected else 18)}
            assert {3 * v for v in deletions(3, centres, selected)} == expected
            check_pattern(3, centres, selected, common, direct=t <= 1)
            lean += 1
            direct += t <= 1
    print(f"Shells and common marks: {lean} order-three patterns, "
          f"{general} patterns in orders 3..12, {direct} direct sumset checks.")


def cube(h, p, words):
    S = sum(indices(h))
    delta = 1 << (16 * (S + 3) - 1).bit_length()
    Q = delta * 8**p + S % 2
    centres = [Q + delta * sum(((w >> i) & 1) * 8**i for i in range(p))
               for w in words]
    assert all(Q <= b and 7 * (b - Q) < Q for b in centres)
    ordered = sorted(centres)
    assert all(y - x >= delta for x, y in zip(ordered, ordered[1:]))
    assert all(label(h, b) % 2 == 1 for b in centres)
    return Q, centres


def verify_clique(labels, vertices, excluded):
    assert len(set(vertices)) == 4 and min(vertices) >= 0
    assert not excluded.intersection(vertices)
    weights = {x + y for x, y in combinations(labels, 2)}
    assert all(u + v in weights for u, v in combinations(vertices, 2))


def reflected_five(five):
    """Choose a three-to-one split at the first differing low bit."""
    bit = min((x - five[0]) & -(x - five[0]) for x in five[1:])
    assert bit >= 4
    left = [x for x in five if x & bit]
    right = [x for x in five if not x & bit]
    if len(left) < len(right):
        left, right = right, left
    four = left[:3] + right[:1]
    assert len(four) == len(set(four)) == 4 and sum(four) % 2 == 0
    return [sum(four) // 2 - x for x in four]


def no_clique(labels, excluded):
    """Exhaust every triangle in the enlarged graph on N minus excluded."""
    weights = {x + y for x, y in combinations(labels, 2)}
    for p, q, r in combinations(sorted(weights), 3):
        # For a < b < c these are a+b, a+c, b+c.
        if p + q < r or (p + q - r) % 2:
            continue
        a = (p + q - r) // 2
        b, c = p - a, q - a
        if excluded.intersection((a, b, c)):
            continue
        for s in weights:
            d = s - a
            if d > c and d not in excluded:
                assert b + d not in weights or c + d not in weights


def eight_label_obstruction(h, Q, corners):
    """The eight corners are in lexicographic order on three binary choices."""
    H = [label(h, b) for b in corners]
    assert len(set(H)) == 8
    even = [H[i] for i in (0, 3, 5, 6)]
    assert {sum(even) // 2 - x for x in even} == set(H) - set(even)
    excluded = {2, *H}
    labels = [2, *even]
    for _ in range(3):
        # Beyond every deletion. The new label is h copies of the term h*b.
        b = max(2 * Q, 4 * max(labels) // (h * h)) + 1
        labels.append(h * h * b)
    assert len({sum(t) for t in combinations_with_replacement(labels, 4)}) == comb(11, 4)
    no_clique(labels, excluded)


def check_cubes(rng):
    fives = mixed = patterns = 0
    for h in (3, 4, 5, 6, 9, 12):
        Q, centres = cube(h, 3, range(8))
        H = [label(h, b) for b in centres]
        common = common_marks(h, Q, centres, lacunary=False)
        # The cube uses the binary argument. It need not obey the sparse shell bound.
        assert shell_maximum(common, h * Q) > h
        for mask in range(256):
            selected = {i for i in range(8) if mask >> i & 1}
            failed = check_pattern(h, centres, selected, common,
                                   direct=(h == 3 and mask == 255))
            patterns += 1
            if h == 3:
                for nbad in range(len(failed) + 1):
                    bad = rng.sample(sorted(failed), nbad)
                    good = [3 * i for i in rng.sample(range(1000), 9 - nbad)]
                    found = good[:4] if len(good) >= 4 else reflected_five(
                        [x for x in bad if x != 2][:5])
                    verify_clique(bad + good, found, failed)
                    mixed += 1
        excluded = set(H) | low_failures(h)
        for five in combinations(H, 5):
            verify_clique(five, reflected_five(five), excluded)
            fives += 1
        eight_label_obstruction(h, Q, centres)
    for p in (4, 5):
        Q, centres = cube(3, p, range(1 << p))
        H = [label(3, b) for b in centres]
        common = common_marks(3, Q, centres, lacunary=False)
        excluded = check_pattern(3, centres, set(range(len(H))), common)
        for five in combinations(H, 5):
            verify_clique(five, reflected_five(five), excluded)
            fives += 1
    print(f"Digital family: {patterns} patterns, {fives} five-label reflections, "
          f"{mixed} nine-label challenges, 6 eight-label obstructions.")


def extract_box(selected):
    """Find a two-by-two-by-two box in a half-full 32-by-32-by-32 grid."""
    rows = [[0] * 32 for _ in range(32)]
    for w in selected:
        rows[w >> 10][(w >> 5) & 31] |= 1 << (w & 31)

    def common_size(pair):
        i, j = pair
        return sum((a & b).bit_count() for a, b in zip(rows[i], rows[j]))

    i, j = max(combinations(range(32), 2), key=common_size)
    common = [a & b for a, b in zip(rows[i], rows[j])]
    assert sum(x.bit_count() for x in common) * 62 >= 15 * 1024
    u, v = max(combinations(range(32), 2),
               key=lambda pair: (common[pair[0]] & common[pair[1]]).bit_count())
    last = [k for k in range(32) if (common[u] & common[v]) >> k & 1]
    assert len(last) >= 2
    box = [(a << 10) + (b << 5) + c
           for a, b, c in product((i, j), (u, v), last[:2])]
    assert set(box) <= selected
    return box


def check_boxes(rng):
    grid = range(1 << 15)
    samples = [{z for z in grid if z.bit_count() % 2 == 0},
               {z for z in grid if z.bit_count() >= 8},
               {z for z in grid if (z >> 10) + ((z >> 5) & 31) + (z & 31) >= 47},
               set(range(1 << 14))]
    samples.extend(set(rng.sample(grid, 1 << 14)) for _ in range(8))
    count = 0
    Q3, all_centres = cube(3, 15, grid)
    full_marks = common_marks(3, Q3, all_centres, lacunary=False)
    for selected in samples:
        assert len(selected) >= 1 << 14
        box = extract_box(selected)
        # Compare the marks for the full 32,768-site family, not just the box.
        failed = check_pattern(3, all_centres, selected, full_marks)
        assert all(label(3, all_centres[i]) in failed for i in box)
        for h in (3, 4, 5, 6, 9, 12):
            Q, corners = cube(h, 15, box)
            # Other sites cannot affect a corner's tag remainders by separation.
            common = common_marks(h, Q, corners, lacunary=False)
            check_pattern(h, corners, set(range(8)), common)
            eight_label_obstruction(h, Q, corners)
            count += 1
    print(f"Half-density boxes: {len(samples)} selections, {count} exhaustive "
          "eight-label searches, no four-clique.")


def check_growth():
    for h in range(3, 151):
        minima = tuple(accumulate(indices(h), initial=0))
        assert sum(minima[:h]) == h - 2 + 3 * comb(h - 1, 3)
        if h < 6:
            continue
        q = h // 6
        # The weaker binomial threshold and the exact tag minimum both work.
        for J in (comb(2 * q, 2), minima[2 * q]):
            count = (J + 1) // 2
            largest = h * (count - 1) + 3 * q - 1
            assert 2 * largest < h * J and 6 * q - 2 < h
            assert max(r for r in range(h) if minima[r] < J) < 2 * q
            assert count <= min(minima[2 * q:3 * q])
            assert 2 * (2 * q - 1) < 4 * q
            assert q * count + 1 <= sum(minima[:h]) + 8
            if h <= 24:
                # Direct test of the edge-free challenge, even allowing every
                # positive multiple of h in the base.
                labels = [h * t + r for r in range(2 * q, 3 * q)
                          for t in range(count)]
                cap = 2 * largest
                terms = [1 + h * j for j in indices(h)]
                terms.extend(range(h, cap + 1, h))
                reachable = sums(terms, h, cap, repeated=False)
                vertices = [v for v in range(cap + 1) if reachable >> v & 1]
                targets = {x + y for x, y in combinations(labels, 2)}
                assert all(u + v not in targets for u, v in combinations(vertices, 2))
    print("Cubic threshold inequalities: orders 6..150.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    rng = Random(338309)
    check_shells()
    check_cubes(rng)
    check_boxes(rng)
    check_growth()
    print("All checks passed.")


if __name__ == "__main__":
    main()
