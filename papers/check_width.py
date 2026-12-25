#!/usr/bin/env python3
"""Independent finite checks from the final group lists. Python 3.10+."""
from fractions import Fraction
from itertools import combinations
from math import comb

from width import Pattern, circuit, circuit_comparisons, parameters, single_core


def bits(points):
    return sum(2**i for i in points)


def ground(k):
    return set(range(2 * k + 1))


def unpack(group):
    result = set()
    while group:
        bit = group & -group
        result.add(bit.bit_length() - 1)
        group ^= bit
    return frozenset(result)


def decode(k, groups):
    """Derive the complements without consulting the generator's paths."""
    s = k + 2
    b = s // 5
    omega = ground(k)
    core = frozenset(range(s, 2 * k + 1))
    v = frozenset(omega - core)
    d1 = frozenset(sorted(core)[:2 * b - 2])
    d2 = core - d1
    assert all(0 < g < 2**(2 * k + 1) and g.bit_count() == k for g in groups)
    family = {unpack(g) for g in groups}
    assert len(family) == len(groups)
    assert set.union(set(), *family) == omega
    required = {core | {i} for i in v}
    marked = v - {4 * b, 4 * b + 1}
    required.add(marked)
    recovered = set()
    for pivot in (0, 2 * b):
        omitted = (set(range(pivot, pivot + 2 * b)) - {pivot, pivot + b}) | (v - marked)
        u = v - omitted
        extra = d2 | (marked - (u - {pivot}))
        assert d1 | u in family
        assert extra in family
        # Compare actual incidence multiplicity, including the repeated pivot.
        for point in omega:
            assert ((point in (d1 | u)) + (point in extra) ==
                    (point in marked) + (point in (core | {pivot})))
        recovered.update(u - {pivot})
        required.add(extra)
    assert recovered == marked
    assert required <= family
    tests = []
    for group in family - required:
        assert group & core == d1
        q = v - group
        assert len(q) == 2 * b
        tests.append(bits(q))
    assert tests
    union, common = 0, bits(v)
    for q in tests:
        union |= q
        common &= q
    assert not common and union == bits(v)
    return sorted(tests)


def exchange_closure(tests, stride=1):
    """Reconstruct two-group certificates from difference classes alone."""
    indices = list(range(len(tests)))
    parent = indices.copy()

    def root(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def join(a, b):
        a, b = root(a), root(b)
        if a == b:
            return False
        parent[a] = b
        return True

    classes = {}
    for j in indices:
        for i in range(j):
            a, b = tests[i], tests[j]
            diff = (a & ~b, b & ~a)
            if diff[0].bit_count() <= stride:
                join(i, j)
            else:
                classes.setdefault(diff, []).append((i, j))
    classes = [bucket for bucket in classes.values() if len(bucket) > 1]
    while True:
        waiting, changed = [], False
        for bucket in classes:
            if any(root(i) == root(j) for i, j in bucket):
                for i, j in bucket:
                    changed |= join(i, j)
            else:
                waiting.append(bucket)
        if not changed:
            break
        classes = waiting
    assert len({root(i) for i in indices}) == 1


def narrow(part, tests):
    low = high = (part & tests[0]).bit_count()
    for q in tests:
        value = (part & q).bit_count()
        if value < low:
            low = value
        elif value > high:
            high = value
        if high - low > 1:
            return False
    return True


def exhaustive(s, tests):
    # One representative per pair S and V minus S. Every test has equal size.
    assert len({q.bit_count() for q in tests}) == 1
    for part in range(1 << (s - 1)):
        assert narrow(part, tests) == (part.bit_count() in (0, 1, s - 1))
    return 2**s


def rank(rows):
    a = [[Fraction(x) for x in row] for row in rows]
    top = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(top, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[top], a[pivot] = a[pivot], a[top]
        x = a[top][col]
        a[top] = [v / x for v in a[top]]
        for j in range(top + 1, len(a)):
            y = a[j][col]
            if y:
                a[j] = [u - y * v for u, v in zip(a[j], a[top])]
        top += 1
    return top


def verify_circuit(b, x, y, equations):
    # Recompute the signed incidence matrix and rational rank from scratch.
    cells = x + y
    assert min(cells) > 0 and 1 in cells
    assert 0 < sum(x) <= sum(y) <= b
    rows = []
    for left, right in equations:
        assert len(set(left)) == len(left) and len(set(right)) == len(right)
        assert all(0 <= i < len(x) for i in left)
        assert all(0 <= i < len(y) for i in right)
        row = [int(i in left) for i in range(len(x))]
        row.extend(-int(i in right) for i in range(len(y)))
        assert sum(a * c for a, c in zip(row, cells)) == 0
        rows.append(row)
    assert len(cells) - rank(rows) == 1


def verify_comparisons(b, tests, single=False):
    # Multiplicity belongs to the certificate of regularity, not to the test.
    pairs = [(set(a), set(c)) for a, c in circuit_comparisons(b)]
    for base in ((0,) if single else (0, 2 * b)):
        start = bits(range(base, base + b)) | bits(range(4 * b, 5 * b))
        for a, c in pairs:
            assert len(a) == len(c)
            assert a | c <= set(range(b))
            exchanged = bits(i + base for i in a) | bits(i + base + b for i in c)
            assert (start ^ exchanged) in tests
    degrees = {sum(i in pair[side] for pair in pairs)
               for side in range(2) for i in range(b)}
    assert len(degrees) == 1 and min(degrees) > 0

    x, y, equations = circuit(b)
    _, n, _ = parameters(b)
    assert max(degrees) <= n + ((b - 1) // sum(x)).bit_length()
    assert x[0] == 1
    verify_circuit(b, x, y, equations)

    def decode_cells(lengths, indices):
        return {i for j in indices for i in range(sum(lengths[:j]), sum(lengths[:j + 1]))}

    for p, q in equations:
        assert (decode_cells(x, p), decode_cells(y, q)) in pairs
    # Propagate the known bit by closure, without using the doubling schedule.
    left, right = set(range(sum(x))), set(range(sum(y)))
    while min(len(left), len(right)) < b:
        before = len(left) + len(right)
        for a, c in pairs:
            if a <= left:
                right.update(c)
            if c <= right:
                left.update(a)
        assert len(left) + len(right) > before


def signed_inverse(x, y, equations):
    """Build and invert the augmented system over the rationals."""
    n = len(x) + len(y)
    rows = []
    for left, right in equations:
        rows.append([int(i in left) for i in range(len(x))] +
                    [-int(i in right) for i in range(len(y))])
    rows.append([1] + [0] * (n - 1))
    mat = [[Fraction(q) for q in row + [int(i == j) for j in range(n)]]
           for i, row in enumerate(rows)]
    for i in range(n):
        pos = next(h for h in range(i, n) if mat[h][i])
        mat[i], mat[pos] = mat[pos], mat[i]
        p = mat[i][i]
        mat[i] = [v / p for v in mat[i]]
        for j in range(n):
            if i != j and mat[j][i]:
                mat[j] = [u - mat[j][i] * v for u, v in zip(mat[j], mat[i])]
    assert all(v.denominator == 1 for row in mat for v in row)
    return [[int(v) for v in row[n:]] for row in mat]


def verify_masks(x, y, equations, degree, lists):
    c = len(equations)
    for side, masks in enumerate(lists):
        m = len(y) if side else len(x)
        assert all(len(set(a)) == len(a) and set(a) <= set(range(m)) for a in masks)
    if all(all((i,) in masks for i in range(m)) and
           all(tuple(range(j)) in masks for j in range(2, m + 1))
           for m, masks in zip((len(x), len(y)), lists)):
        return 0
    inverse = signed_inverse(x, y, equations)
    checked = 0
    for support in range(1 << c):
        if support.bit_count() > degree:
            continue
        for direction in (1, -1):
            rhs = [direction * ((support >> i) & 1) for i in range(c)]
            for start in range(-1, 2):
                vec = rhs + [start]
                answer = [sum(a * b for a, b in zip(row, vec)) % 4 for row in inverse]
                for side, w in enumerate((answer[:len(x)], answer[len(x):])):
                    allowed = (0, 1) if direction == (1, -1)[side] else (0,)
                    if all(sum(w[i] for i in selected) % 4 in allowed for selected in lists[side]):
                        assert sum(w) in allowed
                    checked += 1
    return checked


def verify_sharp(b, tests, masks):
    def both(x, selected, y, other):
        assert len(selected) == len(other)
        flip = bits(x * b + i for i in selected) | bits(y * b + i for i in other)
        for side in (x, y):
            base = bits(range(side * b, side * b + b)) | bits(range(4 * b, 5 * b))
            assert base ^ flip in tests

    for j in range(3):
        both(2, [j], 3, [0])
    x, y, equations = circuit(b)
    length = sum(x)
    for side, cells in enumerate((x, y)):
        for chosen in masks[side]:
            selected = [i for j in chosen for i in range(sum(cells[:j]), sum(cells[:j + 1]))]
            size = len(selected)
            both(side, selected, 2, range(size))
            residual = size % 4
            chunk = size // 4
            for i in range(4):
                first = residual + i * chunk
                both(2, range(first, first + chunk), 3, range(chunk))
        both(side, range(length), 2, range(length))
    both(2, range(length), 3, range(length))
    levels = 0
    while length < b:
        extra = min(b - length, length)
        for a, c in ((2, 3), (3, 2)):
            both(a, range(extra), c, range(length, length + extra))
        length += extra
        levels += 1
    _, n, _ = parameters(b)
    return verify_masks(x, y, equations, n + levels, masks)


def capacities(k, method):
    b = (k + 2) // 5
    levels = (b - 1).bit_length()
    if method == "pairs":
        return 2 * k + 36 + 64 * levels
    if method == "prefix":
        return k + 26 + 8 * levels
    # Search all admissible n by the closed form for 1+t+...+t^(m-1).
    options = []
    for a in range(3, (2 * b).bit_length()):
        n = 2**a
        t = n // 4
        m = 1
        while 2 * t * (t**(m + 1) - 1) <= b * (t - 1):
            m += 1
        covered = (t + 1) * ((t**m - 1) // (t - 1))
        turns = 0
        while covered < b:
            covered *= 2
            turns += 1
        g = (m + n - 3) // (n - 2)
        options.append(k + 20 + 2 * (g * n + g + m + n + 3 * turns))
    assert min(options) == k + 20 + 2 * parameters(b)[0]
    if method == "sharp":
        work, n, _ = parameters(b)
        x, y, equations = circuit(b)
        turns = ((b - 1) // sum(x)).bit_length()
        c = len(equations)
        possibilities = 6 * sum(comb(c, i) for i in range(c + 1) if i <= n + turns)
        return k + 33 + work + 4 * turns + 80 * possibilities.bit_length()
    return min(options)


def star_obstruction(k, a):
    """All stars plus all available further groups balanced at level a."""
    core = set(range(k - 1))
    active = set(range(a)) | {k}
    assert len(active & core) == a and 0 in active
    base = 2 * k * k

    def x(i):
        return k * base**i

    dif = x(1) - x(0)
    labels = {i: (i + 1 if i else 0) for i in ground(k)}
    weights = {i: x(j) + (dif if i in active else 0) - a * (dif // k)
               for i, j in labels.items()}
    assert all(w > 0 and w % k == a for w in weights.values())
    seen = set()
    for row in combinations(ground(k), k):
        row = set(row)
        special = core <= row
        if not special and len(row & active) != a:
            continue
        image = {labels[i] for i in row}
        if special and (row - core) <= active:
            image.remove(0)
            image.add(1)
        frozen = frozenset(image)
        assert len(image) == k and frozen not in seen
        assert sum(weights[i] for i in row) == sum(map(x, image))
        seen.add(frozen)
    return len(seen)


def uncovered_pair(k, r):
    # All k-groups meeting {0,1}. Any smaller family inherits the counterexample.
    s = k + r
    base = 2 * k * k

    def x(a):
        return k * base**a

    def private(i):
        assert i != 1
        return i + 2

    delta = base - 1
    common = set(range(s + 2, s + k))
    assert len(common) == k - 2 and common
    core = [1] * (k - 2)
    core.append(sum(map(x, common)) + x(0) + delta - sum(core))
    weights = [x(private(0)) + (k - 1) * delta, x(1) - delta]
    weights.extend(x(private(i)) - delta for i in range(2, s))
    assert all(t > 0 and t % k == 1 for t in weights + core)
    seen = set()

    def check(labels, target):
        assert len(labels) == k and frozenset(labels) not in seen
        assert sum(map(x, labels)) == target
        seen.add(frozenset(labels))

    check(common | {private(0), 1}, sum(core) + weights[0])
    check(common | {0, 1}, sum(core) + weights[1])
    for i in range(2, s):
        check(common | {0, private(i)}, sum(core) + weights[i])
    for group in combinations(range(s), k):
        if 0 not in group and 1 not in group:
            continue
        labels = {private(i) for i in group if i != 1}
        if 0 not in group:
            labels.add(0)
        elif 1 in group:
            labels.add(1)
        check(labels, sum(weights[i] for i in group))
    assert len(seen) == s + comb(s, k) - comb(s - 2, k)
    return len(seen)


def must_reject(test, *args):
    try:
        test(*args)
    except AssertionError:
        return
    raise AssertionError("an intentionally broken example passed")


def negative_checks():
    k = 18
    groups = Pattern(k, "circuit").groups
    must_reject(decode, k, groups - {bits(range(k - 2)) | bits([18, 19])})
    core = bits(range(k + 2, 2 * k + 1))
    must_reject(decode, k, groups - {core | 1})
    must_reject(decode, k, groups | {core})
    tests = decode(k, groups)
    # No test contains both 0 and 1 following this deletion.
    must_reject(exhaustive, k + 2, [q for q in tests if q & 3 != 3])
    must_reject(exchange_closure, [bits(range(8)), bits(range(8, 16))])
    x, y, equations = circuit(4)
    must_reject(verify_masks, x, y, equations, 8, [[], []])
    changed = Pattern(18, "sharp")
    reference = set(decode(18, changed.groups))
    transfer = (bits(range(8, 12)) | bits(range(16, 20))) ^ bits([8, 12])
    must_reject(verify_sharp, 4, reference - {transfer}, changed.masks)
    x, y, equations = circuit(1000)
    equations[0][0].pop()
    must_reject(verify_circuit, 1000, x, y, equations)


def small_lower(k):
    """Every family on 2k+1 positions with exactly k+3 distinct groups."""
    n = 2 * k + 1
    choices = [bits(group) for group in combinations(range(n), k)]
    full = (1 << n) - 1
    counts = [0, 0, 0, 0]
    for rows in combinations(choices, k + 3):
        used = 0
        for row in rows:
            used |= row
        if used != full:
            counts[0] += 1
            continue
        if any(len({s & g for g in rows}) == len(rows) for s in choices):
            counts[1] += 1
            continue
        # A nonempty proper uniform subfamily or a full row space is enough.
        first = rows[0]
        if any(0 < (a := (s & first).bit_count()) < k and
               all((s & g).bit_count() == a for g in rows[1:])
               for s in range(1, full)):
            counts[2] += 1
            continue
        matrix = [[(row >> i) & 1 for i in range(n)] for row in rows]
        assert rank(matrix) == len(rows)
        counts[3] += 1
    assert sum(counts) == comb(len(choices), k + 3)
    return counts

def main():
    if not __debug__:
        raise SystemExit("Run Python without -O to retain all checks.")
    print(" k | prefix | circuit | sharp | pairs")
    count = 0
    closures = 0
    coarse = 0
    residues = 0
    for k in (18, 19, 20, 21, 22, 23, 24, 31, 32, 63, 64, 100, 128, 256, 511, 1000, 4096):
        result = []
        for method in ("prefix", "circuit", "sharp", "pairs"):
            pattern = Pattern(k, method)
            groups = pattern.groups
            assert len(groups) <= capacities(k, method)
            if k <= 256:
                tests = decode(k, groups)
                if method == "pairs":
                    exchange_closure(tests)
                    closures += 1
                    for stride in (1, 2, 3, 5, k - 1):
                        keep = pattern.thinned(stride)
                        assert keep <= groups
                        if stride == 1:
                            assert keep == groups
                            continue
                        tests2 = decode(k, keep)
                        exchange_closure(tests2, stride)
                        coarse += 1
                        if k == 18 and stride == 3:
                            assert exhaustive(k + 2, tests2) == 1 << (k + 2)
                else:
                    # For a pair Q,Q', at most 2b+1 groups on either side.
                    assert max(q.bit_count() + 1 for q in tests) <= k
                if method == "circuit":
                    verify_comparisons((k + 2) // 5, set(tests))
                if method == "sharp":
                    verify_comparisons((k + 2) // 5, set(tests), single=True)
                    residues += verify_sharp((k + 2) // 5, set(tests), pattern.masks)
                if k <= 19:
                    count += exhaustive(k + 2, tests)
            result.append(len(groups))
        print(k, *result, sep=" | ")
    print(f"Mask residual checks with an independent inverse: {residues}.")
    print(f"Closures checked on subsampled paths: {coarse}.")
    print(f"Two-group closures rebuilt without the paths: {closures}.")
    print(f"Fixed-width subsets covered by exhaustive checks: {count}.")
    other = 0
    for m, b, d in [(5, 1, 0), (5, 1, 1), (5, 2, 2), (6, 2, 1),
                    (5, 3, 3), (5, 4, 0)]:
        tests = sorted(single_core(m, b, d))
        assert len(tests) <= comb(m, 2) + 4 + 8 * (b - 1).bit_length() + m
        other += exhaustive(m * b + d, tests)
    print(f"One-core subsets covered by exhaustive checks: {other}.")
    total = sum(uncovered_pair(k, r) for k in range(3, 9) for r in range(2, k))
    print(f"Uncovered-pair group sums checked: {total}.")
    total = sum(star_obstruction(k, a) for k in range(2, 9) for a in range(1, k))
    print(f"Star obstruction group sums checked: {total}.")
    for n in (8, 16, 32, 64):
        for m in (1, n - 2, n + 1):
            verify_circuit(n**n, *circuit(n**n, forced=(n, m)))
    print("Integer cell constraints verified by rational elimination through n=64.")
    for k in (2, 3):
        counts = small_lower(k)
        print(f"All {sum(counts)} families at k={k}, m={k + 3}: {counts}.")
    negative_checks()
    print("Eight altered examples rejected.")


if __name__ == "__main__":
    main()
