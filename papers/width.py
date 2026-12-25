#!/usr/bin/env python3
"""Deterministic patterns for Sparse tests for matching sums at minimum width. Python 3.10+."""
from itertools import combinations
from math import comb


def mask(indices):
    result = 0
    for i in indices:
        result |= 1 << i
    return result


def same_sum(a, b, c, d):
    """Equality as multisets, retaining multiplicities of shared positions."""
    return ((a | b) == (c | d)) and ((a & b) == (c & d))


def components(nodes, links):
    todo = [next(iter(nodes))]
    visited = set(todo)
    while todo:
        for y in links[todo.pop()]:
            if y not in visited:
                visited.add(y)
                todo.append(y)
    return len(visited)


def parameters(b):
    """Minimize the unsimplified upper bound over Walsh matrix sizes."""
    assert b >= 4
    options = []
    n = 8
    while n <= 2 * b:
        t = n // 4
        m, total = 0, 0
        while 2 * t * (t * total + 1) <= b:
            total = t * total + 1
            m += 1
        g = (m + n - 3) // (n - 2)
        turns = ((b - 1) // ((t + 1) * total)).bit_length()
        options.append((n * g + g + m + n + 3 * turns, n, m))
        n *= 2
    return min(options)


def circuit(b, forced=None):
    """Cell sizes and pairs of equal-cardinality unions, with X on the left."""
    if forced is None:
        _, n, m = parameters(b)
    else:
        n, m = forced
    t = n // 4
    assert n == 4 * t and t >= 2 and n.bit_count() == 1 and m >= 1
    x = [t**j for j in range(m)]
    y = []
    equations = []
    for first in range(0, m, n - 2):
        chunk = list(range(first, min(first + n - 2, m)))
        by_column = {j: [] for j in chunk}
        reserved = []
        for i in range(n):
            left = [j for j in chunk if (i & (j - first + 1)).bit_count() % 2 == 0]
            if not left:
                continue  # Its right-hand cell would be empty.
            v = len(y)
            y.append(sum(x[j] for j in left))
            equations.append((left, [v]))
            if (i & (n - 1)).bit_count() % 2 == 0:
                reserved.append(v)
            for j in left:
                by_column[j].append(v)
        w = len(x)
        x.append(t * sum(x[j] for j in chunk))
        equations.append(([w], reserved))
        for j in chunk:
            if j + 1 < m:
                equations.append(([w, j + 1], by_column[j]))
    assert len(equations) == len(x) + len(y) - 1
    assert all(sum(x[i] for i in a) == sum(y[j] for j in c)
               for a, c in equations)
    assert 0 < sum(x) <= sum(y) <= b
    return x, y, equations


def doubling(b, size=1):
    while size < b:
        add = min(size, b - size)
        yield range(add), range(size, size + add)
        yield range(size, size + add), range(add)
        size += add


def circuit_comparisons(b):
    """Regularize a list of transfers by distributing degree deficits."""
    def partition(lengths):
        start = 0
        result = []
        for length in lengths:
            result.append(range(start, start + length))
            start += length
        return result

    x, y, equations = circuit(b)
    cells_x, cells_y = partition(x), partition(y)
    raw = [([i for h in a for i in cells_x[h]], [i for h in c for i in cells_y[h]])
           for a, c in equations]
    raw.extend(doubling(b, sum(x)))
    degree = [[0] * b, [0] * b]
    for pair in raw:
        for side in range(2):
            for i in pair[side]:
                degree[side][i] += 1
    largest = max(map(max, degree))
    _, n, _ = parameters(b)
    assert largest <= n + ((b - 1) // sum(x)).bit_length()
    extra = [[[], []] for _ in range(largest)]
    for side in range(2):
        slot = 0
        for i, d in enumerate(degree[side]):
            for _ in range(largest - d):
                extra[slot][side].append(i)
                slot = (slot + 1) % largest
    pairs = raw + [(a, c) for a, c in extra if a or c]
    for a, c in pairs:
        assert len(set(a)) == len(a) == len(c) == len(set(c))
    for side in range(2):
        actual = [0] * b
        for pair in pairs:
            for i in pair[side]:
                actual[i] += 1
        assert min(actual) == max(actual) == largest
    assert len(pairs) <= parameters(b)[0] - 1
    return pairs


def comparison_lists(b, compressed):
    if compressed:
        yield from circuit_comparisons(b)
    else:
        yield [0], [0]
        yield from doubling(b)


def inverse_mod4(c, left, right, equations):
    """Solve the integral cell equations including the first-cell residue."""
    size = len(left) + len(right)
    a = [[int(i in pos) for i in range(len(left))] +
         [-int(i in neg) for i in range(len(right))] for pos, neg in equations]
    assert len(a) == size - 1 == c
    a.append([1] + [0] * c)
    for i, row in enumerate(a):
        row.extend(int(i == j) for j in range(size))
    for j in range(size):
        p = next(i for i in range(j, size) if a[i][j] % 2)
        a[j], a[p] = a[p], a[j]
        a[j] = [x * a[j][j] % 4 for x in a[j]]
        for i in range(size):
            if i != j and a[i][j] % 4:
                a[i] = [(x - a[i][j] * y) % 4 for x, y in zip(a[i], a[j])]
    assert all(row[:size] == [int(i == j) for j in range(size)] for i, row in enumerate(a))
    return list(zip(*(row[size:] for row in a)))


def admissible(r, exceptional):
    return not any(r) or (exceptional and sum(r) == 1)


def candidate_residues(x, y, equations, degree):
    """All pairs of residues consistent with a sparse list of discrepancies."""
    c = len(equations)
    inv = inverse_mod4(c, x, y, equations)
    for h in range(min(c, degree) + 1):
        for errors in combinations(range(c), h):
            v = [sum(inv[j][i] for j in errors) for i in range(c + 1)]
            for sign in (-1, 1):
                for seed in (-1, 0, 1):
                    r = tuple((sign * a + seed * b) % 4 for a, b in zip(v, inv[-1]))
                    yield r[:len(x)], r[len(x):], sign


def rejection_mask(candidates, length):
    """Conditional expectations. Reject at least one quarter of bad residues."""
    # For each suffix count the masks of each possible residue.
    states = []
    for r, exceptional in sorted(candidates):
        table = [[1, 0, 0, 0]]
        for a in reversed(r):
            prev = table[-1]
            table.append([prev[j] + prev[(j - a) % 4] for j in range(4)])
        states.append([r, exceptional, table, 0])
    selected = []
    for i in range(length):
        losses = [0, 0]
        for r, exceptional, table, total in states:
            suffix = table[length - i - 1]
            for bit in (0, 1):
                k = (-total - bit * r[i]) % 4
                losses[bit] += suffix[k] + (suffix[(k + 1) % 4] if exceptional else 0)
        if losses[1] < losses[0]:
            selected.append(i)
            for record in states:
                record[3] = (record[3] + record[0][i]) % 4
    accepted = {(r, exceptional) for r, exceptional, _, value in states
                if value == 0 or (value == 1 and exceptional)}
    assert 4 * len(accepted) <= 3 * len(candidates)
    return tuple(selected), accepted


def residue_masks(x, y, equations, degree, force_greedy=False):
    """Use a short elementary list whenever it fits the asymptotic budget."""
    c = len(equations)
    maximum = 6 * sum(comb(c, h) for h in range(min(c, degree) + 1))
    budget = 4 * maximum.bit_length()  # 4 ceil(log_2(maximum + 1))
    lengths = [len(x), len(y)]
    if not force_greedy and maximum > 4096 and 2 * max(lengths) - 1 <= budget:
        masks = [[(i,) for i in range(size)] + [tuple(range(j)) for j in range(2, size + 1)]
                 for size in lengths]
        return masks, budget, "prefix"
    bad = [set(), set()]
    for a, b, sign in candidate_residues(x, y, equations, degree):
        for j, r in enumerate((a, b)):
            exceptional = sign == (1 if j == 0 else -1)
            if not admissible(r, exceptional):
                bad[j].add((r, exceptional))
    masks = []
    for j, length in enumerate(lengths):
        chosen = []
        while bad[j]:
            item, bad[j] = rejection_mask(bad[j], length)
            chosen.append(item)
        assert len(chosen) <= budget
        masks.append(chosen)
    return masks, budget, "greedy"


def protected_comparisons(b):
    """Two-way comparisons beyond the regularized single pair."""
    x, y, equations = circuit(b)
    _, n, _ = parameters(b)
    level = ((b - 1) // sum(x)).bit_length()
    masks, budget, mode = residue_masks(x, y, equations, n + level)
    extra = []
    # Pin a common bit on the first three points of E if E and F have equal counts.
    for i in range(3):
        extra.append((2, [i], 3, [0]))
    for side, cells in enumerate((x, y)):
        starts = [0]
        for a in cells:
            starts.append(starts[-1] + a)
        for indices in masks[side]:
            selected = [i for j in indices for i in range(starts[j], starts[j + 1])]
            size = len(selected)
            q, r = divmod(size, 4)
            if q:
                for h in range(4):
                    extra.append((2, range(r + h * q, r + (h + 1) * q), 3, range(q)))
            extra.append((side, selected, 2, range(size)))
    prefix = range(sum(x))
    for side in range(2):
        extra.append((side, prefix, 2, prefix))
    extra.append((2, prefix, 3, prefix))
    extra.extend((2, a, 3, c) for a, c in doubling(b, sum(x)))
    return extra, budget, mode, masks


def internal_schedule(b):
    initial = [None] * b
    initial[0] = 1
    state = initial.copy()
    steps = []
    for h in range((b - 1).bit_length()):
        size = 1 << h
        width = min(size, b - size)
        blocks = []
        anchor = state[:width]
        for bit in (0, 1):
            old = [i for i in range(width) if anchor[i] == bit]
            new = [i + size for i in old]
            for i, j in zip(old, new):
                assert state[j] is None
                initial[j] = 1 - bit
                state[i], state[j] = initial[j], bit
            if old:
                blocks.append((old, new))
        assert sum(len(a) for a, _ in blocks) == width
        steps.append(blocks)
    assert None not in initial

    def key(i):
        creation = max(0, i.bit_length() - 1)
        return initial[i], creation % 2, i

    order = sorted(range(b), key=key)
    return initial, steps, order


class Pattern:
    def __init__(self, k, method):
        assert k >= 18 and method in ("prefix", "circuit", "sharp", "pairs")
        self.k, self.s, self.method = k, k + 2, method
        self.strong = method == "pairs"
        self.b, self.d = divmod(self.s, 5)
        self.v = (1 << self.s) - 1
        self.core = mask(range(self.s, 2 * k + 1))
        self.d1 = mask(range(self.s, self.s + 2 * self.b - 2))
        self.d2 = self.core ^ self.d1
        self.classes = [self.part(x, range(self.b)) for x in range(5)]
        self.groups = {self.star(i) for i in range(self.s)}
        self.links = {}
        self.identities = 0
        self.keep = False
        self.base()
        if self.strong:
            self.required = set(self.links)
            self.walks()
            self.keep = True
            self.propagate()
        else:
            self.compare_classes()
        self.finish()
        self.check()

    def part(self, x, indices):
        return mask(x * self.b + i for i in indices)

    def star(self, i):
        return self.core | (1 << i)

    def image(self, q):
        """Positions in e(Q)."""
        return self.d1 | (self.v ^ q)

    def add(self, q):
        assert q & ~self.v == 0 and q.bit_count() == 2 * self.b
        self.links.setdefault(q, set())
        self.groups.add(self.image(q))
        return q

    def exchange(self, a, drop, take, witness=None):
        assert a in self.links and a & drop == drop and a & take == 0
        assert drop and drop.bit_count() == take.bit_count()
        b = self.add(a ^ drop ^ take)
        if witness is None:
            assert drop.bit_count() == 1
            lhs = self.image(a), self.star(drop.bit_length() - 1)
            rhs = self.image(b), self.star(take.bit_length() - 1)
        else:
            c, d = witness
            assert c in self.links and d in self.links
            if c & ~d != drop:
                c, d = d, c
            assert c & ~d == drop and d & ~c == take
            # The witnesses used here are endpoints on a path of single swaps.
            lhs = self.image(b), self.image(c)
            rhs = self.image(a), self.image(d)
        assert same_sum(*lhs, *rhs)
        if self.keep:
            self.required.update((a, b))
            if witness is not None:
                self.required.update(witness)
        self.links[a].add(b)
        self.links[b].add(a)
        self.identities += 1
        return b

    def base(self):
        for x, y in combinations(self.classes, 2):
            self.add(x | y)
        for i in range(5):
            j = (i + 1) % 5
            q = self.classes[i] | self.classes[j]
            if self.strong:
                for pos in range(self.d):
                    q = self.exchange(q, self.part(j, [pos]), 1 << (5 * self.b + pos))
            elif self.d:
                q = self.add(q ^ self.part(j, range(self.d)) ^ mask(range(5 * self.b, self.s)))
            assert q & self.classes[i] == self.classes[i]

    def compare_classes(self):
        pairs = [(0, 1)] if self.method == "sharp" else [(0, 1), (2, 3)]
        for x, y in pairs:
            for old, new in comparison_lists(self.b, self.method != "prefix"):
                assert len(old) == len(new) > 0
                flip = self.part(x, old) | self.part(y, new)
                self.add((self.classes[x] | self.classes[4]) ^ flip)
                if self.method == "prefix":
                    self.add((self.classes[y] | self.classes[4]) ^ flip)

        if self.method == "sharp":
            extra, self.budget, self.mask_mode, self.masks = protected_comparisons(self.b)
            for x, a, y, c in extra:
                assert x != y and len(a) == len(c)
                flip = self.part(x, a) | self.part(y, c)
                for side in (x, y):
                    self.add((self.classes[side] | self.classes[4]) ^ flip)

    def walks(self):
        z, b = 4, self.b
        initial, self.steps, self.order = internal_schedule(b)
        self.rank = {i: pos for pos, i in enumerate(self.order)}
        self.paths = []
        for x in range(4):
            q = self.classes[z] | self.classes[(x + 1) % 4]
            path = [q]
            for i in self.order:
                q = self.exchange(q, self.part(z, [i]), self.part(x, [i]))
                path.append(q)
            self.paths.append(path)
        # Whole-class moves between pair groups.
        for x in range(4):
            for y in range(4):
                if x != y:
                    self.exchange(self.classes[z] | self.classes[y],
                                  self.classes[z], self.classes[x],
                                  (self.paths[x][0], self.paths[x][-1]))
        start = initial.count(0)
        q = self.paths[0][start]
        self.internal = {}
        self.fifth = [q]
        for blocks in self.steps:
            for old, new in blocks:
                prev = q
                for a, b_new in zip(old, new):
                    first = self.part(z, [a])
                    second = self.part(z, [b_new])
                    if q & first:
                        q = self.exchange(q, first, second)
                    else:
                        q = self.exchange(q, second, first)
                    self.fifth.append(q)
                self.internal[tuple(new)] = (prev, q)

    def intervals(self, ids):
        pos = sorted(self.rank[i] for i in ids)
        result = []
        left, right = pos[0], pos[0] + 1
        for p in pos[1:]:
            if p != right:
                result.append((left, right))
                left = p
            right = p + 1
        result.append((left, right))
        return result

    def through_z(self, x, y, keep, old, new):
        z = 4
        first, last = self.intervals(old), self.intervals(new)
        assert len(first) <= 2 and len(last) == 1
        moves = []
        for side, src, dest, parts in ((x, x, z, first), (y, z, y, last)):
            if side == y:
                moves.append((self.part(z, old), self.part(z, new),
                              self.internal[tuple(new)]))
            for lo, hi in parts:
                ids = self.order[lo:hi]
                moves.append((self.part(src, ids), self.part(dest, ids),
                              (self.paths[side][lo], self.paths[side][hi])))
        for reverse in (False, True):
            frozen = self.classes[keep]
            a, b = (y, x) if reverse else (x, y)
            q = frozen | self.classes[a]
            for u, v, proof in (reversed(moves) if reverse else moves):
                drop, take = (v, u) if reverse else (u, v)
                q = self.exchange(q, drop, take, proof)
            expected = (frozen | self.classes[a]) ^ self.part(x, old) ^ self.part(y, new)
            assert q == expected

    def propagate(self):
        for x, y, keep in ((0, 1, 2), (2, 3, 0)):
            for a, b in ((x, y), (y, x)):
                self.exchange(self.classes[a] | self.classes[keep],
                              self.part(a, [0]), self.part(b, [0]))
            for blocks in self.steps:
                for old, new in blocks:
                    self.through_z(x, y, keep, old, new)
                    self.through_z(y, x, keep, old, new)

    def finish(self):
        target = self.v ^ self.part(4, [0, 1])
        self.groups.add(target)
        covered = 0
        for x, y in ((0, 1), (2, 3)):
            pivot = self.part(x, [0])
            q = self.classes[x] | self.classes[y]
            if self.strong:
                q = self.exchange(q, pivot, self.part(4, [0]))
                q = self.exchange(q, self.part(y, [0]), self.part(4, [1]))
            else:
                q = self.add(q ^ pivot ^ self.part(y, [0]) ^ self.part(4, [0, 1]))
            u = self.v ^ q
            assert u & pivot and u & ~target == 0
            covered |= u ^ pivot
            aux = self.d2 | (target ^ (u ^ pivot))
            self.groups.add(aux)
            assert same_sum(self.image(q), aux, target, self.core | pivot)
            self.identities += 1
        assert covered == target

    def thinned(self, stride):
        """Keep needed transfers and sample the five paths at a coarser scale."""
        assert self.strong and stride >= 1
        retained = set(self.required)
        for walk in self.paths + [self.fifth]:
            retained.update(walk[::stride])
            retained.add(walk[-1])
        assert retained <= self.links.keys()
        groups = self.groups - {self.image(q) for q in self.links if q not in retained}
        bound = self.k + (self.k + stride - 1) // stride + 46 + 192 * (self.b - 1).bit_length()
        assert len(groups) <= bound and (stride > 1 or groups == self.groups)
        return groups

    def check(self):
        n = 2 * self.k + 1
        assert all(g.bit_count() == self.k and g >> n == 0 for g in self.groups)
        assert len(self.groups) == self.s + len(self.links) + 3
        union, common = 0, self.v
        for q in self.links:
            union |= q
            common &= q
        assert union == self.v and common == 0
        level = (self.b - 1).bit_length()
        if self.strong:
            assert components(self.links, self.links) == len(self.links)
            self.bound = 2 * self.k + 36 + 64 * level
        else:
            assert 2 * self.b + 1 <= self.k
            if self.method == "prefix":
                self.bound = self.k + 26 + 8 * level
            else:
                if self.method == "sharp":
                    x, _, _ = circuit(self.b)
                    level = ((self.b - 1) // sum(x)).bit_length()
                    self.bound = self.k + 33 + parameters(self.b)[0] + 4 * level + 20 * self.budget
                else:
                    self.bound = self.k + 20 + 2 * parameters(self.b)[0]
        assert len(self.groups) <= self.bound


def single_core(m, b, d):
    """Return all omitted subsets in the one-core construction as masks."""
    assert m >= 5 and b >= 1 and 0 <= d <= b
    s = m * b + d
    classes = [mask(range(i * b, (i + 1) * b)) for i in range(m)]
    tests = {x | y for x, y in combinations(classes, 2)}
    for x, y in ((0, 1), (2, 3)):
        for old, new in comparison_lists(b, False):
            flip = mask(x * b + i for i in old) | mask(y * b + i for i in new)
            tests.update([(classes[x] | classes[4]) ^ flip,
                          (classes[y] | classes[4]) ^ flip])
    if d:
        extras = mask(range(m * b, s))
        for i in range(m):
            base = ((i + 1) % m) * b
            tests.add(classes[i] | extras | mask(range(base, base + b - d)))
    return tests


if __name__ == "__main__":
    from argparse import ArgumentParser

    if not __debug__:
        raise SystemExit("Run Python without -O to retain all checks.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("method", choices=("prefix", "circuit", "sharp", "pairs"))
    parser.add_argument("--stride", type=int, default=1, help="For pairs, use up to stride+1 groups per side")
    args = parser.parse_args()
    if args.k < 18:
        parser.error("Choose k at least 18.")
    if args.stride < 1 or (args.stride != 1 and args.method != "pairs"):
        parser.error("Use a positive stride. Only pairs accepts nonunit strides.")
    pattern = Pattern(args.k, args.method)
    result = pattern.thinned(args.stride) if args.method == "pairs" else pattern.groups
    for group in sorted(result):
        print(*(i for i in range(2 * args.k + 1) if group & (1 << i)))
