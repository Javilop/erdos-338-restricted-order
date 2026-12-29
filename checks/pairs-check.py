"""Independent finite regression tests for papers/pairs.tex. Python 3.10+.

The bitset solver knows the basis alone. The local-pattern search sees
only a set of sums, and does not infer a column decomposition. The large
example checks six edges using explicit distinct representations.
"""
from itertools import combinations, product


def pairs(S):
    return {x + y for x, y in combinations(S, 2)}


def shadow(P, Q, E, W):
    T = [set(), set()]
    for t, u in combinations(sorted(E), 2):
        T[t % 2].update(P.intersection({1 + t + u + v for v in W}))
    return (pairs(P) & pairs(Q)) - pairs(T[0]) - pairs(T[1])


def member(n, P, Q, E, W):
    if n in (1, 4, 10):
        return True
    if n % 120 == 31:
        return n // 120 in E
    if n <= 0 or n % 3:
        return False
    i, r = divmod(n // 3, 40)
    if r in (31, 33, 34):
        return False
    if i and r in (0, 1, 3):
        return (r == 0 and i not in P) or (r == 1 and i not in Q)
    return r != 24 or i in W


def rows(P, Q, E, W, limit):
    end = 120 * limit + 119
    mask = (1 << (end + 1)) - 1
    ways = [1, 0, 0, 0]
    for n in range(1, end + 1):
        if member(n, P, Q, E, W):
            for h in (3, 2, 1):
                ways[h] |= (ways[h - 1] << n) & mask
    assert (ways[1] >> 2) & 1 == 0
    represented = ways[0] | ways[1] | ways[2] | ways[3]
    words = {1 + t + u + v for t, u in combinations(E, 2) for v in W}
    missing = {120 * n + 14 for n in (P & Q) - words if 0 < n <= limit} | {2}
    assert (represented ^ mask) == sum(1 << x for x in missing)
    D = shadow(P, Q, E, W)
    assert pairs(missing - {2}) <= {120 * s + 28 for s in D}
    return end + 1


def run(D, k):
    """Search all choices, extending each list with the last two links only."""
    shifts = {}
    for u, v in combinations(sorted(D), 2):
        shifts.setdefault(v - u, []).append(u)

    def visit(cols, w, d, left, recent):
        if not left:
            return True
        for i, t in enumerate(cols):
            if recent and t <= 2 * recent[-1]:
                continue
            if all(t + x + d - w in D for x in recent):
                if visit(cols[i + 1:], w, d, left - 1, recent[-1:] + [t]):
                    return True
        return False

    return any(len(cols) >= k and visit(cols, w, d, k, [])
               for d, cols in shifts.items() for w in D)


def check_small():
    n = 0
    for p, q, e, w in product(range(4), range(4), range(4), range(4)):
        P = {3, 11, 24} - {3 if p & 1 else 0, 11 if p & 2 else 0}
        Q = {3, 11, 20, 24} - {20 if q & 1 else 0, 24 if q & 2 else 0}
        E = {0, 1, 2, 8} - {1 if e & 1 else 9, 8 if e & 2 else 9}
        W = {0, 1, 7, 9, 20, 22} - {1 if w & 1 else 6, 20 if w & 2 else 6}
        n += rows(P, Q, E, W, 26)
    print("PASS bitset solver,", n, "basis/total pairs")


def check_columns():
    P = {32**i for i in range(1, 11)}
    one = {n - 2 for n in P}
    colors = {n - (4 if n % 3 == 1 else 2) for n in P}
    D = shadow(P, P, {0, 1, 2}, colors)
    assert D == {x + y for x, y in combinations(P, 2) if x % 3 != y % 3}
    assert not shadow(P, P, {0, 1, 2}, one)
    assert run(D, 1) and not run(D, 4)
    assert all(32 + x in D and 32**3 + x in D for x in P if x % 3 == 1)
    for a in (2, 3, 5, 8, 31, 32, 992, 31744):
        excluded = {a**i for i in range(1, 51)}
        open_rows = {x for x in P if x + a not in P and x not in excluded}
        U = {x - 2 for x in open_rows}
        V = {x - (4 if x % 3 == 1 else 2) for x in open_rows}
        simple = shadow(P, P, {0, 1}, U)
        colored = shadow(P, P, {0, 1, 2}, V)
        assert simple <= colored and D <= colored
        if a & (a - 1):
            assert not run(simple, 4) and not run(colored, 6)
        elif a in (2, 32):
            assert run(simple, 6) and run(colored, 6)
    print("PASS finite columns, links, gate and colors")


def is_power(n, base):
    if n < base:
        return False
    while n % base == 0:
        n //= base
    return n == 1


def recover(in_basis):
    # The observer receives only a membership function on the promised class.
    x = None
    y = 2
    while True:
        if not in_basis(120 * (y - 2) + 72):
            if x is not None:
                break
            x = y
        y += 1
    z = 32 * (x + y) - x
    return y if is_power(x + y, 32) and in_basis(120 * (z - 2) + 72) else x


def check_hidden():
    for a in range(2, 1026):
        def in_basis(n):
            # All the queries land in the fourth column.
            v, r = divmod(n, 120)
            assert r == 72 and v >= 0
            return not is_power(v + 2 + a, 32) and not is_power(v + 2, a)
        assert recover(in_basis) == a
    print("PASS 1024 hidden parameters including 8 and 24")


def check_reflection():
    # 41 missing collision labels in a single block of the fixed B4 sequence.
    B = 64
    X = [32**(4 * B) + 32**(2 * i + 1) for i in range(B + 1, B + 42)]
    L = [120 * x + 14 for x in X]
    assert len(set(L)) == 41 and X[-1] < 2 * X[0]
    assert all(4 + 4 + 3 * (40 * x + 2) == t for x, t in zip(X, L))
    # No extra slots at x-2 on these rows. Verify all possible tag pairs.
    for t, x in zip(L, X):
        for a, b in combinations((1, 4, 10, 31, 151), 2):
            assert not member(t - a - b, {x}, {x}, {0, 1}, set())
    scale = sum(L[:4]) // 2
    reflected = [scale - t for t in L[:4]]
    assert min(reflected) >= 0 and len(set(reflected)) == 4
    for t in reflected:
        y, r = divmod(t, 120)
        assert r == 14 and y > 0
        # Every primary index has exactly two nonzero base-32 digits, both 1.
        digits = []
        while y:
            y, digit = divmod(y, 32)
            if digit:
                digits.append(digit)
        assert digits != [1, 1]
        assert 4 + 10 + 120 * (t // 120) == t
    assert pairs(reflected) == pairs(L[:4]) and set(reflected).isdisjoint(L)
    print("PASS 41 missing input labels and six reflected edges")


if __name__ == "__main__":
    assert __debug__
    check_small()
    check_columns()
    check_hidden()
    check_reflection()
