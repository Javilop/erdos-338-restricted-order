"""Exact arithmetic checks for the elementary three- and four-term cutoff.

Python 3.9+. Run with assertions enabled. No files or network required.
"""
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from random import Random


if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are enabled.")


def primes_up_to(n):
    return [p for p in range(2, n + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def check_divisors():
    # The ratio of successive terms is decreasing with e.
    assert 14**8 < 2 * 13**8
    groups = [(2, 2, 11, 18), (3, 3, 6, 13), (5, 5, 4, 10),
              (7, 7, 3, 8), (11, 23, 2, 24), (29, 251, 1, 54)]
    primes = primes_up_to(255)
    covered = []
    total = Fraction(1)
    for lo, hi, e, bound in groups:
        group = [p for p in primes if lo <= p <= hi]
        covered.extend(group)
        value = Fraction(1)
        for p in group:
            peak = Fraction((e + 1)**8, p**e)
            assert peak == max(Fraction((i + 1)**8, p**i) for i in range(13))
            value *= peak
        assert value < 2**bound
        total *= value
        if lo == 29:
            assert len(group) == 45 and prod(group) > 2**306
    assert covered == primes
    assert sum(g[-1] for g in groups) == 127
    assert total < 2**127 < 65536**8
    print("Divisor bounds: all six prime groups passed.")


def small_norm(a, d, odd_b, n):
    if odd_b or d % 8 == 0:
        return 1
    if d % 2:
        return next(t for t in range(1, 5) if (a*n - d*t) % 4 == 1)
    if d % 4:
        r = 1 if n % 2 else 2
        return next(t for t in (1, 2) if (a*n - d*t) % 4 == r)
    if n % 4 == 0:
        return next(t for t in range(1, 5)
                    if (a*(n//4) - (d//4)*t) % 4 == 1)
    if a*n % 4 == 3:
        return next(t for t in (1, 2) if (a*n - d*t) % 8 == 3)
    return 1


def check_residues():
    count = 0
    for a, d, n, odd in product(range(1, 33, 2), range(1, 33),
                                range(1, 33), (False, True)):
        if d % 8 == 0 or (odd and d % 4 != 3):
            continue
        t = small_norm(a, d, odd, n)
        for i in range(4):
            value = (4 if odd else 1)*a*n - d*(t + 8*a*i)
            assert value % 8 in (1, 2, 3, 5, 6) or value % 16 == 4
            if odd:
                assert value % 4 == 1
            count += 1
    assert 7 not in {sum(s) % 8 for s in product((0, 1, 4), repeat=3)}
    print("Prescribed ternary residue choices:", count)


def multiplier(a, j):
    M = 8*a
    D0 = reduce(lcm, (k for k in range(1, j*a*a + 1) if gcd(k, 2*a) == 1), 1)
    s = D0**2 * pow(D0**2, -1, M)
    assert s % M == 1
    return s


def coordinates(a, b, c):
    """Change to a unimodular basis with leading coefficient prime to 6D."""
    D = 4*a*c - b*b
    if a <= 0 or D <= 0 or gcd(a, b, c) != 1:
        raise ValueError("Use a primitive positive definite integral form.")

    def form(x, y):
        return a*x*x + b*x*y + c*y*y

    # The two completed-square identities give a finite box for each
    # possible bound. Simultaneous sign changes allow y >= 0.
    H = 1
    while True:
        candidates = []
        xmax, ymax = isqrt(4*c*H//D), isqrt(4*a*H//D)
        for y in range(ymax + 1):
            for x in range(-xmax if y else 1, xmax + 1):
                A = form(x, y)
                if A <= H and gcd(A, 6*D) == 1:
                    candidates.append((A, y, x))
        if candidates:
            A, y, x = min(candidates)
            break
        H *= 2
    assert gcd(x, y) == 1
    if y:
        v = pow(x, -1, y)
        u = (x*v - 1)//y
    else:
        u, v = 0, 1
    assert x*v - y*u == 1
    C = form(u, v)
    B = form(x + u, y + v) - A - C
    assert 4*A*C - B*B == D and gcd(A, B, C) == 1
    return A, B, C


def cutoff(a, b, c):
    """Compute the explicit sufficient bound for a primitive definite form."""
    a, b, c = coordinates(a, b, c)
    D = 4*a*c - b*b
    j = 3 if D % 32 else 4
    lam, d = (4*a, D) if b % 2 else (a, D//4)
    M = 8*a
    s = multiplier(a, j)
    J = j*(j-1)//2
    C = 8*(j+J)*65536**2 * 3**(j-3) * (j*s)**(j-2)
    W = M*(1 + j*M**j*C)**2
    L = 1 + d*j*s*s*W*W//lam
    assert W % M == 0 and W > (j*M**j*C)**2
    assert lam*(L-1) <= d*j*s*s*W*W < lam*L
    return L


def dot(x, y):
    return sum(u*v for u, v in zip(x, y))


def norm(x):
    return dot(x, x)


def reflect(normal, x):
    scalar = Fraction(2*dot(normal, x), norm(normal))
    return [t - scalar*v for t, v in zip(x, normal)]


def crt(pairs):
    modulus = prod(q for q, _ in pairs)
    return sum(r*(modulus//q)*pow(modulus//q, -1, q)
               for q, r in pairs) % modulus


def normals(a, w, r):
    j = len(w)
    data = []
    for p in primes_up_to(a):
        if a % p:
            continue
        q = p
        while a % (q*p) == 0:
            q *= p
        v = [x-y for x, y in zip(w, r)]
        if norm(v) % p:
            for i, h in combinations(range(j), 2):
                u = [0]*j
                u[i], u[h] = r[h], -r[i]
                if norm(u) % p:
                    break
            assert norm(u) % p and dot(u, r) == 0
        else:
            v = [x+y for x, y in zip(w, r)]
            u = r
        data.append((q, v, u))
    e1 = [1] + [0]*(j-1)
    data.append((2, e1, e1))

    def lift(index):
        result = [crt([(row[0], row[index][i]) for row in data]) for i in range(j)]
        return [v if v <= a else v - 2*a for v in result]

    return lift(1), lift(2)


def check_rotations():
    rng = Random(338)
    count = 0
    for j in (3, 4):
        for a in (1, 5, 7, 11, 13, 25, 35, 49, 55, 125):
            M = 8*a
            s = multiplier(a, j)
            for T in (1, 2, 3, 4):
                w = [int(i < T) for i in range(j)] if T != 4 else [2] + [0]*(j-1)
                assert norm(w) == T
                if a <= 7:
                    targets = product(range(a), repeat=j)
                else:
                    targets = ([rng.randrange(a) for _ in range(j)] for _ in range(24*a))
                for r in targets:
                    if (norm(r) - T) % a:
                        continue
                    v, u = normals(a, w, r)
                    assert max(norm(v), norm(u)) <= j*a*a
                    assert gcd(norm(v)*norm(u), 2*a) == 1
                    assert s % (norm(v)*norm(u)) == 0
                    Y = [t + M*rng.randrange(1, 11) for t in w]
                    Z = [s*t for t in reflect(u, reflect(v, Y))]
                    assert all(t.denominator == 1 for t in Z)
                    assert norm(Z) == s*s*norm(Y)
                    assert all((t-r[i]) % a == 0 and (t-w[i]) % 2 == 0
                               for i, t in enumerate(Z))
                    count += 1
    print("Exact CRT and reflection checks:", count)


def square_witnesses(modulus, j):
    # Store one j-tuple for every residue that is a sum of j squares.
    squares = {(x*x) % modulus: x for x in range(modulus)}
    levels = {0: ()}
    for _ in range(j):
        next_level = {}
        for r, xs in levels.items():
            for residue, x in squares.items():
                next_level.setdefault((r + residue) % modulus, xs + (x,))
        levels = next_level
    return levels


def check_representations():
    # Keep the box small. Choose X by a modular calculation, then set the
    # target from its norm so that the requested branch is actually taken.
    forms = [(5, 1, 7), (5, 2, 6), (5, 2, 7), (5, 2, 9), (5, 2, 5)]
    tests = 0
    branches, small_norms = set(), set()
    for a, b, c in forms:
        D = 4*a*c - b*b
        assert gcd(a, 6*D) == 1 and coordinates(a, b, c)[0] == a
        odd = b % 2 == 1
        lam, m, t, d = (4*a, 2*a, b, D) if odd else (a, a, b//2, D//4)
        j = 3 if D % 32 else 4
        branches.add("odd" if odd else gcd(d, 8))
        M, s, L = 8*a, multiplier(a, j), cutoff(a, b, c)
        W = 3*M
        modulus = 16*lam
        witnesses = square_witnesses(modulus, j)
        for n0 in range(16):
            T0 = small_norm(a, d, odd, n0)
            small_norms.add(T0)
            w = [int(i < T0) for i in range(j)] if T0 != 4 else [2] + [0]*(j-1)
            box = [range(i or M, W + 1, M) for i in w]
            spheres = {}
            for Y in product(*box):
                spheres.setdefault(norm(Y), []).append(Y)
            T = max(spheres, key=lambda key: len(spheres[key]))
            assert sum(map(len, spheres.values())) == (W//M)**j
            assert len(spheres[T])*j*M**j >= W**(j-2)
            U = s*s*T
            assert U % M == T0
            initial = witnesses[(lam*n0 - d*U) % modulus]
            X = [x + (i+1)*modulus*(1 + isqrt(L)) for i, x in enumerate(initial)]
            if odd:
                X.sort(key=lambda x: x % 2, reverse=True)
                assert [x % 2 for x in X] == [1, 0, 0]
            n, remainder = divmod(norm(X) + d*U, lam)
            assert remainder == 0 and n % 16 == n0 and n >= L
            assert d*j*s*s*W*W < lam*n
            assert small_norm(a, d, odd, n) == T0
            r = [pow(t, -1, a)*x % a for x in X]
            assert (norm(r) - T0) % a == 0
            v, u = normals(a, w, r)
            survivors = 0
            for Y in spheres[T]:
                raw = [s*z for z in reflect(u, reflect(v, Y))]
                assert all(z.denominator == 1 for z in raw)
                Z = [int(z) for z in raw]
                assert norm(Z) == U
                assert all((x - t*z) % m == 0 for x, z in zip(X, Z))
                values = []
                for root, z in zip(X, Z):
                    x = (root - t*z)//m
                    value = a*x*x + b*x*z + c*z*z
                    assert lam*value == root*root + d*z*z
                    values.append(value)
                assert sum(values) == n
                if 0 not in Z and len(set(values)) == j:
                    assert min(values) > 0 and len(values) == j
                    survivors += 1
            assert survivors
            tests += 1
    assert branches == {"odd", 1, 2, 4, 8} and small_norms == {1, 2, 3, 4}
    print("End-to-end targets with exactly j distinct values:", tests)


if __name__ == "__main__":
    check_divisors()
    check_residues()
    check_rotations()
    forms = [(1, 1, 1), (1, 0, 35), (1, 0, 8), (5, 1, 4), (5, 2, 5),
             (2, 0, 1), (2, 1, 2), (3, -1, 3)]
    assert coordinates(2, 0, 1) == (1, 0, 2)
    assert coordinates(2, 1, 2)[0] == 17
    for f in forms:
        assert cutoff(*f) > 0
    print("Cutoff formula checks:", len(forms))
    check_representations()
    print("PASS")
