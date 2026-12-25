#!/usr/bin/env python3
"""Finite checks for Ordinary and restricted orders of quadratic sequences.

Python 3.10+ and the adjacent quadratics.tex are sufficient. This script
does not estimate or certify a last exceptional integer. It checks finite
congruences, normalization and sample identities using exact integers.
"""

from __future__ import annotations

import re
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, lcm, prod
from pathlib import Path


def require(test, *evidence):
    if not test:
        raise AssertionError(evidence)


def v2(n):
    n = abs(n)
    require(n > 0)
    return (n & -n).bit_length() - 1


def odd(n):
    return n >> v2(n)


def square2(n):
    return n == 0 or (v2(n) % 2 == 0 and odd(n) % 8 == 1)


def is_prime(p):
    return p > 1 and all(p % q for q in range(2, isqrt(p) + 1))


def square(n):
    return n >= 0 and isqrt(n) ** 2 == n


def predict(g, a, b, c, signed=False, omitted=()):
    """Theorem 1 for finite omission of values. None means infinite orders."""
    require(a > 0 and g > 0 and gcd(a, b) == 1)
    if gcd(g, c) > 1:
        return None
    if a % 4 != 2:
        t = g + 2 + int(a % 12 == 0)
        return t, t
    d = a // 2
    beta = (b - d) // 2
    B = d * c - g * beta**2
    if g == 1 and not square2(-B):
        return 4, 4
    vertex = B > 0 and (signed or beta <= 0) and B not in omitted
    ordinary = (d == 1 and (B == 0 or vertex)) or (d == 3 and signed)
    return g + 4 - int(ordinary), g + 4


def check_examples():
    for args, result in [
        ((1, 1, 1, 0), (3, 3)),
        ((1, 2, 1, 0), (4, 5)),
        ((1, 2, 1, 7), (4, 5)),
        ((1, 2, 1, 7, False, (7,)), (5, 5)),
        ((1, 2, 3, 8), (5, 5)),
        ((2, 2, 3, 3), (6, 6)),
        ((2, 2, 3, 3, True), (5, 6)),
        ((2, 2, 1, -1), (6, 6)),
        ((2, 2, 1, 1), (5, 6)),
        ((2, 2, 1, 1, False, (1,)), (6, 6)),
        ((2, 2, 1, 0), None),
        ((3, 6, 1, 1), (7, 7)),
        ((3, 6, 1, 1, True), (6, 7)),
        ((3, 12, 1, 1), (6, 6)),
    ]:
        require(predict(*args) == result, args, result)
    for m in range(3, 504):
        for signed in (False, True):
            if m == 4 or (m == 8 and signed):
                want = (4, 5)
            elif m % 4 == 0:
                want = (5, 5)
            elif m % 12 == 2:
                want = (4, 4)
            else:
                want = (3, 3)
            require(predict(1, m - 2, 1, 0, signed) == want, m, signed)
    # Kim's complete signed family. Compute the normal form from differences.
    for m in range(1, 80):
        for r in range(-m, m + 1):
            if gcd(m, r) != 1:
                continue
            g = gcd(2 * m**2, m**2 + 2 * r * m)
            args = (g, 2 * m**2 // g, (m**2 + 2 * r * m) // g, r**2, True)
            if m % 2:
                h = 4 if m == 1 else 6 if m == 3 else m + 4
            elif m % 4 == 2:
                h = 4 * m + 2
            else:
                h = 2 * m + 2 + int(m % 3 == 0)
            require(predict(*args) == (h, h + int(m in (1, 3))), args)
    print("Classifier examples, 501 polygonal orders, signed residue squares OK")


def check_identities():
    tested = 0
    for a in range(1, 49):
        for b in range(-15, 16):
            if gcd(a, b) != 1:
                continue
            for x in range(-8, 9):
                F = a * x * (x - 1) // 2 + b * x
                if a % 4 == 2:
                    d, beta = a // 2, (b - a // 2) // 2
                    require(gcd(d, beta) == 1 and d * F == (d * x + beta)**2 - beta**2)
                else:
                    m, r, K = ((2*a, 2*b-a, 8*a) if a % 2
                               else (a, b-a//2, 2*a))
                    require(gcd(r, m) == 1 and r % 2 == 1)
                    require(K * F + r**2 == (m*x+r)**2)
                    require(K % (2*m) == 0 and K % 8 == 0)
                tested += 1
    print(f"Root identities and local moduli ({tested} cases) OK")


def table_after(tex, marker):
    block = tex.split(marker, 1)[1]
    return block.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]


def orbit(b, d):
    out = set()
    while b not in out:
        out.update((b, (-b) % d))
        b = 2 * b % d
    return out


def allowed_tuples(s, d, t, signed):
    possible = [u for u in range(isqrt(4*s) + 1)
                if (u-t) % d == 0 or (signed and (u+t) % d == 0)]
    return [us for us in combinations_with_replacement(possible, 4)
            if sum(u*u for u in us) == 4*s]


def check_seed_tables(tex):
    # Read the actual tables being typeset, so transcription changes are tested.
    pos = table_after(tex, "For smaller $d$ the following table")
    rows = [tuple(map(int, row)) for row in
            re.findall(r"(\d+)&(\d+)&(\d+)&(\d+)", pos)]
    expected = {(d, t) for d in (3, 5, 7) for t in range(d//2 + 1, d)}
    require({row[:2] for row in rows} == expected and len(rows) == len(expected))
    for d, t, s1, s3 in rows:
        for s, sign in ((s1, 1), (s3, 3)):
            require(odd(s) % 4 == sign and (s - t*t) % d == 0)
            require(s != t*t and 4*(s-t*t) < d*(d+2*t))
            require(not allowed_tuples(s, d, t, False), d, t, s)
    signed = table_after(tex, r"For $7\le d<43$")
    rows = [tuple(map(int, row)) for row in re.findall(
        r"(\d+)&(\d+)&\$\((\d+),(\d+)\)\$&\$\((\d+),(\d+)\)\$", signed)]
    require(len(rows) == 23)
    covered = {d: set() for d in range(7, 43, 2)}
    for d, b, s1, t1, s3, t3 in rows:
        orb = orbit(b, d)
        require(not covered[d].intersection(orb), d, b)
        covered[d].update(orb)
        for s, t, sign in ((s1, t1, 1), (s3, t3, 3)):
            require(t in orb and 0 < 2*t < d and odd(s) % 4 == sign)
            require(s % d == t*t % d and s != t*t, d, b, s, t)
            require(4*(s-t*t) < d*(d-2*t) or (d, s, t) == (7, 11, 2))
            require(not allowed_tuples(s, d, t, True), d, t, s)
    for d, units in covered.items():
        require(units == {b for b in range(d) if gcd(b, d) == 1}, d)
    for d in range(9, 302, 2):
        for t in range(1, d):
            if 2*t > d:
                vals = [t*t+j*d for j in range(1, 5)]
                require({1, 3} <= {v % 4 for v in vals})
                require(4 * (max(vals)-t*t) < d * (d+2*t))
            elif d >= 43:
                cutoff4 = 4*t*t + d*(d-2*t)
                vals = range(t*t % d or d, (cutoff4+3)//4, d)
                require(len(vals) >= 8 and {1, 3} <= {v % 4 for v in vals if v != t*t})
    print("All nonnegative and signed seed tables, orbits and sample large moduli OK")


def check_tiny_moduli():
    for s in (6, 11, 46):
        require(not allowed_tuples(s, 5, 1, True))
    for B in range(81):
        for parity in (0, 1):
            s = (6 if B % 3 == 0 else
                 next(s for s in (11, 46) if (s+B) % 3 == 0))
            vals = [(s*pow(4, k, 81)+B) % 81 for k in range(parity, 18, 2)]
            require(any((z % 3 == 0 and z % 9 != 0) or
                        (z % 27 == 0 and z != 0) for z in vals), B, parity)
    for s in (1, 7):
        reps = allowed_tuples(s, 3, 1, True)
        require(reps and all(len(set(us)) < 4 and set(us) <= {1, 2, 4, 5}
                             for us in reps))
    for s, want in ((2, [(0, 0, 2, 2)]), (6, [(0, 2, 2, 4)])):
        require(allowed_tuples(s, 1, 0, True) == want)
    H = ((1,1,1,1), (1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1))
    for v in product(range(-4, 5), repeat=4):
        norm = sum(x*x for x in v)
        if norm % 3 == 1:
            w = tuple(sum(a*b for a, b in zip(row, v)) for row in H)
            require(sum(y*y for y in w) == 4*norm)
            require(all(x % 3 for x in v) or all(y % 3 for y in w))
    print("Small moduli, all 81 residue classes for the modulus-five argument, Hadamard lift OK")


def check_dyadic(tex):
    for mods in product((0, 1, 4), repeat=4):
        if sum(mods) % 8 == 0:
            require(all(z % 4 == 0 for z in mods))
    for n in range(-4096, 4097):
        if n and not square2(n):
            t = -n
            while t % 4 == 0:
                t //= 4
            require(t % 8 in {1, 2, 3, 5, 6})
    for B in range(-100, 101):
        if not B or not square2(-B):
            continue
        T = 1 << (v2(B) + 10)
        require(v2(T+B) % 2 == 0 and odd(T+B) % 8 == 7)
        require(odd(T+2*B) % 8 == 7 and odd(T+3*B) % 8 == 5)
    vals = [n for n in range(9) if square2(n)]
    require([t for t in combinations_with_replacement(vals, 4) if sum(t) == 8]
            == [(0, 0, 4, 4)])
    for d in range(3, 111, 2):
        for beta in range(1, d):
            if gcd(d, beta) == 1:
                s = 4*beta**2 % d
                candidates = [u for u in range(s, 4*s+1, d) if square2(u)]
                reps = [t for t in combinations_with_replacement(candidates, 4)
                        if sum(t) == 4*s]
                require(reps == ([(s,)*4] if square2(s) else []))
    row = table_after(tex, "At two we impose the")
    quads = [tuple(map(int, q)) for q in re.findall(
        r"\((\d+),(\d+),(\d+),(\d+)\)", row)]
    require(len(quads) == 6)
    for residue, quad in zip((1, 2, 3, 5, 6, 7), quads):
        require(sum(x*x for x in quad) % 8 == residue)
        require(all(v2(x) <= 2 for x in quad))
        for M in range(residue, 1024, 8):
            rest = sum(x*x for x in quad[1:])
            require(any((x*x+rest-M) % 1024 == 0 for x in range(1, 1024, 2)
                        if x % 8 in (1, 3)))
    for s in range(2, 10):
        for r in (-3, -1, 1, 5, 7):
            q = 2**s
            require(len({(r*u+(q//2)*u*u) % q for u in range(q)}) == q)
    print("Dyadic descent, one-element obstruction and four-coordinate residue table OK")


def check_reverse():
    checked = 0
    for B in range(-25, 26, 2):
        for s in (1, 2, 4, 6, 7, 11, 19, 21, 31):
            if odd(s) % 4 != (3 if B > 0 else 1):
                continue
            for L in (1, 2, 3, 4):
                for k0 in range(L):
                    j = 0
                    while j < 3 or j % L != (-k0) % L or abs(B)*4**j <= s:
                        j += 1
                    n = abs(s+B*4**j)
                    require(odd(n) % 4 == 3)
                    u = odd(n)
                    p = 3
                    while True:
                        if u % p == 0:
                            e = 0
                            while u % p == 0:
                                u //= p
                                e += 1
                            if p % 4 == 3 and e % 2:
                                break
                        p += 2
                        if p*p > u and u > 1:
                            p = u
                    require(is_prime(p))
                    mod = p**(e+1)
                    # Euler's totient is a usable multiple of the order.
                    step = lcm(L, p**e*(p-1))
                    k = -j + step * ((j + 100 + step - 1)//step)
                    for t in (k, k+step, k+2*step):
                        require(t % L == k0)
                        r = (s*pow(4, t, mod)+B) % mod
                        require(r % p**e == 0 and r != 0)
                    checked += 1
    for B in range(-20, 21):
        if B:
            for s in range(1, 26):
                for k in range(16, 23):
                    for step in (1, 2, 3):
                        require(not (square(s*4**k+B) and square(s*4**(k+step)+B)))
    print(f"Reverse-exponent certificates ({checked} progressions) and unary tests OK")


def check_prime_obstruction():
    primes = [p for p in range(5, 1500) if is_prime(p)]
    count = 0
    for a in (12, 24, 36, 60, 84, 132):
        for r in range(a):
            if gcd(a, r) != 1:
                continue
            sigma = 1 if r % 3 == 1 else -1
            for p in primes:
                if (p-sigma*r) % odd(a) or (p+sigma*r) % (2**v2(2*a)):
                    continue
                require((p*p-r*r) % (2*a) == 0)
                M = 3*p*p
                R = isqrt(M)
                roots = range(-R+(r+R) % a, R+1, a)
                squares = {x*x for x in roots}
                require(not any(M-u-v in squares for u in squares for v in squares),
                        a, r, p)
                count += 1
    require(count >= 500, count)
    print(f"Prime obstruction by direct root enumeration ({count} congruent primes/classes) OK")


def check_local_counts():
    for d in range(1, 28, 2):
        units = [u for u in range(d) if gcd(u, d) == 1]
        squares = Counter(u*u % d for u in range(d))
        counts = Counter({0: 1})
        for _ in range(4):
            out = Counter()
            for a, A in counts.items():
                for b, B in squares.items():
                    out[(a+b) % d] += A*B
            counts = out
        primes = [p for p in range(2, d+1) if d % p == 0 and is_prime(p)]
        expect = d**3 * prod(p*p-1 for p in primes) // prod(p*p for p in primes)
        require(all(counts[w] == expect for w in units))
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        c = Counter(x*x % (p*p) for x in range(p*p))
        require(max(c.values()) <= p)
        for M in range(1, p):
            terms = [pow((x*x-M) % p, (p-1)//2, p) for x in range(p)]
            require(sum(-1 if a == p-1 else a for a in terms) == -1)
    # Independent convolution. The lower bound below is a consequence of
    # Cauchy and Jacobi; the upper bound in Lemma 11 is an analytic theorem.
    cap = 4096
    roots = [x*x for x in range(-isqrt(cap), isqrt(cap)+1)]
    ways = [1] + [0]*cap
    for _ in range(3):
        ways = [sum(ways[m-z] for z in roots if z <= m) for m in range(cap+1)]
    sigma = [0]*(cap+1)
    for d in range(1, cap+1):
        if d % 4:
            for M in range(d, cap+1, d):
                sigma[M] += d
    for M in range(1, cap+1):
        count = [ways[M-z] for z in roots if z <= M]
        require(sum(count) == 8*sigma[M])
        require(sum(r*r for r in count)*len(count) >= (8*sigma[M])**2)
    print("Odd local class counts, character means, Jacobi and moment identities OK")


def ordered_quadruples(weights, total, distinct):
    """Count ordered quadruples of indices from (root square, multiplicity)."""
    # DP over possible root magnitudes. Each insertion of j copies chooses
    # their positions among the i+j ordered slots already assigned.
    from math import comb
    dp = [Counter() for _ in range(5)]
    dp[0][0] = 1
    for value, multiplicity in weights.items():
        for i in range(3, -1, -1):
            for j in range(1, (1 if distinct else 4-i) + 1):
                if i+j > 4:
                    continue
                scale = comb(i+j, j) * multiplicity**j
                for cost, ways in dp[i].items():
                    if cost+j*value <= total:
                        dp[i+j][cost+j*value] += scale*ways
    return dp[4][total]


def check_normalizations():
    count = 0
    for d, beta, c, g in [(1, 0, 0, 1), (1, -2, 9, 2), (3, -1, 0, 1),
                           (3, 1, 1, 3), (5, -2, 1, 2), (7, 4, -1, 1)]:
        B = d*c-g*beta**2
        for signed in (False, True):
            for k in range(5):
                for W in range(1, 18):
                    M = 4**k * W
                    if W % 4 == 0 or (M-4*beta**2) % d:
                        continue
                    n = (g*M+4*B)//d
                    if n <= 0 or M > 1200:
                        continue
                    omitted = {2, 5, 11}
                    # Enumerate original indices using a generous independent bound.
                    direct = Counter()
                    bound = (isqrt(M)+abs(beta))//d + 2
                    for x in range(-bound if signed else 0, bound+1):
                        val = g*(d*x*x+2*beta*x)+c
                        if 0 < val <= n and val not in omitted:
                            direct[(d*x+beta)**2] += 1
                    scale = 2**max(0, k-1)
                    V = M//scale**2
                    scaled = Counter()
                    for u in range(-isqrt(V), isqrt(V)+1):
                        z = u*scale
                        if (z-beta) % d or (not signed and z < beta):
                            continue
                        value = (g*z*z+B)//d
                        if 0 < value <= n and value not in omitted:
                            scaled[u*u] += 1
                    for distinct in (False, True):
                        require(ordered_quadruples(direct, M, distinct) ==
                                ordered_quadruples(scaled, V, distinct),
                                d, beta, c, g, signed, k, W, distinct)
                        count += 1
    require(count >= 250)
    print(f"Normalized and direct four-term counts with omissions ({count} comparisons) OK")


def check_deletion():
    # A finite instance of the construction with delta=1/2 for squares.
    # Absolute roots up to 2^12 suffice for n <= 2^24. Use only integers:
    # v2(z)>=log_2(z)/2-1 iff 4^(v2+1)>=z, and odd(z)>log_2(2+z)
    # iff 2^odd(z)>2+z. The strict comparison is important.
    def deleted(z):
        return z != 0 and 4**(v2(z)+1) >= z and 2**odd(z) > 2+z
    k = 6
    scale = 2**(k-1)
    alive = [j for j in range(129) if not deleted(j*scale)]
    require(all(j == 0 or odd(j) <= 12 for j in alive))
    sums2 = {x*x+y*y for x in alive for y in alive}
    sums4 = {x+y for x in sums2 for y in sums2}
    missed = sum(4*s not in sums4 for s in range(2048, 4097))
    require(missed > 0)
    require(all(not deleted(j*2**20) for j in range(1, 20)))
    print(f"Finite deletion example: {missed} certified failures among 2049 scaled targets")


def main():
    tex = Path(__file__).with_name("quadratics.tex").read_text(encoding="utf-8")
    check_examples()
    check_identities()
    check_seed_tables(tex)
    check_tiny_moduli()
    check_dyadic(tex)
    check_reverse()
    check_prime_obstruction()
    check_local_counts()
    check_normalizations()
    check_deletion()
    print("All finite checks passed. No asymptotic threshold is inferred.")


if __name__ == "__main__":
    main()
