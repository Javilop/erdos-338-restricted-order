"""Integer proof checks for ordinary order two. Run python3 -IB ord2-list.py."""
from fractions import Fraction
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run without -O so that all proof checks are active.")

FORMS = ((1, 0, 5), (2, 2, 3), (1, 0, 10), (2, 0, 5))
# Rows give the ordinary holes, the additional finite distinct-2 holes,
# the additional towers, the distinct-3 holes and the first repair in each tower.
TABLE = (
    ([3], [], [2, 12], [2, 3, 8], [(1, 6, 25), (1, 5, 6)]),
    ([1], [], [4, 6], [1, 4, 6, 16], [(2, 12, 50), (2, 7, 15)]),
    ([3, 6, 7, 31, 43], [22, 38], [2], [2, 3, 6, 7, 8], [(4, 9, 19)]),
    ([1, 3, 6, 11, 17, 19], [14], [4], [1, 3, 4, 6, 11, 16, 19], [(2, 7, 55)]),
)


def theta(f, n):
    # For 0 <= b <= a <= c, f(x,y) >= (a x^2 + c y^2)/2.
    a, b, c = f
    assert 0 <= b <= a <= c and a > 0
    r = [0]*(n+1)
    X, Y = isqrt(2*n//a), isqrt(2*n//c)
    for y in range(-Y, Y+1):
        for x in range(-X, X+1):
            t = a*x*x+b*x*y+c*y*y
            if t <= n:
                r[t] += 1
    assert r[0] == 1
    return r


def list_test():
    keep, rejected = [], {}
    for e in (0, 1):
        m = 2**(e+1)
        for a in range(1, m+1):
            for t in range(a//2+1):
                for c in range(a, 3*m+1):
                    f = a, 2*t, c
                    if gcd(*f) != 1 or (a*c-t*t) % (4*2**e) != 2**e:
                        continue
                    r = theta(f, 3*m)
                    missed = [v for v in (m, 3*m)
                              if not any(r[i] and r[v-i] for i in range(v+1))]
                    print("test", e, f, "misses", missed)
                    if missed:
                        rejected[f] = missed
                    else:
                        keep.append(f)
    assert sorted(keep) == sorted(FORMS + ((1, 0, 1), (1, 0, 2)))
    assert set(rejected) == {(2, 2, 5), (2, 0, 9), (3, 2, 9)}
    assert 6 in rejected[2, 2, 5] and 12 in rejected[2, 0, 9] and 4 in rejected[3, 2, 9]


def eta_product(level, fac, n):
    v = sum(k*u for k, u in fac.items())
    assert sum(fac.values()) == 4 and not v % 24
    assert sum((level//k)*u for k, u in fac.items()) % 24 == 0
    param = Fraction(1)
    for k, u in fac.items():
        assert level % k == 0
        param *= Fraction(k)**u
    for m in (param.numerator, param.denominator):
        assert isqrt(m)**2 == m
    orders = []
    for c in range(1, level+1):
        if level % c:
            continue
        order = Fraction(level, 24*gcd(c*c, level))*sum(
            u*Fraction(gcd(c, d)**2, d) for d, u in fac.items())
        assert order > 0 and order.denominator == 1
        orders.append(order.numerator)
    print("Cusp orders", level, orders)
    assert orders == {20: [1]*6, 40: [1, 1, 3, 1, 1, 1, 1, 3]}[level]
    a = [int(j == v//24) for j in range(n+1)]
    for k, u in fac.items():
        for step in range(k, n+1, k):
            for _ in range(abs(u)):
                # Descend for multiplication, ascend for formal division.
                if u > 0:
                    for j in range(n, step-1, -1):
                        a[j] -= a[j-step]
                else:
                    for j in range(step, n+1):
                        a[j] += a[j-step]
    return a


def sturm(n=500):
    F = eta_product(20, {2: 2, 10: 2}, n)
    B = eta_product(40, {4: 5, 10: 1, 40: 2, 2: -1, 8: -2, 20: -1}, n)
    G = [x+2*y for x, y in zip(F, B)]
    assert F[1:4] == [1, 0, -2] and B[1:4] == [0, 0, 1]
    assert G[3] == G[6] == G[9]+3*G[1] == 0
    assert (F[5], G[5]) == (-1, 1)
    sig = [0]*(n+1)
    for d in range(1, n+1):
        for j in range(d, n+1, d):
            sig[j] += d

    def S(j, d):
        return ((sig[j//d] if not j % d else 0)
                + (5*sig[j//(5*d)] if not j % (5*d) else 0))

    for i, f in enumerate(FORMS):
        r = theta(f, n)
        for j in range(1, n+1):
            R = sum(r[x]*r[j-x] for x in range(j+1))
            if i < 2:
                pred = 4*(S(j, 1)-4*S(j, 4))+(8 if i == 0 else -4)*F[j]
            else:
                pred = (2*(S(j, 1)-S(j, 2)+2*S(j, 4)-8*S(j, 8))
                        + 4*F[j]+(0 if j % 2 else 8*F[j//2])+(6 if i == 2 else -6)*G[j])
            assert 3*R == pred, (i, j, R, pred)
            if j % (2 if i < 2 else 4) == 0:
                u = j
                while u % 2 == 0:
                    u //= 2
                assert R == 4*S(u, 1)
        print("Sturm coefficients through", n, "OK for", f)
    assert 256*81*16**3 < 4**4*27*25*7*11*13
    assert 20**4 == 160000 and 2*12**4 == 41472


def holes(bits, n):
    remaining = ((1 << (n+1))-2) & ~bits
    out = []
    while remaining:
        low = remaining & -remaining
        out.append(low.bit_length()-1)
        remaining ^= low
    return out


def finite(n=160000):
    assert n >= 160000 and len(FORMS) == len(TABLE) == 4
    for f, (ordinary, extra, towers, d3, repairs) in zip(FORMS, TABLE):
        r = theta(f, n)
        A = [x for x in range(1, n+1) if r[x]]
        # Earlier values supply the strictly smaller term of every distinct pair.
        earlier = distinct = doubles = 0
        for x in A:
            distinct |= earlier << x
            earlier |= 1 << x
            doubles |= 1 << (2*x)
        distinct |= earlier
        ordinary_holes = holes(distinct | doubles, n)
        assert ordinary_holes == ordinary
        want = ordinary + extra
        assert len(towers) == len(repairs)
        for base, row in zip(towers, repairs):
            x = base
            while x <= n:
                want.append(x)
                x *= 4
            assert len(set(row)) == len(row) == 3
            assert all(0 < z <= n and r[z] for z in row)
            # Each infinite progression has a repair that propagates by 4.
            tail = base
            while tail < sum(row):
                tail *= 4
            assert tail == sum(row) <= n
        got = holes(distinct, n)
        assert got == sorted(want), (f, got, want)
        fail = []
        for x in got:
            short = [z for z in A if z < x]
            if not any(i < j < x-i-j and r[x-i-j] for i in short for j in short):
                fail.append(x)
        assert fail == d3
        print(f, "ordinary", ordinary_holes, "distinct two", got, "distinct three", fail)


if __name__ == "__main__":
    list_test()
    sturm()
    finite()
    print("PASS")
