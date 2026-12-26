"""Independent counts for the six universal doubles. Python 3 standard library."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O.")


def counts(b, c, bound):
    v = [0]*(bound+1)
    # 2f >= x^2 + c*y^2 on these forms. Enumerate the full symmetric box.
    X, Y = isqrt(2*bound), isqrt(2*bound//c)
    for y in range(-Y, Y+1):
        for x in range(-X, X+1):
            t = x*x+b*x*y+c*y*y
            if t <= bound:
                v[t] += 1
    assert v[0] == 1
    return v


def sigma(bound):
    s = [0]*(bound+1)
    for d in range(1, bound+1):
        for n in range(d, bound+1, d):
            s[n] += d
    return s


def prime_level(b, c):
    D = 4*c-b*b
    assert D in (3, 7)
    R = counts(b, c, 2000)
    s = sigma(2000)
    for n in range(1, 2001):
        total = sum(R[m]*R[n-m] for m in range(n+1))
        m = n
        while m % D == 0:
            m //= D
        assert (D-1)*total == 24*s[m]
        assert total > 0
        if n % 2 == 0:
            assert (total == R[n//2]**2) == (D == 3 and m == 2)
    print("Theta and diagonal checks through 2000 at level", D)


def loeschian(bound=200000):
    r = counts(1, 1, bound)
    a = [n for n in range(1, bound+1) if r[n]]
    # Test the D=3 and D=12 equality of supports independently.
    assert list(map(bool, r)) == list(map(bool, counts(0, 3, bound)))
    failures = []
    for n in range(1, bound+1):
        if r[n]:
            continue
        for x in a:
            if x*2 >= n:
                assert x*2 == n
                failures.append(n)
                break
            if r[n-x]:
                break
        else:
            raise AssertionError(n)
    predicted = []
    n = 2
    while n <= bound:
        predicted.append(n)
        n *= 3
    assert failures == predicted
    assert a[:3] == [1, 3, 4]
    for n in failures[2:]:
        assert n % 18 == 0
        triple = [k*(n//18) for k in (1, 4, 13)]
        assert sum(triple) == n and len(set(triple)) == 3
        assert all(r[t] for t in triple)
    print("Loeschian failures through", bound, failures, "and for three", failures[:2])


def universal():
    # A finite check also sufficient if invoking the 290-theorem.
    for b in (0, 1):
        for c in (1, 2, 3):
            r = counts(b, c, 290)
            for n in range(1, 291):
                assert any(r[i] and r[n-i] for i in range(n+1))
                if (b, c) in ((0, 1), (0, 2), (1, 2)):
                    assert any(r[i] and r[n-i] for i in range((n+1)//2))
    print("Six ordinary doubles and the three equality rows through 290")


if __name__ == "__main__":
    universal()
    prime_level(1, 1)
    prime_level(1, 2)
    loeschian()
    print("PASS")
