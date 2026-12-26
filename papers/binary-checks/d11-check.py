"""Independent counts for discriminant -11, including the complete small range."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O.")


def norm_counts(X):
    # 4f = (2x+y)^2 + 11y^2, so |y| <= B and |x| <= sqrt(X) + B.
    B = isqrt(4*X//11)+1
    counts = [0]*(X+1)
    for y in range(-B, B+1):
        for x in range(-isqrt(X)-B, isqrt(X)+B+1):
            m = x*x+x*y+3*y*y
            if m <= X:
                counts[m] += 1
    assert counts[0] == 1
    return counts


def check_exceptions(counts):
    X = len(counts)-1
    A = [n for n in range(1, X+1) if counts[n]]
    holes, single = [], []
    for n in range(1, X+1):
        if counts[n]:
            continue
        for a in A:
            if 2*a >= n:
                # Any residual exception must admit the ordinary double.
                assert 2*a == n
                holes.append(n)
                break
            if counts[n-a]:
                break
        else:
            raise AssertionError(n)
    for n in holes:
        if not any(counts[n-a-b] for a in A if 3*a < n
                   for b in A if b > a and 2*b < n-a):
            single.append(n)
    want, m = [], 2
    while m <= X:
        want.append(m)
        m *= 11
    assert holes == want and single == [2]
    print("Distinct two through", X, holes, "and distinct three", single)


def check_coefficients(counts, U=2000):
    a = [0, 1]+[0]*(U-1)
    sig = [0]*(U+1)
    for i in range(1, U+1):
        for j in range(i, U+1, i):
            sig[j] += i
        for step in (i, i, 11*i, 11*i):
            for j in range(U, step-1, -1):
                a[j] -= a[j-step]
    assert (a[2], a[4], a[8]) == (-2, 2, 0)
    for m in range(1, U+1):
        R = sum(counts[i]*counts[m-i] for i in range(m+1))
        main = sig[m]-(11*sig[m//11] if m % 11 == 0 else 0)
        assert 5*R == 12*main+8*a[m], m
        if m % 11:
            assert abs(a[m]) <= sig[m]
            if m % 2 == 0:
                assert 3*abs(a[m]) <= 2*sig[m]
                if m > 2:
                    assert R > counts[m//2]**2
        assert 3*counts[m]**2 <= (16 if m % 3 == 0 else 12)*m
    print("Theta, eta, diagonal and Hecke inequalities through", U, "OK")


if __name__ == "__main__":
    counts = norm_counts(1_000_000)
    check_exceptions(counts)
    check_coefficients(counts)
    print("PASS")
