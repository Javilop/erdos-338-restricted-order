"""Independent check of all seven modular identities by log derivatives.

No series products or ideal arithmetic are used. This confirms finite
coefficients. The argument for the modular spaces is in the article.
"""
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O.")

N = 700
SIG = [0]*(N+1)
for d in range(1, N+1):
    for j in range(d, N+1, d):
        SIG[j] += d


def V(a, n, divisor=1):
    return 0 if n % divisor else a[n//divisor]


def series(exps):
    # q^(-k) prod eta(dz)^e_d has constant term one and log derivative
    # (q d/dq) log = -sum_n sum_d e_d*d*sigma(n/d)*q^n.
    k, rem = divmod(sum(d*e for d, e in exps.items()), 24)
    assert rem == 0 and k > 0
    logd = [-sum(e*d*V(SIG, n, d) for d, e in exps.items()) for n in range(N+1)]
    a = [1]
    for n in range(1, N+1-k):
        q, r = divmod(sum(a[n-i]*logd[i] for i in range(1, n+1)), n)
        assert r == 0
        a.append(q)
    return [0]*k + a


def double(a, b, c):
    # Enumerate exactly by 4af = (2ax+by)^2 + D*y^2.
    D = 4*a*c-b*b
    r = [0]*(N+1)
    Y = isqrt(4*a*N//D)
    for y in range(-Y, Y+1):
        U = isqrt(4*a*N-D*y*y)
        for u in range(-U, U+1):
            if (u-b*y) % (2*a) == 0:
                n, rem = divmod(u*u+D*y*y, 4*a)
                assert rem == 0
                r[n] += 1
    assert r[0] == 1
    return [sum(r[i]*r[n-i] for i in range(n+1)) for n in range(N+1)]


def main():
    H = series({1: 2, 11: 2})
    F = series({2: 2, 10: 2})
    B = series({4: 5, 10: 1, 40: 2, 2: -1, 8: -2, 20: -1})
    G = [f+2*b for f, b in zip(F, B)]
    S = [SIG[n]+5*V(SIG, n, 5) for n in range(N+1)]
    for level, series_data in ((11, H), (20, F), (40, G)):
        a = series_data
        assert a[1] == 1
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            for m in range(1, N//p+1):
                correction = p*V(a, m, p) if level % p else 0
                assert a[p*m]+correction == a[m]*a[p]
    for c in (1, 2, 3):
        D = 4*c-1
        r = double(1, 1, c)
        for n in range(1, N+1):
            assert (D-1)*r[n] == 24*(SIG[n]-D*V(SIG, n, D)) + (16*H[n] if D == 11 else 0)
    for f, scale in (((1, 0, 5), 8), ((2, 2, 3), -4),
                     ((1, 0, 10), 6), ((2, 0, 5), -6)):
        r = double(*f)
        for n in range(1, N+1):
            if abs(scale) == 6:
                prediction = (2*S[n]-2*V(S, n, 2)+4*V(S, n, 4)-16*V(S, n, 8)
                              + 4*F[n]+8*V(F, n, 2)+scale*G[n])
            else:
                prediction = 4*S[n]-16*V(S, n, 4)+scale*F[n]
            assert 3*r[n] == prediction
        print(f, "initial counts", r[1:13 if abs(scale) == 6 else 7])
    print("PASS seven series through", N, "and Hecke checks for primes through 31")


if __name__ == "__main__":
    main()
