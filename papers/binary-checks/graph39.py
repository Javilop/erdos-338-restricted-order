"""Exact graph threshold for f=x^2+xy+10y^2. The analytic tail is in the paper."""
from itertools import combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O.")


def pairs(X):
    return {i+j for i, j in combinations(X, 2)}


def main():
    N = 984
    Y_options = [(6, 8, 1), (2, 4, 9), (4, 6, 7)]
    for Y in Y_options:
        assert sum(t*t for t in Y) == 101
        assert [t % 2 for t in Y] == [0, 0, 1] and 0 < Y[0] < Y[1]
    for i in (0, 1):
        assert len({Y[i]**2-Y[2]**2 for Y in Y_options}) == 3
    assert 4*(N+1)-39*101 == 1

    A = {x*x+x*y+10*y*y
         for y in range(-isqrt(2*N//10), isqrt(2*N//10)+1)
         for x in range(-isqrt(2*N), isqrt(2*N)+1)}
    A = sorted(t for t in A if 0 < t <= N)
    V = {sum(row) for size in range(4) for row in combinations(A, size)
         if sum(row) <= N}
    C = {2*a+b for a in A for b in [0]+A if 2*a+b <= N}
    holes = set(range(N+1)) - V
    bad = C - V
    assert holes == {2, 3, 6, 7, 8, 18, 24}
    assert bad == {2, 3, 6, 8, 18, 24}
    vertices = {0, 5, 9, 21}
    assert vertices <= V and pairs(vertices) <= pairs(bad)

    X = {2, 3, 6, 8, 18, 33, 48, 78}
    assert X <= C and len(X) == 8
    edges = pairs(X)
    assert max(edges) == 126
    U = sorted(t for t in V if t <= 126)
    assert len(U) == 120
    adj = {i: {j for j in U if i < j and i+j in edges} for i in U}
    triples = 0
    for i in U:
        for j in adj[i]:
            for k in adj[i] & adj[j]:
                triples += 1
                assert not (adj[i] & adj[j] & adj[k])
    assert triples == 251
    print("Holes", sorted(holes), "bad labels", sorted(bad), "clique", sorted(vertices))
    print("Labels", sorted(X), "vertices", len(U), "triangles", triples, "four-cliques 0")
    print("PASS threshold 9")


if __name__ == "__main__":
    main()
