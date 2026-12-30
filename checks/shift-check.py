#!/usr/bin/env python3
"""Independent finite checks for the comb construction and the sharp examples.

All arithmetic uses Python integers. The column calculations project the
restricted sumset onto the listed centre sums, including doubled centres.
The clique search enumerates possible vertices from edge weights, without
assuming rigidity, a reflection formula or a bound on the vertex set.
These are finite tests, not proofs of the asymptotic statements.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import chain, combinations, combinations_with_replacement, product


def check(ok, *context):
    if not ok:
        raise RuntimeError("check failed: " + " ".join(map(str, context)))


@lru_cache(None)
def pp(i, k):
    return 17 * (32 ** (4 * ((i+2)**2 + i+2) + 2)
                 + 32 ** (4 * ((i+2)**2 + k) + 3))


@lru_cache(None)
def offs(t):
    return 17 * 32 ** (4*t+1) + 1


def line(p):
    return 120*p + 14


def lo(i):
    return i if i % 2 else 0


def touch(i, j):
    return i == j or i+1 == lo(j) or j+1 == lo(i)


def filler(b):
    return {(b*r) % 17 for r in (4, 6, 9, 10, 12, 14)}


def filler_checks():
    for b in range(1, 17):
        f = filler(b)
        check(len(f) == 6 and f.isdisjoint({0, b, 17-b}), "filler residues", b)
        check({(x+y) % 17 for x in f for y in f} == set(range(1, 17)),
              "filler sum residues", b)
        # One complete period. The small representative stays fixed
        # under subsequent lifts of the larger summand by 17.
        for n in range(51, 68):
            found = any(x < n-x and (n-x) % 17 in f for x in f)
            check(found == (n % 17 != 0), "filler lift", b, n)


def cells(first, last):
    return {(i, k): pp(i, k) for i in range(first, last+1) for k in range(i+2)}


def sparse_column(points, b, marked, omit_zero_key=False):
    """The non-filler part of hub, computed from the actual shifted values."""
    q = set()
    for (i, _), p in points.items():
        plus = {2*i+1, 2*(i+1)}
        minus = {2*i+1, 2*lo(i), 0}
        if omit_zero_key:
            minus.discard(0)
        q.update(p + b*offs(t) for t in plus)
        q.update(p - b*offs(t) for t in minus)
        if i in marked:
            q.update((p, p + b*offs(0)))
    check(min(q) > 0, "positive sparse column")
    return q


def targets(points):
    """All tested sums are below the first possible later shifted entry."""
    last = max(i for i, _ in points)
    cap = 2 * max(points.values())
    # In cell j the leading exponent is 4*((j+2)^2+j+2)+2.
    # It grows faster than the largest shift exponent 4*(2*j+2)+1.
    # Thus this lower bound for each later cell increases with j.
    j = last+1
    lower = 17 * 32 ** (4*((j+2)**2+j+2)+2) - 16*offs(2*j+2)
    check(cap < lower, "next-cell guard", last)
    return {p+q for p, q in combinations_with_replacement(points.values(), 2)}


def projection(values, wanted, b):
    """Calculate all sparse sums of distinct entries in the target set.

    No filler has its negative among the filler or sparse residues.
    Hence a target (always zero modulo 17) cannot use the infinite filler.
    """
    bins = [[] for _ in range(17)]
    for v in values:
        bins[v % 17].append(v)
    check(all(not bins[-f] for f in filler(b)), "filler would contribute", b)
    zero = (x+y for x, y in combinations(bins[0], 2))
    opposite = (x+y for r in range(1, 9) for x in bins[r] for y in bins[17-r])
    return wanted.intersection(chain(zero, opposite))


def basis_member(n, source, q, f):
    """Use the original positive multiples and three tags, not a row oracle.

    Callers supply all special indices needed by their membership queries.
    """
    if n in (1, 4, 10):
        return True
    if n <= 0 or n % 3:
        return False
    t, r = divmod(n // 3, 40)
    if r in (24, 31, 33, 34):
        return False
    if r == 0:
        return t not in source
    if r == 1 and t:
        return t not in q and t % 17 not in f
    return r != 3 or t == 0


def tag_vertex(n, present):
    """At residue two, any distinct representation needs two of the tags."""
    check(n % 3 == 2, "tag search residue")
    for x, y in combinations((1, 4, 10), 2):
        rem = n-x-y
        if rem == 0 or (rem > 0 and rem % 3 == 0 and present(rem)):
            return True
    return False


def neighbours(points, hits, j):
    return {i for i in range(j) if (i, 0) in points and pp(i, 0)+pp(j, 0) in hits}


def periodic_checks():
    total = incidence_count = 0
    last = 8
    for start in (0, 1):
        points = cells(start, last)
        source = set(points.values())
        wanted = targets(points)
        for b in range(1, 17):
            f = filler(b)
            for period in (1, 2, 3):
                probe = 2*(start+period)
                for word in product((False, True), repeat=period):
                    marked = {i for i in range(start, last+1) if word[(i-start) % period]}
                    q = sparse_column(points, b, marked)
                    hits = projection(q, wanted, b)
                    first = next(i for i in range(last+1)
                                 if not basis_member(120*pp(i, 0), source, q, f))
                    check(first == start, "starting cell", start, b, word)
                    # Compare numerical membership with the network rule
                    # independently for all slots, including the diagonal.
                    for ((i, k), p), ((j, l), s) in combinations_with_replacement(points.items(), 2):
                        expected = i in marked or j in marked or touch(i, j)
                        check(((p+s) in hits) == expected, "hub", b, word, i, k, j, l)
                        incidence_count += 1
                    tested = neighbours(points, hits, probe)
                    check(bool(tested) == any(word), "periodic verdict", start, b, word)
                    for j in range(start, last+1):
                        rows = neighbours(points, hits, j)
                        expected = {i for i in range(start, j)
                                    if i in marked or j in marked or touch(i, j)}
                        check(rows == expected, "meter", start, b, word, j)
                        if j % 2 == 0:
                            for i in rows:
                                phases = {start + (c-start) % period for c in (i, j)}
                                check(bool(phases & tested), "incidence transport", i, j, word)
                    if not any(word):
                        # An odd column can give the opposite verdict.
                        check(bool(neighbours(points, hits, probe-1)), "odd-column control")
                    total += 1
    print(f"PASS periodic tests covered {total} parameter choices and {incidence_count} slot pairs "
          "(starts 0,1, b=1..16, periods 1..3, cells through 8)")


def extension_checks():
    total = 0
    points = cells(0, 5)
    source = set(points.values())
    wanted = targets(points)
    for b in (1, 16):
        f = filler(b)
        for left, right, marked in ((0, 1, {2, 5}), (2, 3, {1, 4})):
            q = sparse_column(points, b, marked)
            base = projection(q, wanted, b)
            slots = [p for (i, _), p in points.items() if i in (left, right)]
            check(set(slots).isdisjoint(q), "slots must be new", left)
            for p in slots:
                for v in q:
                    s = p+v
                    if s % 17:
                        check(any(x < s-x and (s-x) % 17 in f for x in f),
                              "mixed pair filler", b, left)
            for bits in product((False, True), repeat=len(slots)):
                extra = {p for p, bit in zip(slots, bits) if bit}
                enlarged = q | extra
                check(projection(enlarged, wanted, b) == base, "support changed", b, left, bits)

                def present(n):
                    return basis_member(n, source, enlarged, f)

                for (i, k), p in points.items():
                    check((not present(120*p+3)) == (p in enlarged), "readQ", i, k)
                    check(tag_vertex(line(p), present) == (i not in marked and p not in extra),
                          "row mask", i, k, bits)
                total += 1
    # Deliberately violate the contact condition. The new edge must be visible.
    q = sparse_column(points, 1, {5})
    x, y = pp(0, 0), pp(2, 0)
    check(x+y not in projection(q, wanted, 1) and x+y in projection(q | {x, y}, wanted, 1),
          "non-touching control")
    # Removing key zero destroys the universal incidence for a selected cell.
    q = sparse_column(points, 1, {0})
    broken = sparse_column(points, 1, {0}, omit_zero_key=True)
    check(x+y in projection(q, wanted, 1) and x+y not in projection(broken, wanted, 1),
          "missing-key control")
    print(f"PASS {total} masks on cells (0,1) or (2,3) with b=1,16 "
          "preserved all centre sums through cell 5. Checked nonzero mixed witnesses.")


def cliques(labels):
    """All nonnegative integer K4s for the weight set of the input labels.

    For a<b<c<d, the opposite weights sum to R=a+b+c+d. Their
    lesser weights are u=a+b, v=a+c and p=min(b+c,a+d), strictly
    increasing. The last opposite pair may have two equal weights.
    Try both choices w=b+c and solve 2a=u+v-w.
    """
    weights = sorted({x+y for x, y in combinations(labels, 2)})
    groups = defaultdict(list)
    for u, z in combinations_with_replacement(weights, 2):
        groups[u+z].append(u)
    for total, low in groups.items():
        for u, v, p in combinations(low, 3):
            for w in {p, total-p}:
                twice = u+v-w
                if twice < 0 or twice % 2:
                    continue
                a = twice // 2
                b, c = u-a, v-a
                d = total - a - b - c
                if a < b < c < d:
                    yield (a, b, c, d)


def search_controls():
    # A direct vertex loop is feasible for tiny inputs. This tests the
    # weight algorithm even for repeated and coincident opposite sums.
    for labels in combinations(range(8), 5):
        weights = {x+y for x, y in combinations(labels, 2)}
        brute = {q for q in combinations(range(max(weights)+1), 4)
                 if all(x+y in weights for x, y in combinations(q, 2))}
        check(set(cliques(labels)) == brute, "weight-search control", labels)


def obstruction(r, lean_tail=False):
    marked = set(range(2, r+2))
    j = r+2 + r % 2   # first even cell after the last selected one
    points = cells(0, j+2)
    source = set(points.values())
    f = filler(1)
    q = sparse_column(points, 1, marked)
    extra = {pp(i, k) for i in (0, 1) for k in (0, 1)}
    wanted = targets(points)
    hits = projection(q | extra, wanted, 1)
    check(hits == projection(q, wanted, 1), "obstruction support", r)
    for t in (j, j+2):
        check(neighbours(points, hits, t) == marked, "exact local count", r, t)
    enlarged = q | extra

    def present(n):
        return basis_member(n, source, enlarged, f)

    low = [2] + [line(pp(i, k)) for i in range(r+2) for k in (0, 1)]
    check(all(not tag_vertex(n, present) for n in low), "restricted vertex among holes", r)
    check(present(1) and present(4) and all(present(n-8) for n in low[1:]),
          "missing collision witness", r)
    labels = low.copy()
    for h in range(3):
        m = 32 ** (64+4*h) if lean_tail else labels[-1]
        high = 360*m + 18
        check(high > labels[-1] and present(high) and present(high//3), "high collision", r)
        labels.append(high)
    check(len(labels) == 2*r+8 and labels == sorted(set(labels)), "label count", r)
    check(labels[-1] < line(pp(j, 0)), "challenge below observed column", r)
    holes = set(low)
    possible = set(cliques(labels))
    check(possible == set(combinations(labels, 4)), "unexpected nonnegative clique", r)
    check(all(q4[0] in holes for q4 in possible), "unblocked clique", r)
    # Removing one extra point restores a vertex. With the three high
    # vertices it is a genuine clique on the same challenge.
    repaired = low[1]
    repaired_q = (q | extra) - {pp(0, 0)}
    check(tag_vertex(repaired, lambda n: basis_member(n, source, repaired_q, f))
          and (repaired, *labels[-3:]) in possible, "restored-vertex control", r)
    # The next budget succeeds on a challenge with one additional
    # failed label. Use the third row of the first selected cell, or
    # enlarge the mask on cell 1 when r=0, keeping every tested sum.
    third = pp(2 if r else 1, 2)
    enlarged.add(third)
    check(projection(enlarged, wanted, 1) == hits, "extra row support", r)
    check(not tag_vertex(line(third), present) and present(line(third)-8),
          "extra failed collision", r)
    longer = sorted(labels + [line(third)])
    check(len(set(longer)) == 2*r+9 and longer[-1] < line(pp(j, 0)), "longer challenge")
    fresh = next((v for v in cliques(longer)
                  if all(x % 3 == 2 and tag_vertex(x, present) for x in v)), None)
    check(fresh and set(fresh).isdisjoint(longer), "no clique at 2r+9", r)
    return len(possible)


def all_missing_game():
    # Nine labels, each missing, in two touching cells. Any clique
    # obtained here necessarily uses four new vertices.
    points = cells(0, 4)
    source = set(points.values())
    extra = {p for (i, _), p in points.items() if i in (2, 3)}
    q = sparse_column(points, 1, set())
    f = filler(1)
    enlarged = q | extra

    def present(n):
        return basis_member(n, source, enlarged, f)

    hits = projection(enlarged, targets(points), 1)
    check(not neighbours(points, hits, 4), "local game needs an empty column")
    labels = sorted(map(line, extra))
    check(len(labels) == 9 and labels[-1] < line(pp(4, 0)), "local game range")
    check(all(not tag_vertex(x, present) for x in labels), "expected missing inputs")
    weights = {x+y for x, y in combinations(labels, 2)}
    fresh = {vertices for vertices in cliques(labels)
             if all(v % 3 == 2 and tag_vertex(v, present) for v in vertices)}
    check(fresh and all(set(q4).isdisjoint(labels) for q4 in fresh), "no fresh clique")
    check(all(u+v in weights for q4 in fresh for u, v in combinations(q4, 2)),
          "fresh clique has an unsupported edge")
    # A nonperiodic change strictly after the empty column preserves
    # every tested earlier sum but reverses the next even-column test.
    more = cells(0, 6)
    late = sparse_column(more, 1, {5, 6}) | extra
    check(projection(late, targets(points), 1) == hits, "early change in late-mark control")
    check(neighbours(more, projection(late, targets(more), 1), 6) == set(range(6)),
          "late marks invisible in control")
    print(f"PASS local game on 9 missing labels produced {len(fresh)} verified fresh cliques")


def main():
    filler_checks()
    periodic_checks()
    extension_checks()
    search_controls()
    all_missing_game()
    counts = [obstruction(r) for r in range(7)]
    check(obstruction(0, lean_tail=True) == counts[0], "ShiftEight tail")
    print(f"PASS obstructions on 2r+8 labels, r=0..6, blocked {counts} cliques. "
          "Checked the ShiftEight tail separately.")
    print("PASS two even columns had count r and 2r+9 labels gave a fresh clique")
    print("PASS controls included an odd column, non-touching additions, a missing key, "
          "56 brute-force comparisons, restored vertices and later marks")


if __name__ == "__main__":
    main()
