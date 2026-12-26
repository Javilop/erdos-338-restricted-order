"""Finite checks for the fourth-power appendix. Run python3 -I quartic-check.py."""

from collections import Counter
from math import isqrt

SEED = (1, 3, 5, 7, 13, 15, 21, 23, 35, 37, 39, 41, 43, 45, 51, 55)


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def tower(j):
    return 31 * 16**j


def check_small_targets():
    """Exhaust every positive root, with either parity, through 31 times 16**4."""
    bound = tower(4)
    mask = (1 << (bound + 1)) - 1
    # Bit t of row k records a sum t of k distinct fourth powers.
    rows = [1] + [0] * 16
    for x in range(1, isqrt(isqrt(bound)) + 1):
        for k in range(min(16, x), 0, -1):
            rows[k] |= (rows[k - 1] << (x**4)) & mask
    for j in range(5):
        check(all((row >> tower(j)) & 1 == 0 for row in rows),
              f"unexpected representation for j={j}")
    print("All positive roots checked for j=0,...,4. No distinct sum of size at most 16.")


def subsets(roots):
    for mask in range(1 << len(roots)):
        chosen = tuple(x for k, x in enumerate(roots) if mask & (1 << k))
        yield chosen, sum(x**4 for x in chosen)


def construct_seed():
    """Search the two halves of the odd roots up to 55 independently."""
    left = {}
    for roots, total in subsets(range(1, 28, 2)):
        left.setdefault((len(roots), total), roots)
    for roots, total in subsets(range(29, 56, 2)):
        other = left.get((16 - len(roots), tower(5) - total))
        if other is not None:
            return other + roots
    raise ArithmeticError("No sixteen-root certificate found")


def check_seed():
    minimum = sum(x**4 for x in range(1, 32, 2))
    check(minimum == 3_344_528 > tower(4), "odd minimum")
    check(len(SEED) == len(set(SEED)) == 16, "cardinality")
    check(all(x > 0 and x % 2 for x in SEED), "positive odd roots")
    totals = [sum(x**4 for x in SEED[i:i+4]) for i in range(0, 16, 4)]
    check(totals == [3108, 553508, 8513988, 23435252], "block sums")
    check(sum(totals) == tower(5) == 32_505_856, "target")
    print("Minimum odd sum", minimum, "and seed block sums", totals)
    candidate = construct_seed()
    check(len(set(candidate)) == len(candidate) == 16, "constructed cardinality")
    check(sum(x**4 for x in candidate) == tower(5), "constructed target")
    print("Constructed odd roots for j=5", candidate)


def check_local_samples():
    """Illustrations of the local calculations. The general proof is in the text."""
    for ell in range(4, 17):
        modulus = 2**ell
        hits = Counter(pow(x, 4, modulus) for x in range(1, modulus, 2))
        expected = {t: 8 for t in range(1, modulus, 16)}
        check(hits == expected, f"unit fibres at 2^{ell}")
    for p in range(3, 252, 2):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        singles = {pow(x, 4, p) for x in range(p)}
        pairs = {(x + y) % p for x in singles for y in singles}
        check(len({(x + y) % p for x in pairs for y in pairs}) == p,
              f"coverage at p={p}")
    print("Local checks passed through 2^16 and for odd primes through 251.")


if __name__ == "__main__":
    check_small_targets()
    check_seed()
    check_local_samples()
