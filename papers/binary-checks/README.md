# Finite checks for binary quadratic value sets

[Read the paper](../binary.pdf) · [LaTeX source](../binary.tex) · [The graph criterion](../four-vertices.pdf)

The main input is the set of positive values of a primitive positive definite integral binary quadratic form on the integer lattice. Its coefficients need not be known. A reader can decide equality from the six rows on page 1. The proof of the classification is in the paper. These are standard-library Python checks, separate from the Lean results in the repository.

## Reproduce the checks

From the repository root, use Python 3.10 or later with assertions enabled.

```sh
set -eu
for name in prefix11 ord2-list identity-check loeschian-check d11-check g1-check graph39 quartic-check poisson_checks; do
  python3 -IB "papers/binary-checks/$name.py"
done
```

The existing finite job also runs this list through `bash checks/check.sh`. None of the nine scripts needs network access, package installation or an input database.

| File | What to compare |
| --- | --- |
| [prefix11.py](prefix11.py) | Six exceptional prefixes among 148 possibilities. Eight fixed or five adaptive queries are optimal inside the first eleven positions. All 448 primitive triples of residues at 2 pass the test for divisibility by 32. The script also checks the shorter bound on examples. |
| [ord2-list.py](ord2-list.py) | The descent table, eta products, cusp orders and level 20 and 40 formulas through 500. The exhaustive integer calculation through 160000 in Section 5.3 gives the complete finite part of the proof for all four forms. |
| [identity-check.py](identity-check.py) | Independent expansions by logarithmic derivatives and a different lattice count. Seven identities through 700 and Hecke relations for primes through 31. |
| [loeschian-check.py](loeschian-check.py) | Six ordinary doubles through 290, the two prime-level identities through 2000, and the positive values and exceptions of discriminants −3 and −12 through 200000. |
| [d11-check.py](d11-check.py) | The equal-value diagonal and the eta identity through 2000. Through one million the only two-term failures are 2, 22, 242, 2662, 29282 and 322102. Only 2 fails with three terms allowed. |
| [g1-check.py](g1-check.py) | The divisor bound, square residues, exact rational reflections, changes of basis and cutoff arithmetic. In 80 constructed examples the sums use exactly three or four different positive values. |
| [graph39.py](graph39.py) | Section 7. The graph threshold is exactly 9 for the form [1,1,10]. The eight-label obstruction has 120 candidate vertices and 251 triangles. None extends to a four-clique. |
| [quartic-check.py](quartic-check.py) | The fourth-power certificate at exponent 5, exhaustive smaller targets in that sequence and sample local calculations. The asymptotic argument is in the appendix. |
| [poisson_checks.py](poisson_checks.py) | Appendix B. Check the divisor constants, complete sums by exact cyclotomic arithmetic, support cosets, dyadic and odd prime counts, and representation estimates for 2,626 binary forms. |

## Using the decision rule

Run this example from the repository root. The input to `decision` is the complete list of positive members through an explicitly supplied endpoint, including the information that all other positions through that endpoint are absent. It returns the two orders and a sufficient graph size, or `None` in the last position if the orders differ.

```python
from runpy import run_path
binary = run_path("papers/binary-checks/prefix11.py")
unequal = binary["different"]
decide = binary["decision"]

# The two order pairs in the example on page 1.
assert unequal([1, 4, 9, 10, 11])
assert not unequal([1, 4, 9, 10])
assert decide([1, 4, 9, 10, 11, 14, 16, 19, 25, 26], 30) == (2, 3, None)
h, hr, m = decide([1, 4, 9, 10, 12, 16, 22, 25, 30], 30)
assert (h, hr) == (3, 3) and m == 313600000000000003
```

For the general procedure read the least positive value `a` and the first value `r` outside `a` times the squares. Continue through `max(11, 3*r)`. The guard in `decision` detects some invalid prefixes. No finite prefix can certify the promise about the infinite input. For a common order of three or four, the second version now returns the cubic bound of Appendix B using 4ar. The example uses 59 bits. The earlier construction in Section 6 remains independently checked by g1-check.py. The output bound can be huge. The example above already illustrates the difference between that bound and the optimum of 9 from Section 7.

## Building the paper

The source is self-contained. With a cached Tectonic bundle, run `tectonic --untrusted -C --outdir papers papers/binary.tex` from the repository root. The paper also uses standard LaTeX packages including Latin Modern, microtype and TikZ. Tectonic may make several passes to resolve the references.
