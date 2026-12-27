# Computing a graph bound from the positive values

[Manuscript](../oracle.pdf) · [LaTeX source](../oracle.tex) · [Binary estimates](../binary.pdf) · [All ranks](../all-ranks.pdf) · [Four-vertex criterion](../four-vertices.pdf)

Assume that the set consists of **all** positive values of one primitive positive definite integral quadratic form on a full integer lattice. Its coefficients and rank can be unknown. Supply the actual ordinary order h, a prefix endpoint T of at least two, and every member through T. Leaving out a member asserts that it is absent. The test cannot certify these input promises.

## Using the prefix algorithm

From the repository root, use Python 3.10 or later.

```python
from runpy import run_path
api = run_path("papers/oracle-checks/threshold.py")
first = api["first"]

assert first([1, 2], 2, 2)["m"] == 4
assert first([1, 3, 4, 7, 9], 11, 2) is None
certificate = first([1, 4, 9, 10], 10, 3)
assert certificate["T"] == 10
assert certificate["m"] == 160**80 + 3
```

[threshold.py](threshold.py) contains two entry points. `sufficient` tests the specified endpoint. `first` searches for the earliest passing endpoint in the prefix. A returned object gives a sufficient four-vertex size m and the finite witnesses used by the test. A result of `None` means that the present prefix is inconclusive. The manuscript proves that with the stated promises a search over increasing endpoints eventually succeeds exactly in the equality cases. For the second example the supplied set is a prefix of the exceptional form [1,0,3]. For the third it is a prefix of [1,1,10].

Computing the **least** graph size needs a separate finite search using the transport lemma of Section 7. The code only returns the sufficient bound. Even the smaller sufficient bounds can be very large.

## Reproducing the checks

```sh
python3 -IB papers/oracle-checks/oracle_checks.py
python3 -IB papers/binary-checks/poisson_checks.py
```

[oracle_checks.py](oracle_checks.py) loads the adjacent threshold.py and independently enumerates binary values and unions, reconstructs the ternary sublattices with the Chinese remainder theorem, checks the local hypotheses, and checks the exponents and the sparse obstruction. The [binary script](../binary-checks/poisson_checks.py) checks the finite estimates behind Appendix B. Both use only the standard library. The repository's finite job runs them through `bash checks/check.sh`.

The analytic bounds, termination and information limits are written proofs. These tests are separate from the Lean proof of the general graph equivalence.
