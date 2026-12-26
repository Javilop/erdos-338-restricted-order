# Checks for Distinct sums of quadratic values in every rank

[Paper](../all-ranks.pdf) · [TeX source](../all-ranks.tex) · [Local checks](rank_checks.py) · [Binary classification](../binary.pdf)

Run `python3 -IB papers/all-ranks-checks/rank_checks.py` from the repository root with Python 3.10 or later. It uses only the standard library and runs as part of `bash checks/check.sh` in the finite job.

## What the script checks

- Section 6, page 8. Exhaust the 16 dyadic rows for the four square residues modulo 16. In particular 12 is absent from the double sumset for coefficient 0 and present for coefficient 8.
- Section 6, pages 7–8. For the primes 2, 3 and 7, enumerate residues of selected ternary coefficient tuples directly, compare the resulting sumsets with the square tests and, at the odd primes, compute the gcd of all two-row, two-column Hessian minors. Cases include embedded binary forms, pseudorandom tuples with seed 33826, and tuples that reduce to a unit times the square of a linear form. The checks are local and include degenerate reductions.
- Section 4, page 4. Check the partition of the auxiliary cyclic group for 2 through 7 parts and moduli M from 1 through 20.

A reference run on the review machine printed the following counts. Each count refers to a local test case, so repeated coefficient tuples can occur.

```text
PASS p 2 cover by two 7227 fail by two 2410
PASS p 3 cover by two 4713 fail by two 2771
PASS p 7 cover by two 835 fail by two 165
PASS all 16 dyadic rows and 120 partition parameters
```

The script does not check primes at least 11, forms of rank at least four, the compactness argument, the analytic estimates, the global orders, or the number of exceptions. The paper proves the higher-rank assertions and uses Theorems 1 and 2 of the binary paper for the count. The new paper has no Lean formalization.

## Building the paper

The TeX file is self-contained. With a cached Tectonic bundle run the following command from the repository root.

```sh
SOURCE_DATE_EPOCH=1798315200 tectonic --untrusted -C --outdir papers papers/all-ranks.tex
```

The existing PDF job builds the main paper and the four-vertex note. The companion PDF here is distributed with its source and was built separately.
