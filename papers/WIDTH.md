# Sparse tests for matching sums at minimum width

Javi Lopez, 25 December 2026. Appendix to *Recognizing equality of additive orders from a fixed pattern of sums*.

[Read the paper](width.pdf) or [inspect the source](width.tex). The mathematical arguments in the paper establish the general bounds. The two Python files provide finite checks. The Lean proof of the companion paper's $5k$ test concerns a different construction.

## Reproduce the checks

Use Python 3.10 or later, with assertions enabled. Both scripts use only the standard library. Run these commands in this directory.

```sh
python3 -B check_width.py
python3 -B width.py 18 sharp
python3 -B width.py 64 pairs --stride 3
```

The second and third commands print 70 and 318 groups, respectively. Each line contains a sorted list of $k$ distinct positions in $0,\ldots,2k$. For the four standard methods the marked $k$-set is $\{0,\ldots,k+1\}\setminus\{4b,4b+1\}$ with $b=\lfloor(k+2)/5\rfloor$. It contains zero. Every method requires $k\ge18$.

| Method | Label assumption | Sections |
| --- | --- | --- |
| `prefix` | $B_{k^2}$ | 2 and 3.1 |
| `circuit` | $B_{k^2}$ | 2 and 3.2–3.3 |
| `sharp` | $B_{k^2}$ | 2 and 3.2–3.4 |
| `pairs` | Pair condition | 2 and 6.1–6.3 |
| `pairs --stride p` | Incidence independence for $p+1$ groups per side | 6.4 |

`sharp` attains the optimal second term among full-star extensions. At the sampled sizes `prefix` or `circuit` is smaller. The exact minimum over arbitrary patterns remains open.

The checker reads the generated group sets and verifies the incidence identities. It recomputes the exchange closure from the sets without using the paths. It checks the comparison degrees and residue certificates against the actual sets, using rational inversion independently of the generator's elimination modulo four. Section 9 gives the sample sizes, exhaustive ranges, counterexample checks and eight deliberate mutations. The four counts printed for each exhaustive lower-bound check are the numbers settled by unused positions, separating coordinates, a proper constant column sum and full row rank, in that order.

## Build the paper

```sh
tectonic -X compile width.tex
```

The checked build used Tectonic 0.17.0. All material needed to typeset the paper is in `width.tex`, apart from standard LaTeX packages. The bibliography and priority discussion are in the paper.

Javi Lopez directed the work and used OpenAI Codex (GPT-6) for the arguments, writing and checks.
