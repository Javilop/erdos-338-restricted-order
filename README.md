# “Er Magnific” · Erdős 338 · When can repetitions be removed?

[Main paper](paper.pdf) · [Lean statement](Decision.lean#L122-L131) · [Verification guide](CHECKING.md) · [Public runs](https://github.com/Javilop/erdos-338-restricted-order/actions/workflows/verify.yml) · [Bibliography and credit](#earlier-work-and-credit)

[Pair sums beyond the location of exceptions](papers/lens.pdf) · [TeX](papers/lens.tex) · [Decision](LensDecision.lean) · [Finite test](LensSample.lean) · [Exact thresholds](LensMain.lean) · [Focused replay](check-lens.py)

**31 December 2026.** A partial binary matrix is read from two sumsets of omissions in the basis. In the order-three family of Section 2, bounded minimum rank is equivalent to equality of orders. Rank at most r on a finite section already forces a four-clique on any 2r + 5 collision labels in that section. The positive proof uses a triangular minor and complementary pair sums before any classification of failures.

Two explicit bases have exactly the same five failing collision totals. One needs seven labels, the other nine. Lean certifies both minima. There are also [order-four examples](LensWindow.lean) with arbitrarily many failures under the cutoff where seven labels suffice. The written extension in Section 8 combines the finite test and unbounded ratios of sharp sizes with the failure locations held fixed. Sections 9–12 even fix every vertex and the global pair support. See [scope and reproduction](CHECKING.md#sumset-matrix). An exact list of failures would still decide the qualitative question by its finiteness.

Javi Lopez coordinated this work. OpenAI Codex (Astra) developed the proofs, code, tests and paper. This is a family result for part (iii).

[Sparse translates and the restricted order](papers/shift.pdf) · [TeX](papers/shift.tex) · [Order criterion](ShiftDecision.lean) · [Four queries](ShiftOptimal.lean) · [No finite estimator](ShiftSeparation.lean) · [Focused replay](check-shift.py)

[Eight comparison statements](https://github.com/Javilop/erdos-338-shift/blob/dd711fc3c82de5c9d548ee1f7deecf2a974214ed/Challenge.lean) · [Proofs](https://github.com/Javilop/erdos-338-shift/blob/dd711fc3c82de5c9d548ee1f7deecf2a974214ed/Solution.lean) · [Source revision](https://github.com/Javilop/erdos-338-restricted-order/tree/166a19a1adab02eace4f1ba7e9d4a89fefbd63ba)

Javi Lopez coordinated this note dated 30 December 2026. OpenAI Codex (Astra) developed the proofs, Lean code and text. The eight statements include a covering implication for arbitrary sets.

For an order-three family, equality is equivalent to a finite lower limit of counts along translates of one column of missing elements. The [periodic case](ShiftFinite.lean) uses one finite count on the comb. Both answers occur infinitely often. Even a single count at most r forces a four-clique on any 2r + 9 labels in its prefix. This local conclusion also holds on prefixes of some order-four examples.

Given the first column and all restricted pair sums of the second, four extra membership bits suffice to return the actual four vertices. Three can fail. The same information, even with any terminating membership search, cannot bound the number or the last position of the exceptions. The paper also gives the exact threshold for each positive member. Lean covers the local and global bounds, the decision theorems, all four-query claims, unbounded ambiguity and sharpness at r = 0. General sharpness and the exact threshold formula are written proofs. This application of the general graph criterion concerns part (iii).

[When pair sums decide the restricted order](papers/pairs.pdf) · [TeX](papers/pairs.tex) · [Decision](PairRead.lean) · [Direct graph proof](PairGame.lean) · [Hidden parameter](PairHidden.lean) · [Focused replay](check-pairs.py)

For a class of order-three bases, equality holds exactly when a pattern of pair sums has bounded length. Excluding length k forces a four-clique on any 8k + 9 labels. The positive proof constructs the clique without first locating the failures. The converse is separate. Both answers occur infinitely often.

In one subfamily a membership test recovers an unknown integer a ≥ 2. Powers of two give restricted order four, and all other integers give order three with 41 labels sufficient. [An arbitrary two-color choice](PairColor.lean) preserves the dichotomy, with 57 labels sufficient on the equality side. [Independent failure patterns](PairNoBound.lean) and [identical vertices with different pattern data](PairContrast.lean) test the scope. See the [verification notes](CHECKING.md#pair-sum-decision) and [finite checks](checks/pairs-check.py).

[Uniform clique bounds without a uniform bound on exceptions](papers/shells.pdf) · [TeX](papers/shells.tex) · [Graph proof](ShellGraph.lean) · [Application](ShellSeeds.lean) · [Order-three examples](ShellExamples.lean) · [Focused replay](check-shell.py)

A fixed prefix and a count of paired omissions per shell suffice for a graph bound independent of the scale. In the formalized order-three family, 60 inputs suffice even though arbitrarily many collision labels can lack distinct representations. Every pattern on the designated labels can occur with the very same marked set. The written paper extends the examples to all orders at least three, and gives a sharp threshold of nine for a second order-three family. The hypotheses already imply eventual coverage. The new conclusion is a uniform numerical bound via complementary pairs, independent of the number and location of failures. See [the scope of the Lean proof](CHECKING.md#quantitative-pair-sum-bound) and the [finite tests](checks/shell-check.py).

[Same counts, different clique thresholds](papers/comparison.pdf) · [TeX](papers/comparison.tex) · [Independent obstruction checks](checks/comparison-check.py)

For each integer t ≥ 4, two bases of order three agree outside the same band and have 2t + 1 exceptions each. The exact graph thresholds are 8 and t + 5. The comparison also shows that the worst-case shell bound must grow at least linearly with the shell count. With all high failures of the spaced family as inputs, every possible clique uses six complementary pairs. The exact thresholds and the variant with identical marked positions are written arguments. The Lean proof of the bound of eight and the obstruction at t is a separate development. The original shell theorem and the source files in the earlier review are unchanged.

[Binary quadratic forms](papers/binary.pdf) · [TeX](papers/binary.tex) · [Reproduce the finite checks](papers/binary-checks/README.md) — For primitive positive definite integral binary value sets, membership through 11 decides equality, with sharp endpoint. The paper also computes both orders and a sufficient four-vertex bound on equality. This classification is specific to the stated family.

[Complete Lean proof of the binary table](BinaryComplete.lean) · [Proof guide and six lists](CLASSIFICATION.md) · [Focused replay](check-binary.py) — The four rows are now proved in Lean. On the promise that the input is a primitive positive definite binary value set, membership through 11 decides equality unconditionally. The endpoint is sharp. Among queries in that interval the exact costs are eight fixed or five adaptive questions. A longer finite observation can recover both orders. The proof uses [Iqbal's definitions and Traverso Gianini's three-square theorem](CLASSIFICATION.md#reproduction-and-credit).

[Quadratic forms of every rank](papers/all-ranks.pdf) · [TeX](papers/all-ranks.tex) · [Finite checks](papers/all-ranks-checks/README.md) — In rank at least three, positive definite integral quadratic value sets of content one have equal orders. Together with the binary paper and the classical case of squares, this gives exactly seven exceptional sets across all ranks on the full integer lattice.

[Computing the exact graph threshold](papers/oracle.pdf) · [TeX](papers/oracle.tex) · [Prefix algorithm and checks](papers/oracle-checks/README.md) — When the ordinary order is supplied, a membership test halts precisely in the equality cases, even with both the form and its rank hidden. A successful prefix gives a polynomial bound. The paper gives a finite procedure for the exact minimum and proves why the extra information about the order matters. Appendix B of the [revised binary paper](papers/binary.pdf) supplies the uniform binary cutoff.

## Four-vertex criterion (26 Dec 2026)

[Four vertices detect equality](K4-NOTE.md) · [Proof and examples](FOUR.md) · [Lean criterion](Four.lean) · [Why three fail](Three.lean) · [Squares and triangular numbers](FourExamples.lean) · [Pins](revisions.txt)

A second answer to part (iii), as a graph on pair sums. `Erdos338.Four.eq_order` ([Four.lean](Four.lean#L126-L136)) proves the Formal Conjectures statement [`erdos_338.variants.eq_order`](https://github.com/google-deepmind/formal-conjectures/blob/1076d77b36b87e3b467fa87052a97951773191e9/FormalConjectures/ErdosProblems/338.lean#L105-L118) with only the answer slot filled, by `Four.answer`. [Review4.lean](Review4.lean) restates its full quantifiers. `Erdos338.Four.Sharp.sharp` ([Three.lean](Three.lean#L219-L222)) shows that triangles do not suffice: removing $(s,2s]$ for $s=8,64,512,\ldots$ from the positive integers gives a basis of order two whose orders differ, although any six inputs give a triangle. The [existing answer](Decision.lean#L122-L131) is unchanged.

Public verification: commit [`0c3e6e9`](https://github.com/Javilop/erdos-338-restricted-order/commit/0c3e6e9a635d9f6437283308ef049705f4496586), [run 51938989022](https://github.com/Javilop/erdos-338-restricted-order/actions/runs/51938989022), all jobs green. It compiles 133 modules, checks 627 axiom reports against `propext`, `Classical.choice` and `Quot.sound`, checks 307 altered statements, and replays Audit with all imports using `leanchecker --fresh`. The [replay log](https://github.com/Javilop/erdos-338-restricted-order/actions/runs/51938989022/job/160584974916#step:4:490) prints the reports for `Four.eq_order`, `Four.Sharp.sharp`, `Four.squares_fail` and `Four.triangles_84`.

Limits:

- [`halterKochPair`](TrianglePair.lean#L20-L25) is a hypothesis, not a proved lemma. `Four.triangles_84` and `Four.triangles_verdict` take it as an argument. It is an external consequence of Halter-Koch's three-square theorem.
- The graph certificates do not replace the arithmetic of the examples. `Four.squares_fail` exhibits a list with no four-clique at order four for the positive squares. It relies on a 2-adic lemma at the totals $2\cdot 4^{2i}$.
- No decision procedure for arbitrary infinite bases is asserted.

The four-vertex criterion, its proofs and its Lean files were developed by Astra (OpenAI Codex).

## A diagonal obstruction and an explicit graph example

[Proof and scope](SEPARATION.md) · [No finite Boolean rule for Fσ tests](NoBoolean.lean) · [Finite levels](FiniteStrict.lean) · [The limit level](LimitStrict.lean) · [Bounded orders](BudgetStrict.lean) · [Explicit counterexample](ExplicitBasis.lean) · [Graph statement bridge](FCGraph.lean)

Note: [Four vertices detect equality of additive orders](papers/four-vertices.pdf) · [AIRR assessment of the four-vertex paper](https://airr.science/papers/ARR-2026-37DBQPJ8V386V8YE/) ([TeX](papers/four-vertices.tex), 7 pages) · Lean supplement: commit [`681ed60`](https://github.com/Javilop/erdos-338-restricted-order/commit/681ed602dd3016a4548f9e700a32c9a2b469e683), [`Erdos338.Rank.Diagonal.no_boolean`](https://github.com/Javilop/erdos-338-restricted-order/blob/681ed602dd3016a4548f9e700a32c9a2b469e683/NoBoolean.lean#L109), [Universal.lean](https://github.com/Javilop/erdos-338-restricted-order/blob/681ed602dd3016a4548f9e700a32c9a2b469e683/Universal.lean). Developed by Astra (OpenAI Codex).

**Javi Lopez · 25 December 2026 · Research manuscripts for review**

**Nickname: “Er Magnific”.** The name honours [Magnific](https://magnific.ai), which provided part of the extensive Claude and ChatGPT tokens used to develop this work.

Let $h$ be the least number of terms needed to express every sufficiently large integer using a set $A$ of nonnegative integers. Repeated terms and shorter sums are allowed. Can we impose distinctness without increasing $h$? This is [Erdős and Graham, Remark 3(iii), p. 206](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6).

We answer (iii) negatively in the following precise sense. Equality of the two orders admits no characterization of strictly lower descriptive class than its definition. On Cantor space the family of sets $A$ with equal finite orders is complete for the $\omega$-th difference class over $F_\sigma$, the class of the definition itself. In particular no fixed finite Boolean combination of $F_\sigma$ conditions characterizes equality for all bases, even for thin bases stable under finite changes ([difference hierarchy](papers/rank.pdf), Theorem 1 and the scope paragraph after it). Inside the triangular numbers, equality is $F_\sigma$-complete on a compact family of subsets of relative density one ([triangular numbers](papers/triangular.pdf)). This is a statement about definability classes. It does not exclude a criterion of the same class, and the general result below is one: an exact condition on the additive relations of $A$. It is infinitary. On several concrete families, including both examples in the question, we also obtain explicit structural classifications ([quadratic sequences](papers/quadratics.pdf), Theorem 1). No independent acceptance is claimed here.

## A criterion on groups of rows

For given $h$ choose any $k>h$. Build a hypergraph on the positive members of $A$.

1. Choose $q=(2h+1)(2k+1)+1$ rows. Each row is a multiset of at most $h$ entries of $A$. It consists of a common root and a nonempty private part, or petal. The petal supports are disjoint from one another and the root. Require the activity and spacing conditions in §§2–3 of the [paper](paper.pdf#page=2). Activity rules out a repair of the root alone, using comparisons of order at most $h-1$.
2. On $2k+1$ new positions try to match the totals for a fixed family of at most $5k$ groups of $k$ positions to those for different $k$-sets of input rows. One marked output row must have distinct entries. For each match, at least $k$ different input symbols must remain in excess after cancellation. None of the group comparisons is a one-row equality. The output entries are bounded for a given input.
3. When this fails, make the union of the petal supports an edge. A vertex of the common root does not block the edge.

**Theorem 4.** The two orders agree exactly when some finite set of vertices meets all edges. One can drop the spacing condition. The criterion also works with the same cover for every choice of at most $5k$ groups. See [the single-family theorem](Transversal.lean) and [the uniform version](FixedLaw.lean).

The key step is a finite inverse theorem. For sufficiently separated input weights an unlabelled match forces the marked position to have the weight of an input row. An infinite family of failures yields a separated subfamily. In the converse direction a greedy selection gives private symbols across the matched groups.

### What changes in a finite instance?

- All input rows can individually fail while every group comparison passes. In [Example 9](paper.pdf#page=6) all individual weights are six modulo eight in the smallest case. Four output weights $808,824,840,856$ match a group of inputs with total $3328$.
- With no spacing, cover size bounds the number of failed words by a primitive recursive function. With spacing, even an empty cover is compatible with arbitrarily many exceptions. [Section 5](paper.pdf#page=9) gives uniformly computable ultimately periodic examples for which no algorithm bounds that number from a membership program. A period start is not part of the input.

### The two examples in the question

| Basis | Orders | Witness |
| --- | --- | --- |
| Positive squares | 4 and 5 | A tower of powers of four violates the group criterion at budget four. The [formal obstruction](DisplayExamples.lean) also applies to a class of shifted alphabets. |
| Positive triangular numbers | 3 and 3 | Take $h=3$, $k=4$, $q=64$. The values below 79 meet all spaced edges. [The proof](TriangleDisplay.lean) tolerates one exceptional row without locating it. It has the explicit [Halter-Koch input](TrianglePair.lean). |

These classical order values are prior results. Section 7 also gives a finite residue and population table for unions of translated triangular sequences, allowing power-saving deletions of indices and suitably sparse extra terms. A simple example starts from five times the triangular numbers and adds $1,2,6,11,16$. The orders are then 5 and 6. Adding 7 makes them 5 and 5.

## Reading paths

| Question | Results and sources |
| --- | --- |
| What does the characterization test? | [Fixed pattern of sums](paper.pdf) · [TeX](paper.tex) · [Finite checks](checks/finite-check.py) |
| How many groups are needed to recover an individual weight? | [Sparse tests at minimum width](papers/width.pdf) · [TeX](papers/width.tex) · [Guide](papers/WIDTH.md). The width $2k+1$ is minimal. With stronger separation the group count at this width is $k+(2+o(1))\log k/\log\log k$, sharp through the second term for families containing a full star. |
| What if only some of the groups match? | [Overlap of unlabelled sums](papers/overlap.pdf) · [TeX](papers/overlap.tex) · [Guide](papers/OVERLAP.md). Sharp overlap, stability, column costs, and an extension criterion from a thin set of squares. |
| Can the answer be read off the coefficients of a quadratic? | [Ordinary and restricted orders of quadratic sequences](papers/quadratics.pdf) · [TeX](papers/quadratics.tex) · [Guide](papers/QUADRATICS.md). Finite deletions, a criterion for four terms, and quantitative estimates with sparse losses. Some analytic thresholds are ineffective. |
| How complicated can the set of positive answers be? | [The difference hierarchy](papers/rank.pdf) · [TeX](papers/rank.tex) · [Finite checks](checks/difference-check.py). Exact ranks on several domains. The [global theorem](Difference.lean) and the [promise theorem](Ambiguous.lean) are formalized. |
| Can a single deleted element encode a prescribed exception? | [Triangular numbers](papers/triangular.pdf) · [TeX](papers/triangular.tex) · [Finite checks](checks/triangular-check.py). A family inside the triangular numbers with relative density one and independently removable markers. |

The papers treat the same underlying problem from different directions. The elementary proof of the main equivalence is self-contained. It uses none of the analytic results in the applications.

## Reproduction

A clean checkout with Lean 4.36.0, Git, Python 3.10+ and network access is sufficient for the two verification commands. The Lean job downloads pinned sources, the Mathlib revision and matching cache files. Allow space for a Mathlib build.

~~~sh
python3 -u verify.py
bash checks/check.sh
~~~

[CHECKING.md](CHECKING.md) explains the independent stages, their limits, how to run just the text comparisons, and how to rebuild the papers. Only the Lean statements carry formal proofs. The papers also contain arguments outside that scope.

## Earlier work and credit

- [Erdős and Graham](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6) asked the question. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/1076d77b36b87e3b467fa87052a97951773191e9/FormalConjectures/ErdosProblems/338.lean) supplies the comparison statements.
- [Shi-Qiang Chen, Quan-Hui Yang and Lilu Zhao](https://arxiv.org/abs/2611.33191v2) give the existence criterion. [Rahim Iqbal](https://github.com/abdulrahimiqbal/erdos338-complete/tree/07b506a8eb99095f154b56002b11b180aa406512) gives formal proofs for the first two questions and finite-deletion variants, an order-two criterion and a topological obstruction. The verification script fetches his original files unchanged, including the four order definitions. His proof for the uniform bound is [registered at Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000018&version=1).
- [Leo Gao and collaborators](https://github.com/Leo66Gao/solved-conjectures/tree/97eb6c82709c928553559851cf8a5d99a5afb332/erdos-338) gave an earlier Lean proof of the uniform bound in the second question and studied the order-two case, completions at one weight, and constructions with prescribed failures. See the [earlier submissions](https://erdosproblemaday.com/submission/npeqxy) and [completion-core review](https://erdosproblemaday.com/submission/u3e8a2). The manuscripts cite more specific contributions where used.
- [Halter-Koch, Corollary 1(c) and footnote 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa42/aa4212.pdf#page=2) supply the outside three-square result. The application allows one further unlocated exception. The original paper is authoritative for the hypotheses.
- Javi Lopez coordinated this project. OpenAI Codex (GPT-6) developed proofs, drafted the manuscripts and wrote the Lean and computational checks. Claude contributed ideas, adversarial readings and independent tests. Astra (OpenAI Codex) developed the four-vertex criterion of 26 December, its sharpness example and the corresponding Lean files. Further acknowledgment appears in the individual papers.

Original code is distributed under [Apache-2.0](LICENSE). Original papers, explanatory text and data are covered by [CC BY 4.0](LICENSE-DATA). Upstream sources retain their authorship and licenses. Please cite the version used and the applicable upstream results.
