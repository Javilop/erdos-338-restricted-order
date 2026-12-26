# Verification guide

The formal object for part (iii) is the last theorem of [Decision.lean](Decision.lean). It uses the two order functions, not just upper bounds for them. The file [Together.lean](Together.lean) puts this statement next to the first two, whose proofs and definitions come from Rahim Iqbal. The right hand side of the final equivalence is ours. Its mathematical interest has to be judged in addition to checking that the equivalence holds. The negative answer to (iii) stated in the [README](README.md) rests on the difference hierarchy theorems listed below, with the scope given in the [rank paper](papers/rank.pdf).

## Run locally

Use a fresh checkout for each of the following two modes. The script creates an untracked `.work` directory and stops if that directory already exists. It does not erase existing work.

~~~sh
# Full proof check with the toolchain named in lean-toolchain
python3 -u verify.py

# Alternative, text checks alone in a separate clean checkout
python3 -u verify.py --sources-only
~~~

Both modes need Python 3.10+, Git and network access. The full check needs Lean 4.36.0 (including Lake and leanchecker), zstd and support for the Mathlib cache. The [Linux workflow](.github/workflows/verify.yml) also pins the Lean archive by its SHA-256 digest. The main check does not read local compiled files or trust a precompiled version of either project's proof. It uses the matching third-party Mathlib cache. All transitive imports of the audit module are included in the fresh kernel replay.

### What gets checked

1. Download Iqbal's [exact revision](https://github.com/abdulrahimiqbal/erdos338-complete/tree/07b506a8eb99095f154b56002b11b180aa406512). Compare all 16 entries in [sources.sha256](sources.sha256). These are the 11 Lean modules used here and the toolchain, Lake configuration and manifest, license and citation files. The original source files are used unchanged.
2. Independently download the pinned [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/1076d77b36b87e3b467fa87052a97951773191e9/FormalConjectures/ErdosProblems/338.lean). Check the digest, four order definitions and five statement texts modulo whitespace. The statements are the three numbered questions and the two finite-deletion variants. Compare the same equality statement directly with Four.eq_order after the single substitution of its answer reference. Check it verbatim modulo whitespace and compare the four definitions again in FCGraph.lean. Check sixteen altered texts are rejected. The catalogue supplies a placeholder for an answer. We supply the definition for equality in [Decision.lean](Decision.lean#L122-L131). No placeholder is imported.
3. Check that the proof dependency graph is connected from [Audit.lean](Audit.lean) through 130 local modules, including the audit itself, and the 11 upstream modules. The 76 directly named Mathlib imports are counted separately. The source screen rejects selected unwanted constructs. The kernel and the dependency checks are what certify the formal statements.
4. Verify the Lean revision, Mathlib and its eight pinned dependencies. Compile all 141 source modules in order with one thread. Warnings are fatal in local code. A placeholder warning is fatal throughout. The verifier checks 679 named axiom reports, in order, and rejects both a missing log and a deliberately corrupted dependency. The allowed set is `propext`, `Classical.choice`, `Quot.sound`.
5. Check the 314 altered statements first inside Lean, then independently in a generated module with the expected-failure wrappers removed. Require a type mismatch at each predicted line with no additional errors. This detects accidental statement changes. A type mismatch on an altered target does not prove that the altered proposition is mathematically false.
6. Run `leanchecker --fresh -v Audit` on the resulting environment.

The public [project manifest](project.json) lists the versions, modules, audit names and control count. [SHA256SUMS](SHA256SUMS) covers the distributed files except itself. The workflow logs the exact checked commit.

## Navigating the Lean proof

| Purpose | Starting points |
| --- | --- |
| Catalogue interface | [Decision](Decision.lean), [Together](Together.lean) |
| Petals, root test, spacing, finite cover | [Petal](Petal.lean), [RestrictedRoot](RestrictedRoot.lean), [Spaced](Spaced.lean), [Transversal](Transversal.lean), [FixedLaw](FixedLaw.lean) |
| Private symbols and independent rows | [GreedyRows](GreedyRows.lean), [ShortDisplay](ShortDisplay.lean) |
| Bad family and inverse argument | [BadFlower](BadFlower.lean), [StencilPath](StencilPath.lean), [StencilStars](StencilStars.lean), [StencilCriterion](StencilCriterion.lean) |
| Allowing omitted groups and a coloring deficit | [StencilBudget](StencilBudget.lean), [OrderCriterion](OrderCriterion.lean) |
| Powers of four, including aligned supersets | [ScaleFamilies](ScaleFamilies.lean), [DisplayExamples](DisplayExamples.lean), [ClassicalSquares](ClassicalSquares.lean) |
| Triangular example with one outside hypothesis | [TrianglePair](TrianglePair.lean), [TriangleDisplay](TriangleDisplay.lean), [TriangleOrders](TriangleOrders.lean) |
| Difference hierarchy | [Difference](Difference.lean), [FiniteRank](FiniteRank.lean), [Simulate](Simulate.lean), [Promise](Promise.lean), [Ambiguous](Ambiguous.lean) |
| Other equivalences and estimates | [LinearRule](LinearRule.lean), [Derivative](Derivative.lean), [Dyadic](Dyadic.lean), [Limits](Limits.lean) |
| Density alternative under a stated Kneser hypothesis | [Dichotomy](Dichotomy.lean) |

## Limits of the checks

- The fixed-pattern equivalence and the difference hierarchy results use no outside mathematical hypotheses beyond the assumptions displayed in the statements. The proof of the single-family theorem constructs its family. The final catalogue instance uses the version allowing the challenger to choose a family. Both variants are proved.
- The triangular application has the premise `halterKochPair`. No dependency report removes a premise. The proof for squares at budget four needs no such input. The Kneser assumption in a separate density application is explicit.
- The effectiveness separation, the triangular residue table, the analytic arguments and the sharper inverse estimates have written proofs. The finite computations exemplify or check steps of those arguments. They cannot establish an assertion for all sufficiently large integers.
- The [rank paper](papers/rank.pdf) states which additional sparsity and finite-change properties are on paper. The other manuscripts likewise give their individual scope.

## Finite checks and paper builds

~~~sh
bash checks/check.sh
bash checks/build.sh
~~~

The first command runs standard-library Python checks independently of Lean. It includes the grouped examples, the comparison of the two covers, the triangular cascade, residue tables, square rays, interval encodings, triangular markers, finite differences and the companions' own tests. The overlap and quadratic tests and the width generator live beside their corresponding sources in [papers](papers). The other tests are in [checks](checks).

The second command is optional. It typesets all manuscripts in a temporary directory with Tectonic and extracts the text with Poppler. It preserves the released files. Fonts and PDF metadata can depend on the platform. This step is separate from the proof checks.

## Graph supplement

[Four vertices](K4-NOTE.md) gives a second answer for part (iii). The graph uses the pinned definitions from Erdos338.Defs. [Review4.lean](Review4.lean) checks its full quantifiers and its sharpness. Audit.lean also checks the explicit tower for squares and the conditional certificate for triangular numbers. See [revisions.txt](revisions.txt) for the base and source pins.

## Strictness and graph checks

[The diagonal argument](SEPARATION.md) proves the separation results through ω. [ExplicitBasis.lean](ExplicitBasis.lean) gives one statement of the counterexample, including its exact orders. [FCGraph.lean](FCGraph.lean) isolates a proposed filled answer from a public fork. Its four definitions of order and its answer agree by definitional equality with the proved ones. The copied statement is proved with Four.eq_order. This extra file does not import the upstream catalogue or assume a proposed solution. The proof and the graph test are independent of all claims about descriptive complexity.
