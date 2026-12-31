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
3. Check that the proof dependency graph is connected from [Audit.lean](Audit.lean) through 275 local modules, including the audit itself, and the 11 upstream modules. The 97 directly named Mathlib imports are counted separately. The source screen rejects selected unwanted constructs. The kernel and the dependency checks are what certify the formal statements.
4. Verify the Lean revision, Mathlib and its eight pinned dependencies. Compile all 286 source modules in order with one thread. Warnings are fatal in local code. A placeholder warning is fatal throughout. The verifier checks 1074 named axiom reports, in order, and rejects both a missing log and a deliberately corrupted dependency. The allowed set is `propext`, `Classical.choice`, `Quot.sound`.
5. Check the 381 altered statements first inside Lean, then independently in a generated module with the expected-failure wrappers removed. Require a type mismatch at each predicted line with no additional errors. This detects accidental statement changes. A type mismatch on an altered target does not prove that the altered proposition is mathematically false.
6. Run `leanchecker --fresh -v Audit` on the resulting environment.

The public [project manifest](project.json) lists the versions, modules, audit names and control count. [SHA256SUMS](SHA256SUMS) covers the distributed files except itself. The workflow logs the exact checked commit.

## Sumset matrix

[Paper](papers/lens.pdf) · [Source](papers/lens.tex) · [Focused verifier](check-lens.py) · [Finite checks](checks/lens-twins.py) · [Support checks](checks/lens-star.py)

From the pinned Mathlib environment with a complete cache, run the focused replay with the unmodified upstream file from [sources.sha256](sources.sha256).

~~~sh
lake env python3 /path/to/check-lens.py /path/to/Erdos338/Defs.lean
~~~

The offline replay checks the upstream digest, Lean version and Mathlib revision. It uses one thread, rebuilds 34 sources including the definitions in a temporary directory, and compiles an inspection file. This file spells out the basis, matrix from raw membership, and winning predicate, checks the bridges and rejects five changed targets. It checks all 76 axiom reports and runs a fresh kernel replay. The full audit includes the 21 new modules.

1. For the decision, start at [LensDecision](LensDecision.lean). The positive branch uses [the rank bound](LensRank.lean), [one move](LensMove.lean) and [the iteration](LensForce.lean). It needs neither a description of the failed rows nor the long-sum separation used in [the converse](LensNegative.lean).
2. [LensWindow](LensWindow.lean) proves the rank-one bound, hidden assignments and an order-four prefix with arbitrarily many failed labels. [LensSample](LensSample.lean) gives a finite test on the promise of Section 5.
3. [LensMain](LensMain.lean) proves two exact thresholds and rules out any rule returning the least size from the failure set alone. See [winning sizes](LensTwinTop.lean) and [losing inputs](LensTwinLow.lean).
4. The general constructions of Sections 6–12 are written, including the combined periodic family of Section 8. The finite scripts use only Python's standard library. They check selected instances, including every head and period pattern through b = 3, individual marker changes, and cliques requiring more than four input labels. These tests are separate from the proofs.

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

## Binary prefix theorem

[BinaryComplete.lean](BinaryComplete.lean) now proves the four-row classification in [Theorem 2 of the binary paper](papers/binary.pdf#page=2). The statement [Classification](BinaryPrefix.lean#L19-L28) assigns both orders to **reduced** primitive triples by a coefficient table. It makes no reference to a prefix or a query. [The proof guide](CLASSIFICATION.md) gives the arithmetic argument and a focused replay from Iqbal's definitions alone. The following modules explain the logical separation of arithmetic from recognition.

1. [BinaryForm](BinaryForm.lean) uses integer coefficients and vectors. The output is a set of positive natural numbers. [BinaryReduction](BinaryReduction.lean) minimizes the positive leading coefficient among representatives of the same value set and centers the middle coefficient. The reduction needs no arithmetic classification.
2. [BinaryBox](BinaryBox.lean) proves that the box used by [BinaryFinite](BinaryFinite.lean) sees every positive value through 11. [BinaryRecognize](BinaryRecognize.lean) reduces a match with one of the six rows to a leading coefficient at most two and a last coefficient at most ten. The kernel checks the resulting finite comparison. The unconditional theorem `recognize` identifies precisely the seven reduced triples.
3. [BinaryPrefix](BinaryPrefix.lean) proves `prefix_iff`, `exceptional_orders`, `witness_orders` and `no_shorter` using `Classification` as an explicit premise. The witnesses agree through ten. No predicate on that shorter prefix classifies every input in the family.
4. [BinaryQueries](BinaryQueries.lean) supplies the eight fixed questions and the depth-five decision tree. [BinaryQueriesCount](BinaryQueriesCount.lean) proves that the 148 distinct prefixes enumerated are exactly those of reduced primitive forms, with six exceptional rows. The kernel also checks lower bounds for [fixed queries](BinaryProbes.lean) and [adaptive queries](BinaryDepth.lean). These bounds refer only to positions through 11. Applying the proved table to the former conditional results gives `sharp_fixed`, `sharp_adaptive` and `smaller_unconditional` in [BinaryComplete](BinaryComplete.lean).

The earlier checks still test the signatures of the intermediate implications. These implications have explicit premises by design. The full audit now also checks the **conclusion without the table premise**. It checks all four rows independently against altered target types and tests changes to primitivity, the family promise, the endpoint, the comparator and the number of questions. The general four-vertex theorem and the proposed answer to the catalogue statement are unchanged.

## The unconditional (4,4) branch

[BinaryFour](BinaryFour.lean) proves `orders_four` for **every** primitive positive definite integral binary form with 32 dividing the discriminant magnitude. Neither reduction nor the statement `Classification` is a hypothesis of this theorem. The theorem `exact_four` gives exactly four distinct positive values for every sufficiently large integer. The theorem `classification_four` uses reduced forms to match the corresponding line of the table literally. The other rows are proved in the [complete classification](CLASSIFICATION.md).

The proof of the upper bound uses a different way of separating the values from the counting argument of the paper. It has no divisor bound and makes no assertion about the number of disjoint representations.

1. [BinaryChart](BinaryChart.lean) makes an integral change of variables to write the form as \(F(u,v)=Au^2+2tuv+Cv^2\), with \(A\) positive, odd and coprime to \(t\). Write \(d=AC-t^2>0\). Multiplication by \(A\) gives \(AF=(Au+tv)^2+dv^2\). Here \(8\mid d\), so at most three summands miss a residue modulo eight. This supplies the lower bound.
2. [BinarySphere](BinarySphere.lean) lifts the unit sphere modulo each odd positive integer \(m\) to a **common** integral radius \(S\equiv1\pmod m\). Choose a signed second axis locally so that its sums with the first axis and the target vector each have invertible squared length. One idempotent power in the finite ring chooses all local signs at once. Reflect twice, clearing both denominators. A product over the finite set of residues makes the radius independent of the target.
3. [BinarySeparate](BinarySeparate.lean) starts at modulus \(A\). For a diagonal test it requires \(Y_i\ne0\). For a pair of different positions it requires \(X_i^2+dY_i^2\ne X_j^2+dY_j^2\). At current modulus \(m\), the fresh modulus \(2dm+1\) is coprime to it. Either the ith or the jth unit vector passes the pair test, since the two candidate differences differ by \(2d\). The chosen axis combines with the previous vector by the Chinese remainder theorem. The moduli, hence the radius, are fixed **before** choosing \(X\).
4. [BinaryFour](BinaryFour.lean) takes four squares of total \(An-dS^2\) by Lagrange. Modulo \(A\), their vector \(X\) divided by \(t\) has squared length one. Lift this residue with the separation constraints to an integral \(Y\) of squared length \(S^2\). Now \((X_i-tY_i)/A\) is integral. The resulting four values of \(F\) are positive, distinct and sum to \(n\).

The checks in [Audit](Audit.lean) include the positive signatures. Alterations to this branch weaken divisibility to 16, remove primitivity or change a claimed order or a cardinality. A second group checks that a single branch in isolation retains its narrower type even after the whole table is proved.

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

## Quantitative pair-sum bound

[ShellGraph.lean](ShellGraph.lean) constructs the six complementary edges.
[ShellSeeds.lean](ShellSeeds.lean) uses two probes of the input set per index.
[ShellTags.lean](ShellTags.lean) and [ShellExamples.lean](ShellExamples.lean)
prove the order-three examples with arbitrary failure patterns.
For a focused replay with the pinned Mathlib built, use
`lake env python3 /path/to/check-shell.py /path/to/Erdos338/Defs.lean`.
The script compiles 17 source files, including Four, in a new directory,
checks two statements and nine axiom reports, and runs leanchecker with
`--fresh`. It needs no other proof file from the upstream repository.

## Pair-sum decision

[Paper](papers/pairs.pdf) · [Source](papers/pairs.tex) · [Finite checks](checks/pairs-check.py)

For the focused check use the same pinned environment as the shell check above.
Run `lake env python3 /path/to/check-pairs.py /path/to/Erdos338/Defs.lean`.
The script rebuilds 33 sources including the pinned definitions, checks the
statements in an extra module, checks 27 axiom reports and runs
`leanchecker --fresh` there. The complete job also checks agreement with
the order definitions and answer slot in Formal Conjectures.

In namespace `Erdos338.Four.Pair` the proof splits as follows.

1. [PairData](PairData.lean), [PairBasis](PairBasis.lean) and
   [PairPositive](PairPositive.lean) define the run, the basis and the shadow.
   [PairRead](PairRead.lean) recovers the input from the basis and proves
   `exactOrders`. The unbounded quantifiers of the general test are explicit.
2. **Positive proof.** [PairRows](PairRows.lean) supplies constructions
   on residues, leaving an entire progression. [PairPositive](PairPositive.lean)
   proves the one-way pair certificate, uses [Game.clique](PairGame.lean)
   for arbitrary labels, then invokes [Four.backward](Four.lean). Neither
   the obstruction nor the inverse classification is in this import closure.
3. **Converse.** [PairAlign](PairAlign.lean) identifies the two anchors
   from the four-sum hypothesis. [PairDecision](PairDecision.lean) uses
   [PairOrders](PairOrders.lean) to obtain an arbitrarily high missing
   total from long runs. Only this direction needs four-sum uniqueness in Q.
4. **Examples.** [PairFamily](PairFamily.lean) proves `both` using
   [PairExamples](PairExamples.lean) and [PairPowers](PairPowers.lean).
   The separate arithmetic subfamily has [explicit orders](PairParam.lean).
   [PairRecover](PairRecover.lean) and [PairProbe](PairProbe.lean)
   justify [the membership scan](PairHidden.lean) for an unknown parameter.
   [PairColor](PairColor.lean) treats every coloring in the second subfamily.
5. **Controls.** [PairNoBound](PairNoBound.lean) realizes arbitrary high
   finite failure patterns at fixed primary sets and excluded length four.
   [PairNoise](PairNoise.lean) and [PairContrast](PairContrast.lean) show
   that the shadow can vary at fixed vertex set, and that losing all the
   links can change the answer. These controls are separate from step 2.

For the integer family, [the Python check](checks/pairs-check.py)
includes an executable scan. Its promise concerns the input family.
It need not terminate on an arbitrary basis.

## Sparse translates and the four-query game

[Paper](papers/shift.pdf) · [Source](papers/shift.tex) · [Finite checks](checks/shift-check.py)

For an offline check in the same pinned Lake environment as above, run
`lake env python3 /path/to/check-shift.py /path/to/Erdos338/Defs.lean`.
Use the imported definitions from Iqbal's revision pinned in
[sources.sha256](sources.sha256). The script checks the file hash,
Lean release and Mathlib revision. It uses a temporary directory, one
Lean thread and only the built libraries of the pinned dependencies.
It rebuilds 50 sources including the definitions. An additional module
expands the scalar test in terms of membership in A and checks the
decision, the local bound, the tree and altered conclusions. It checks
112 axiom reports and runs a fresh kernel replay.

1. [Two columns](ShiftData.lean), [intervals](ShiftModel.lean) and [the family](ShiftWidth.lean) define the input. [The scalar count](ShiftMeter.lean) uses just the first slot of each earlier cell and the restricted pair support of the second column.
2. [The three comparisons](ShiftTransfer.lean) use [the exact pair rule](ShiftHub.lean) at a single later translate. [One move](ShiftPlay.lean) either reflects four labels in the smaller basis with the optional column removed, or produces two candidates and one bit to choose between them. [Four moves](ShiftForce.lean) suffice.
3. [The local game](ShiftDecision.lean) works under one observed count, even in [order-four examples](ShiftLocal.lean). Arbitrarily late counts of bounded size give the global implication via Four.eq_order. The negative argument uses individual obstructions. [The finite version](ShiftFinite.lean) obtains both outcomes for the comb with known period.
4. [Arbitrary masks](ShiftAmbiguity.lean), [a quantifier separation](ShiftStrategy.lean) and [no finite estimator](ShiftSeparation.lean) concern the same data. The [necessary cover](ShiftBands.lean) is a consequence of any winning size.
5. [Upper tree](ShiftTree.lean), [lower bound for transcripts](ShiftFourBits.lean), [optimality](ShiftOptimal.lean). The four extra queries count membership bits of the basis after the first column and all pair data are supplied. They do not measure the cost of obtaining those data.
6. [Eight labels](ShiftEight.lean) and [the matching example](ShiftSharp.lean) prove sharpness at zero. The general threshold formula in Sections 7 and 8 is written. The finite Python checks exercise levels zero through six, the periodic criterion and changes to individual rows.

These files belong to the same full audit. No separate registration or change of status is implied.
