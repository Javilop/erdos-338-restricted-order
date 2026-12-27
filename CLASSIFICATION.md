# The complete binary classification in Lean

[Statement and corollaries](BinaryComplete.lean) · [Proof of the finite test](BinaryPrefix.lean) · [Paper](papers/binary.pdf) · [Full verification](CHECKING.md)

For a primitive positive definite integral binary form $F(x,y)=ax^2+bxy+cy^2$, let $V$ be the set of its **positive values on the full integer lattice**. The ordinary order permits repetition. The restricted order requires distinct values. Both ask for representations of every sufficiently large integer using *at most* the stated number of terms. The coordinates used to obtain a value need not be unique.

The new theorem `Erdos338.Binary.classification : Classification` proves the arithmetic premise of `prefix_iff`. Its statement quantifies over all reduced primitive triples. It takes no order theorem as input. For an arbitrary set in the stated family, `equality_unconditional` reads

```lean
theorem equality_unconditional {V : Set ℕ} (f : Family V) :
    basisOrder V = restrictedOrder V ↔ initial V 11 ∉ rows
```

Here `initial V 11` lists the elements of $V$ through 11 in increasing order. The test only needs those elements. The promise `Family V` matters. The result gives no decision rule of bounded length for arbitrary additive bases.

## How to apply the theorem

The orders differ precisely on the following six lists. Two of the seven exceptional reduced forms give the same list.

```text
1 3 4 7 9
1 3 4 5 9 11
1 4 5 6 9
1 4 9 10 11
2 3 7 8 10
2 5 7 8
```

The pair is then $(2,3)$. For example, $x^2+10y^2$ gives the fourth list. The form $x^2+xy+10y^2$ agrees through 10 and omits 11. Its orders are $(3,3)$. This proves that the endpoint cannot be reduced. Within that interval, eight fixed membership questions suffice, at $1,2,3,5,6,7,10,11$. An [adaptive tree](BinaryQueries.lean) needs only five. [Fixed](BinaryProbes.lean) and [adaptive](BinaryDepth.lean) lower bounds show optimality within the interval.

To recover **both** orders, [orders_from_set](BinaryComplete.lean) first applies the six-list test. If it fails, membership of both 1 and 2 gives $(2,2)$. Otherwise, take the least value $m$ and the least value $r$ outside the numbers $mx^2$. Both exist. Check whether every value through $3r$ lies in the residue classes $0,4,u$ modulo eight for a single odd $u$. This gives $(4,4)$ on success and $(3,3)$ on failure. [BinaryTestFour](BinaryTestFour.lean) proves that this finite observation detects the discriminant condition. Only the equality test has the fixed endpoint 11.

## The arithmetic table

Write $[a,b,c]$ for $F$ and $D=4ac-b^2$. [Reduction](BinaryReduction.lean) preserves the value set and primitivity and gives $0\leq b\leq a\leq c$, $a>0$. Read the rows in order.

| Reduced primitive triple | Ordinary | Restricted |
| --- | ---: | ---: |
| $[1,1,1], [1,0,3], [1,1,3], [1,0,5], [1,0,10], [2,2,3], [2,0,5]$ | 2 | 3 |
| $[1,0,1], [1,1,2], [1,0,2]$ | 2 | 2 |
| $32\mid D$ | 4 | 4 |
| All remaining triples | 3 | 3 |

The formal argument gives elementary alternatives to several analytic steps of the paper. It does not formalize the paper's quantitative representation estimates. No external enumeration or modular-form identity enters the proof of the table.

### Why there are only ten candidates for ordinary order two

[BinaryNecessary](BinaryNecessary.lean) first pads shorter sums with zero **as an auxiliary form value**. Positive values alone belong to $V$. When an odd prime congruent to three modulo four divides $D$, [descent at that prime](BinaryOdd.lean) converts eventual representation by two copies of $F$ into representation of small targets. In the remaining case $b$ must be even. [Descent at two](BinaryEven.lean) supplies the alternative constraints. [BinaryEnum](BinaryEnum.lean) bounds the coefficients and checks the resulting finite possibilities in the kernel. This gives `ten_candidates` and `lower_three`.

For the seven exceptions [BinaryFails](BinaryFails.lean) constructs unbounded towers of the form $m(p^2)^k$. Every representation of a member by two blocks is diagonal. This also excludes a single positive summand, which would give unequal blocks after padding. The restricted order is at least three. In the three equal cases [BinaryDouble](BinaryDouble.lean) instead repairs a repeated term by closure under doubling. For $[1,1,2]$ the crucial universality proof is [a least-multiplier descent](BinarySeven.lean) with a second rounding attempt after doubling.

### Why two blocks suffice in the exceptional cases

- [BinaryEleven](BinaryEleven.lean) handles $[1,1,1]$ and $[1,1,3]$ using the [norm product](BinaryEisen.lean), descent on a multiplier and [kernel-checked rounding](BinaryGrid.lean). A conversion gives $[1,0,3]$.
- [BinaryExit](BinaryExit.lean) gives representations for $[1,0,5]$ away from 3 and for $[2,2,3]$ away from 1. In a four-square representation, a suitable pair $u,v$ with $5\mid u^2+v^2$ allows an integral change of variables extracting a factor of five. [Reflections](BinaryReflect.lean) preserve the norm and force strong restrictions when this move keeps failing.
- For $[1,0,10]$ and $[2,0,5]$, [BinaryResidual](BinaryResidual.lean) handles even targets at least eight and proves that the only remaining issue is odd targets. [BinaryPrimitive](BinaryPrimitive.lean) gives every positive odd number a primitive four-square vector. Order the coordinates so that the first three have the same parity. [BinaryTenA](BinaryTenA.lean) and [BinaryTenB](BinaryTenB.lean) then give both representations for every odd target above 43.

For the last two forms the signs, locations and parity of a usable pair matter. If no pair works, every admissible reflection must avoid a successful residue pattern modulo five. For a signed vector $h$ with three unit entries and one zero, $X\mapsto X-2(X\cdot h)h/3$ is integral when $3\mid X\cdot h$. The argument lifts congruences through powers of three. In the first case [the resulting identities](BinaryTenABounds.lean) bound the norm by $43t^2$ for a common divisor $t$ of the starting coordinates. In the second case [the finite transitions](BinaryTenBLift.lean) and [the final bound](BinaryTenBBound.lean) force norm at most 19 on a primitive starting vector. Only the starting vector needs to be primitive.

### Why three or four distinct values suffice

When $32\nmid D$, [BinaryTernary](BinaryTernary.lean) proves eventual representation by exactly three distinct positive values. [BinaryThreeChart](BinaryThreeChart.lean) normalizes the form and [BinaryLegendre](BinaryLegendre.lean) chooses a target avoiding the three-square obstruction. [BinarySpin](BinarySpin.lean) and [BinaryPlane](BinaryPlane.lean) keep one coordinate zero and enforce separation in the other three. This uses the common-radius construction from the [four-value proof](CHECKING.md#the-unconditional-44-branch). The latter also proves the lower bound of four when $32\mid D$.

## Reproduction and credit

The full [public workflow](.github/workflows/verify.yml) runs [verify.py](verify.py). For a focused offline check use Lean 4.36.0, a Lake environment with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies already built, and the pinned [Defs.lean](https://github.com/abdulrahimiqbal/erdos338-complete/blob/07b506a8eb99095f154b56002b11b180aa406512/Erdos338/Defs.lean) by Rahim Iqbal. Run this from the Lake project, with both paths set to absolute paths.

```sh
lake env python3 -IBu "$BINARY_REPO/check-binary.py" "$IQBAL_REPO/Erdos338/Defs.lean"
```

The [focused checker](check-binary.py) verifies the definition file against [its pin](sources.sha256), builds exactly 74 modules including that file in a fresh directory, checks the classification, the set-level equivalence and nine dependency reports, then runs `leanchecker --fresh`. It reuses compiled Mathlib. The full audit also changes each row of the table separately and tests weaker hypotheses, a shorter prefix and altered order and query conclusions. Each changed signature must produce the predicted type mismatch.

The five source files in [ThreeSquaresLib](ThreeSquaresLib) are **unmodified** from [Juan Pablo Traverso Gianini's formalization of the Gauss–Legendre three-square theorem](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5/ThreeSquaresLib), with the [Apache 2.0 license](ThreeSquaresLib/LICENSE) retained. Their hashes appear in [SHA256SUMS](SHA256SUMS). We also use Mathlib's Lagrange four-square theorem. The [binary paper](papers/binary.pdf) gives historical references and credits for the classical arithmetic results. The binary proof here uses Iqbal's definitions and no further theorem from that project. See the [earlier work and credit](README.md#earlier-work-and-credit) for the broader problem and the role of AI assistance.
