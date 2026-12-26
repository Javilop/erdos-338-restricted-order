# A diagonal obstruction on the space of bases

**Theorem.** Give the space of subsets of the natural numbers its usual product topology. Fix any finite list of Fσ sets and any Boolean function of the answers to the corresponding membership questions. There is an additive basis on which that rule gets equality of the ordinary and restricted orders wrong. The tests may also be specified as relative Fσ sets on the space of bases, since each is the trace of an ambient Fσ set.

Here the ordinary order is unbounded across inputs. At a *specified* order $h$, equality on bases of that order is an Fσ condition, by eventual distinct representability with budget $h$. In particular this obstruction does not rule out a more convenient criterion with an order parameter, or a method for special classes.

## Proof

Write $T=2^{\mathbb N}$ and identify a set with its membership sequence. Let $F_i$ be $n$ tests, let $Y(x)$ be the set of indices they accept at $x$, and write $P(S)$ for the Boolean decision on an answer set $S$.

**Both parities.** The decision set and its complement belong to the difference class $D_\omega(F_\sigma)$, using increasing levels and odd first entry. Indeed, give each subset $S$ of the $n$ indices the stamp
$$
a(S)=2(n-|S|)+{\bf1}_{P(S)}.
$$
At level $j$ take the union, over all $S$ with $a(S)\le j$, of $\bigcap_{i\in S}F_i$. This finite union of finite intersections is Fσ. At $x$ the eligible sets $S$ are precisely the subsets of $Y(x)$, and its unique minimum stamp occurs at $Y(x)$. Repeat with $\neg P$.

**Universal tests.** Fix an injective coding of slots $(i,l,s,w)$ by natural numbers, where $w$ is a binary word of length $s$. Define
$$
Q_i(z)\iff\exists l\ \forall s\quad z[\operatorname{slot}(i,l,s,z\upharpoonright s)]=1 .
$$
For each $l,s$ this bit test is clopen, so each $Q_i$ is Fσ. For *any* given list $G_i=\bigcup_l C_{il}$ of Fσ sets with closed pieces, there is a common $z$ with $Q_i(z)\iff z\in G_i$ for all $i$. Put 1 in a slot precisely when the cylinder of $w$ meets $C_{il}$. All prefixes of $z$ meet a particular closed piece exactly when $z$ belongs to that piece. The code need not be computable.

**Diagonal.** By the first step, $D=\{z:\neg P(\{i:Q_i(z)\})\}$ and its complement have difference rank at most $\omega$. Use the [basis-valued reduction theorem](Ambiguous.lean) of the [rank paper](papers/rank.tex) to obtain a continuous function $f$ taking every tape to a basis such that the orders agree on $f(z)$ exactly for $z\in D$. In the second step take $G_i=f^{-1}(F_i)$. At the common code $z$ for this list the orders agree on $f(z)$ exactly when $\neg P(Y(f(z)))$. This is the promised counterexample.

## Strictness through the first limit

Write Dₙ for the first n sets of an increasing Fσ sequence, accepting points whose first entry has parity opposite to n. A point that does not enter by stage n−1 is rejected. D₀ contains just the empty set. At ω the first accepting index is odd. The dual of a class consists of complements of its members.

The coding argument works for countably many indices. With Qᵢ as above let Uⱼ be the finite union of the first j+1 questions. At the common code of any increasing Fσ chain the answers to Uⱼ coincide with membership in that chain at every index. Therefore at any length n, the set picked out by U cannot have a complement at the same level. Otherwise a code for a chain defining that complement would give a membership value equal to its own negation. The same proof works at ω.

Prepend an empty level to keep a finite decision unchanged when the length increases by one. Append the whole space at index n to complement it. This embeds both polarities of level n in the next level. Non-self-duality then gives a set at the next level outside both previous polarities. Every finite level lies in the ambiguous part of Dω by the Boolean argument above.

The global equality locus counts nonbases as negative. The earlier global completeness theorem and closure under continuous preimages transfer the non-self-duality at ω to that locus. Its complement is outside Dω. Restricting reductions to maps whose outputs are always bases changes the answer. Their pullbacks are exactly the sets in both Dω and its dual. No assertion of Dω-completeness on this promised domain is made.

For h ≥ 2, the locus of bases with equal orders at most h is in D₂ₕ₋₃ and its complement is outside that level. With ordinary order at most h as a promise, a D₂ₕ₋₃ test works and no dual test at that level works. With restricted order at most h as a promise, a dual D₂ₕ₋₄ test works and no D₂ₕ₋₄ test works. These conclusions use the previous upper bounds and basis-valued reductions. At h = 2 the last promise forces equality, the dual of D₀. A bound on the ordinary order differs from prescribing its exact value. We make no claim here about transfinite levels above ω.

## Lean

All names below have prefix `Erdos338.Rank.Diagonal`.

- [Universal.lean](Universal.lean) proves `question_F` and `simultaneous`.
- [NoBoolean.lean](NoBoolean.lean) proves `boolean_ambiguous` and `no_boolean` using the existing `Erdos338.Rank.exact_promise_rank`. There is no appeal to a separate strictness theorem.
- `finite_and_dual` rules out any fixed finite difference level in either polarity. `no_tail_rule` covers finitely many eventual tests with a finite observation for each cell. Infinitely-often tests are covered by negation of the complementary eventual tests.
- [LimitStrict.lean](LimitStrict.lean) proves `match_chain`, `limit_nondual` and `sharp_global`.
- [FiniteStrict.lean](FiniteStrict.lean) proves `level_nondual`, `strict_successor` and `strict_limit`.
- [BudgetStrict.lean](BudgetStrict.lean) imports the original reductions and proves `bounded_strict`, `ordinary_promise_strict` and `restricted_promise_strict`.
- [ReviewRanks.lean](ReviewRanks.lean) restates the main conclusions. [Audit.lean](Audit.lean) checks their axiom dependencies and rejects seven additional altered types.

The observation about relative traces and the fixed-order comparison above are explanatory prose. No efficiency conclusion or classification of all simpler-looking characterizations follows from this theorem.

Javi Lopez coordinated the project. Astra (OpenAI Codex) developed the direct diagonal proof and its Lean formalization and the separation through ω, using the earlier rank theorems.
