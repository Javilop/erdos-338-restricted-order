# A four-vertex criterion for equal orders

This supplement concerns [Erdős and Graham, Remark 3(iii), p. 206](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6). It uses the “at most” convention of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/1076d77b36b87e3b467fa87052a97951773191e9/FormalConjectures/ErdosProblems/338.lean#L105-L118). The size of the graph pattern is independent of the order. The claims below are in addition to the earlier sunflower characterization.

## The test

Let $A$ be a basis of ordinary order $h$. Make two sets directly from its elements.

* $C$ consists of totals of at most $h$ positive elements of $A$ with at least one repetition.
* $V$ consists of totals of at most $h$ distinct elements of $A$, including the empty total.

Choose a finite $X\subset C$. Keep only the support $P_X=\{x+x':x,x'\in X,\ x\ne x'\}$. Form the graph on $V$ joining distinct $u,v$ if $u+v\in P_X$. All nonisolated vertices are at most $\max P_X$, so a given finite challenge only needs a finite prefix of $A$. There is no matching, multiplicity or consistency requirement on the input pairs witnessing different edges.

**Theorem.** The two orders agree exactly when the sizes of $X$ giving a graph without $K_4$ are bounded. Four is the smallest clique size that works for all bases, even at ordinary order two.

Equivalently, for some $m$ every $m$-element challenge gives a $K_4$. This is a characterization, with no assertion of an algorithm for finding $m$ on arbitrary infinite inputs. The Lean test uses strictly increasing enumerations, reading only the first $m$ entries. Each finite increasing list admits such an extension. No test asks whether an individual member of $X$ lies in $V$.

## Proof of the criterion

If every integer from $N$ onward is a distinct total, $N+4$ challenges leave at least four distinct totals, giving the desired clique.

Otherwise arbitrarily large integers lie in $C\setminus V$. Indeed, take an ordinary word for each sufficiently large exception and drop zeros. Choose arbitrarily long increasing lists of these integers with $4x_i<x_j$ for $i<j$. Three-term sums from such a list determine their index multisets, with repetitions allowed. To see this, cancel common entries and compare the largest remaining term with the entire opposite side.

Suppose $a<b<c<d$ form a clique. Write $c+d=x_t+x_M$ with $t<M$. Then $d>x_M/2$. All three edges at $d$ have larger index exactly $M$. A pair entirely below $M$ totals less than $x_M/2$, and a larger index alone exceeds $c+d$. Write
$$
a+d=x_r+x_M,\qquad b+d=x_s+x_M,\qquad c+d=x_t+x_M .
$$
Here $r,s,t$ are distinct. Write $a+c=x_p+x_q$. Now
$$
(a+b)+x_t=(a+c)+x_s,\qquad
(b+c)+x_r=(a+c)+x_s .
$$
Both bracketed totals on the left are input pair sums. Uniqueness for triples forces $t,r\in\{p,q\}$. Thus $a+c=x_t+x_r$, and adding the first and third equations at $d$ gives $d=x_M$. This contradicts $X\cap V=\varnothing$.

See [Four.lean](Four.lean), especially `recover`, `at_budget` and `eq_order`. The Lean proof uses the exceptional-word extraction from [BadFlower.lean](BadFlower.lean). It does not invoke the sunflower criterion or its inverse theorem.

## Why a triangle is insufficient

Put $s_j=8^{j+1}$ for $j\ge0$. Remove every interval $(s_j,2s_j]$ from the positive integers to obtain $B$. Every integer in a removed interval short of its right endpoint is a sum of the two distinct retained integers $\lfloor(n-1)/2\rfloor$ and $n-\lfloor(n-1)/2\rfloor$. They lie in $(s_j/4,s_j]$. At $2s_j$ the only representation within budget two uses $s_j$ twice. Hence the ordinary order is two and the restricted order is larger.

Every six distinct positive integers give a triangle, even without requiring them to be collision totals. Three good values suffice. Otherwise four of the inputs are bad, say $2p,2q,2r,2s$ where $p<q<r<s$ are scales. Take
$$
s+p+q-r,\qquad s+p+r-q,\qquad s+q+r-p .
$$
These are distinct and in $(s/2,2s)$, which contains no bad endpoint. Their pair sums are $2s+2p,2s+2q,2s+2r$. Thus the triangle test accepts $B$. This also rules out all smaller positive clique sizes. See [Three.lean](Three.lean), in particular `Sharp.good`, `Sharp.bad`, `Sharp.six` and `Sharp.sharp`.

## A finite example in which every input fails

Here is a written example, strengthening the finite separation in Example 9 of [the main paper](paper.pdf#page=6) for the new graph. Take the positive multiples of six together with $1,3,4$. The ordinary order is three. Each residue is a sum of at most two tags with repetitions allowed, and at least one summand must be a multiple of six for large targets. The restricted order is four. Distinct finite tags reach residue two only by using all three, and every residue can be reached with at most three distinct tags.

Take $m\ge5$ consecutive indices $i=2,\ldots,m+1$ and $x_i=6i+2$. Each is $6i+1+1$. None has a distinct representation within budget three. Nevertheless the $m-1$ values $y_i=6i+5=6i+1+4$ for $2\le i\le m$ form a clique. For $i<j$ one has $y_i+y_j=x_i+x_{j+1}$. Thus a finite graph query can succeed with arbitrarily many bad inputs and no good ones. Reconstruction is a property of the special subfamilies extracted in the proof.

## Certificates for the two classical examples

[FourExamples.lean](FourExamples.lean) treats positive squares and positive triangular numbers. In the first case, a uniform two-adic rigidity lemma forces every expression for $2\cdot 4^k$ in four slots, allowing zeros, to repeat $4^k$. Use $k=2i$ for the gaps. Recovery then rules out a four-clique on every initial segment. This argument excludes specific totals uniformly. It needs no assumption on three-square representations and does not prove the classical exact restricted order five.

In the second case, for any two distinct $u,v\ge79$, apply [the external pair hypothesis](TrianglePair.lean#L20-L25) to $8u+3$ and $8v+3$. At least one of $u,v$ is then a total of at most three distinct positive triangular numbers, discarding zero if present. Among the five largest entries of an increasing list of 84 nonnegative integers at least four therefore give vertices. This is a graph certificate with an explicit size bound, conditional on that hypothesis. The same assumption already implies eventual distinct representability directly.

## A higher-uniformity variant

For any $k\ge2$ replace pairs by $k$-subsets and require a complete $k$-uniform hypergraph on $2k+1$ vertices. Again the edge witnesses need not be injective. On the extracted strong input sequence, if two different edges used the same witness, exchange a vertex of their symmetric difference in each direction. The two new witnesses must sum as incidence vectors to twice the common old witness. They are 0–1 vectors, so both witnesses must be unchanged. But the exchanged vertices have different values. This proves automatic injectivity, and the earlier reconstruction theorem applies. See [Cliques.lean](Cliques.lean). Only the graph case asserts an optimal clique size. These support tests do not claim the primitive-order guarantee of the original sunflower test.
