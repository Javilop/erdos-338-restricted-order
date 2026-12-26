# Four vertices detect equality of additive orders

[Erdős and Graham, Remark 3(iii)](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6) ask when a basis has the same order with distinct summands.

**Criterion.** Let $h$ be its ordinary order. Choose $m$ different totals of at most $h$ positive basis elements, each formed with a repetition. Keep only the set of pair sums of different chosen totals. On the values representable by at most $h$ distinct basis elements, join two different values if their sum is in that set. The orders agree exactly when **some $m$ forces a four-clique for every choice**.

**Why four suffice.** If distinct representations start at $N$, take $m=N+4$. Otherwise select arbitrarily many exceptional totals with successive ratios greater than four. For a clique $a<b<c<d$, write $c+d=x_t+x_M$ with $t<M$. The three edges at $d$ must all use $x_M$ by the gaps. Write the other two as $a+d=x_r+x_M$ and $b+d=x_s+x_M$. Comparing $(a+b)+x_t$ and $(b+c)+x_r$ with $(a+c)+x_s$, uniqueness of three-term sums forces $a+c=x_r+x_t$. Hence $d=x_M$, impossible.

**Sharpness.** Remove $(s,2s]$ for every $s=8,64,512,\ldots$ from the positive integers. The resulting basis has order two, with distinct representations failing at every $2s$. Yet any six positive input values give a triangle. Three good values suffice. Otherwise four bad values $2p<2q<2r<2s$ give the three vertices $s+p+q-r$, $s+p+r-q$, $s+q+r-p$.

**Scope.** [Four](Four.lean) and [Three](Three.lean) prove the criterion and sharpness in Lean. [FourExamples](FourExamples.lean) gives explicit certificates. For positive squares, the totals $2\cdot 4^{2i}$ give arbitrarily long lists with no four-clique at order four. A uniform 2-adic lemma forces repetition at these particular totals. For positive triangular numbers, 84 inputs suffice at order three **assuming** [halterKochPair](TrianglePair.lean#L20-L25), the external assertion that among two different integers above 627 congruent to 3 modulo 8, one is a sum of three distinct positive squares. That premise already suffices for eventual distinct representations. The graph certificates do not replace the arithmetic of the examples.

A finite test never asks which input has a distinct representation. In a [written example](FOUR.md#a-finite-example-in-which-every-input-fails), all $m$ inputs fail individually, yet the graph contains an $(m-1)$-clique for arbitrarily large $m$. Recovery only enters the proof on specially chosen lists. No decision procedure for arbitrary infinite bases is asserted.
