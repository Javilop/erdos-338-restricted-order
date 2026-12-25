# Reading and checking the article

[Overlap of unlabelled sums and the two orders of an additive basis](overlap.pdf) has 26 A4 pages and 21 linked references. [The LaTeX source](overlap.tex) includes the TikZ figure and bibliography. Javi Lopez is the sole named author. Page 26 records AI contributions and the scope of the separate formalization.

## Where to start

* Theorems 1–3 give the infinite criterion, the sharp partial-overlap theorem with stability and the extremal return probability. Section 3.4 proves stability for both kinds of extremizers, including their common boundary.
* Definition 5 and Theorem 6 on pages 8–9 allow any row budget $h\ge\max(2,h(A))$. The zero threshold means $\widehat h(A)\le h$. At the ordinary order this tests equality. The threshold proof reuses a root only within the subfamily whose chosen representatives contain their own petals. The defects of equally long repeated petals can differ. Lemma 7 needs only a quarter of the input rows to have distinct lifts.
* Theorem 8 separates eventual coverage, bounded gaps and unbounded gaps. Theorem 9 evaluates the minimum at ordinary order two. Sections 6–7 establish sharpness and exhibit losses of individual information. The match in Section 7.1 has score one even though every individual row fails.
* Theorem 13 evaluates the threshold from recurrent blocks. Corollary 14 gives optimal window lengths for one family. A finite alphabet alone gives no stopping rule for finding the recurrent blocks of arbitrary infinite data.
* Theorem 15 on pages 18–21 gives an eventual result for triangular numbers, including sparse deletions of indices, and a finite guarantee without deletions when each total occurs at most $N/2$ times. It also evaluates the scores of the squares. Theorem 16 treats disjoint four-term lifts and Corollary 17 gives an explicit test under a uniform deletion bound.
* Theorem 18 on pages 23–25 constructs one thin set of squares for all extensions of ordinary order at least four, allowing finitely many omissions. The decision uses the congruence class of each normalized entry and the presence of powers of four. The size scale is classical. Section 10 credits Wirsing, the survey of Nathanson, the probabilistic construction of Erdős and Nathanson and Spencer's overlap argument.

## Points to check in the proofs

**Column cost.** A preferred column is fixed for each index across the whole array. For prescribed row multisets one can attain the sum of their defects exactly when there is a single colouring injective on each support. Choosing columns independently within each row can give a wrong answer. The three pairs on three labels at width two form a small example.

**Triangles.** The count in [Rudnick, Wigman and Yesha, §4, equation (4.1)](https://www.numdam.org/item/10.5802/aif.3068.pdf#page=21) covers all positive norms outside residues 0, 4 and 7 modulo eight. Its constant is ineffective. The argument gives no effective last failure or unrestricted cutoff $N_0$. For the finite guarantee, [Halter-Koch, p. 13, Corollary 1(c) and footnote 2](https://www.impan.pl/shop/en/publication/transaction/download/product/103430#page=2) leaves at most one possible exceptional norm above 627. The script enumerates the distinct positive triangular sums through 78, including sums with fewer than three terms. An exceptional total could have multiple different input rows.

**Thin squares.** [Ewell, Theorem 1](https://www.fq.math.ca/Scanned/41-3/ewell.pdf) gives the four-square formula. For $8\nmid n$ the construction yields at least $\lfloor\log n\rfloor$ pairwise disjoint lifts for all sufficiently large $n$. In the maximal collection estimate, counting unordered collections supplies the factorial in the denominator. This makes the failure bound summable even for a logarithmic number of lifts. Counting four-sets shows that this uniform lower bound has optimal order at the stated size.

**Omissions.** The middle row of Theorem 18 can fail under any allowance tending to infinity. With all powers of four present, each deletion of $9\cdot4^j$ removes the only ordinary lift of $14\cdot4^j$ in at most four squares. On odd totals the entire sequence of such deletions costs at most $1+\log_4 n$ members of a disjoint family. The remaining lifts still give restricted order at most five.

## Reproduction

Run in a clean directory containing the source and [test script](overlap-check.py). Tectonic may need its standard bundle on a first run.

~~~sh
mkdir -p build
tectonic --keep-logs --keep-intermediates --outdir build overlap.tex
pdftotext -layout build/overlap.pdf build/overlap.txt
pdftotext -bbox build/overlap.pdf build/words.xhtml
pdfinfo -url build/overlap.pdf
pdftoppm -r 84 -png build/overlap.pdf build/page
python3 -B overlap-check.py
~~~

The local build used Tectonic 0.17.0, Poppler 26.04.0 and Python 3.14.5. The preamble agrees with the project's triangular-number article through the start of the document apart from its title metadata and running title. The log had no overfull or underfull boxes, missing characters, unresolved references or TeX warnings. All 26 pages were inspected as rendered images. All 17,767 word bounding boxes were within the page dimensions, and the 21 distinct external links matched the bibliography.

Two builds from empty output directories gave identical extracted text, external links and rendered PNGs. PDF metadata can vary. The two runs of the finite checks gave identical output.

## What the script tests

The checks use Python's standard library. Run with assertions enabled. The script exhausts all arrays with three possible labels and blanks at sizes $3\times2$ and $2\times3$, compares cost with every assignment of preferred columns, groups placements by row multisets and checks each single deletion. It also tests unequal petal defects and compares row budgets three and four for the example modulo six.

The packing checks enumerate the independent bits of small finite systems exactly. The four extension tests use square sets through 65,536 with explicit additions or omissions, comparing ordinary and distinct lifts on the interval from 16,384 through 65,536. They include the failure pattern for the deleted labels $9\cdot4^j$.

~~~text
Dyadic obstruction and repair congruences 47064
Conditional bounds in the avoidance argument 24576
Disjoint collection bounds 768
Array layouts, row profiles and single deletions (8192, 1400, 36864)
Root reuse, sign bound and budget checks on totals 121
Triangular failures through 78 [2, 5, 8, 12, 20, 23, 33]
Extensions and late totals per extension (4, 49153)
Explicit rational constants and Figure 1 checked
Boolean functions and affine counts [(16, 6), (256, 8), (65536, 10)]
Exact iid inequalities and nontrivial maximizers (18200, 12)
Integral balanced three-shift groups 3600
Order-two local configurations and pairs (65792, 4480)
Four-square tower multiset counts [1, 2, 2, 2, 2, 2]
All degrees tested in single-deletion bases 180369
General tag profiles 435
Modular cost rows 2880
Explicit shifted groups 110812
Full-score matches with all rows failing 36260
~~~

The computations cover finite identities, examples and rational inequalities. The article gives proofs on paper using the cited arithmetic results. The existence proof in Section 10 uses a probability-one argument. No finite generation algorithm for this set or decision procedure on all infinite bases is asserted.
