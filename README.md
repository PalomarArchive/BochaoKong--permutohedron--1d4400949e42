# To cover a permutohedron — Lean formalization

This repository formalizes sharp bounds on the number of affine hyperplanes needed to cover every vertex of a permutohedron, together with their analytic proof, from Bochao Kong and Ji Zeng, [*To cover a permutohedron*, arXiv:2509.13877v3](https://arxiv.org/abs/2509.13877v3), dated 9 April 2026.

**One submission, 18 results.** The submission uses one statement file, [PermutohedronChallenge.lean](PermutohedronChallenge.lean), one proof entry point, [PermutohedronSolution.lean](PermutohedronSolution.lean), and one [comparator.json](comparator.json). The [reader guide](READER_GUIDE.md) explains all 18 contracts, the proof, and the source corrections.

**Completion classification: `COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS`.** The corrections below are part of the stated mathematical scope. Verification certificates are tied to exact source commits and configurations: [VERIFICATION.md](VERIFICATION.md) identifies the checked releases and their Comparator, NanoDa, Lean replay, and reproduction evidence. The [preserved C2 certificate](verification/candidate-c2-complete/README.md) concerns the historical three-configuration candidate; it does not automatically certify a later refactor.

## The question and the answer

The standard permutohedron is the convex hull of the $n!$ permutations of $(1,\ldots,n)$. We call $n$ its **order**: it sits in $\mathbb R^n$, but its affine hull

```math
H_n=\left\{x:\sum_{i=1}^{n}x_i=\frac{n(n+1)}2\right\}
```

has dimension $n-1$. We cover its **vertices**, rather than every point of its convex hull. A permitted hyperplane has an arbitrary real equation $b\cdot x=c$, with $b\ne0$, and must differ as a set from $H_n$. A parallel hyperplane disjoint from $H_n$ is allowed; it simply covers no vertices.

| Standard permutohedron | Sharp minimum number of covering hyperplanes | A matching cover |
| --- | --- | --- |
| Odd $n\ge3$ | $n$ | $x_1=j$, for $j=1,\ldots,n$ |
| Even $n\ge4$ | $n-1$ | $x_1+x_j=n+1$, for $j=2,\ldots,n$ |

For odd $n$, **Theorem 1** says that each permitted hyperplane contains at most $(n-1)!$ vertices. Counting gives the odd case of **Corollary 2**. Its even case follows by restricting to a suitable facet of odd order. The displayed constructions prove both lower bounds sharp.

For $n=3$, the six permutations of $(1,2,3)$ form a hexagon in the plane $H_3$. A covering plane in $\mathbb R^3$ meets $H_3$ in a line, or misses it. Each such line contains at most two vertices, and the three lines $x_1=1,2,3$ cover all six. For $n=4$, the permutohedron has 24 vertices and dimension three. Its minimum cover has three members: the hyperplanes $x_1+x_2=5$, $x_1+x_3=5$, and $x_1+x_4=5$ in $\mathbb R^4$, which cut out planes inside $H_4$.

## A criterion for other generating numbers

For distinct real numbers $a_1,\ldots,a_n$, set

```math
G_a(z)=\prod_{i=1}^{n}(z-a_i),\qquad
F_a(z)=G_a(z)-G_a(0),\qquad
p_{a,y}(z)=F_a(z)+(-1)^n y.
```

The paper's branch values are the parameters $v$ for which $p_{a,v}$ has a repeated root:

```math
B_a=\{v:\exists p,\ F_a'(p)=0\text{ and }F_a(p)+(-1)^n v=0\}.
```

**Theorem 3** says that, for $n\ge2$, if $B_a$ has $n-1$ distinct elements, each permitted hyperplane contains at most $(n-1)!$ permutation vertices. Consequently the minimum cover has exactly $n$ members. The sign in the definition of $B_a$ is the paper's parameter convention. The submission also proves that this criterion holds on a nonempty Euclidean and Zariski open dense set of real tuples, and proves the paper's necessary pair-sum condition for a three-hyperplane cover of a four-element tuple.

## How the proof works

The proof follows the paper's polynomial-root monodromy mechanism. Reused **Weierstrass preparation** supplies the local quadratic model. A sufficiently small circle traversed once around one simple branch value, transported to a common basepoint, swaps exactly two roots (**corrected Claim 4**). A sufficiently large circle traversed once acts as an $n$-cycle (**corrected Claim 5**). A checked product relation for compatible meridians then gives the full symmetric group on the $n$ roots. Its induced action connects all $n!$ ordered root tuples.

The sharp intersection estimate uses the **symmetric norm proof**, called F2 in the development. Multiply a hyperplane equation over all ordered root tuples. Symmetry and weighted degree produce a one-variable polynomial of degree at most $(n-1)!$. Analytic continuation and full monodromy prove it is nonzero. Each vertex on the hyperplane contributes to its vanishing multiplicity at the original parameter, giving the required bound. This is a proved replacement for the paper's Bézout step; the repository does not claim a general Bézout theorem. The [reader guide](READER_GUIDE.md#the-proof-from-root-motion-to-a-counting-bound) gives the details.

## Source fidelity and verification

The five numbered results, both upper-bound constructions, the generic and four-element consequences, and the geometric and order-one boundary interpretations are all selected by the single configuration. [SOURCE_REPAIRS.md](SOURCE_REPAIRS.md) documents five points: Claim 4 needs a transported meridian rather than winding numbers alone; Claim 5 needs one traversal and the correct inversion orientation; the odd-extrema proof needs its valid index range; the meridian product needs compatible access paths; and the cited even-facet reduction has an equation typo. The original sources and figure are preserved unchanged under [sources/](sources/).

The statement file imports only Mathlib and contains deliberate statement holes. The proof entry point supplies closed proofs, and the Comparator checks their types against those independent contracts. The only permitted proof axioms are `propext`, `Quot.sound`, and `Classical.choice`. The exact dependencies are Lean **4.32.0**, Mathlib **81a5d257c8e410db227a6665ed08f64fea08e997**, and ClassicalComplexWPT **b4a7273fe5c9752753c52e10494097569089642d**.

Use [scripts/verify-all.sh](scripts/verify-all.sh) for protected Linux verification and [scripts/clean-checkout.sh](scripts/clean-checkout.sh) for committed-checkout reproduction. For the source-to-Lean map and audits, see [PAPER_THEOREM_MAP.md](PAPER_THEOREM_MAP.md), [AUDIT_REPORT.md](AUDIT_REPORT.md), [WPT_DEPENDENCY_AUDIT.md](WPT_DEPENDENCY_AUDIT.md), and [VERIFICATION.md](VERIFICATION.md). Preparing this repository does not register a submission with Palomar. Original formalization code is Apache-2.0 licensed; preserved papers retain their own licenses and attribution.
