# Reader guide: what the 18 results say

This guide explains the single Palomar submission for Kong–Zeng, [*To cover a permutohedron*, arXiv:2509.13877v3](https://arxiv.org/abs/2509.13877v3), 9 April 2026. Start with the geometric question below; the declaration map then identifies the exact contract for each result. The [independent Challenge](PermutohedronChallenge.lean) is the authority for statement details, and [comparator.json](comparator.json) selects all 18 results against [PermutohedronSolution.lean](PermutohedronSolution.lean).

Verification certificates are specific to a source commit and its configuration. Consult [VERIFICATION.md](VERIFICATION.md) for the checked releases and their evidence. The [preserved C2 certificate](verification/candidate-c2-complete/README.md) records the historical three-configuration candidate; it is not automatically a certificate for a later refactor.

## The geometric question

Take $n$ distinct real numbers $a_1,\ldots,a_n$. Their permutation vertices are

```math
\mathcal V(a)=\{(a_{\sigma(1)},\ldots,a_{\sigma(n)}):\sigma\in S_n\}.
```

There are exactly $n!$ of them. The permutohedron is their convex hull, and every one of these points is an extreme point of that convex hull. All vertices lie in

```math
H_a=\left\{x\in\mathbb R^n:\sum_i x_i=\sum_i a_i\right\},
```

which is exactly their affine span when $n>0$. Thus a permutohedron of order $n$ has dimension $n-1$. The standard tuple is $(1,\ldots,n)$.

We ask for the minimum size of a family of affine hyperplanes whose union contains **every vertex**. Each hyperplane has equation

```math
H(b,c)=\{x:b\cdot x=c\},\qquad b\ne0,
```

and must differ as a set from $H_a$. Excluding $H_a$ is essential, since it would give a one-member cover of every vertex. Hyperplanes parallel to and disjoint from $H_a$ remain permitted. Their inclusion makes the statement quantify over exactly the source's allowed hyperplanes; they contribute zero to any intersection count.

In Lean, `Point n` is `Fin n → ℝ`; `vertexSet a` is the set above, and `vertices a` is its finite-set version. `AffineHyperplane` records the equation and the nonzero-normal proof. `IsAdmissible` is the carrier inequality with `ambientHyperplane a`. `IsVertexCover` combines admissibility of every member with coverage of every vertex. The public geometric bridges prove that this equation model also covers arbitrary nonempty affine subspaces maximal among proper affine subspaces.

### Two small examples

**Order three.** The permutations of $(1,2,3)$ form a hexagon in $x_1+x_2+x_3=6$. A permitted plane in $\mathbb R^3$ cuts that plane in a line, or has empty intersection with it. Theorem 1 bounds the number of vertices on the line by $2!=2$. Hence at least three covering lines are needed. The coordinate cuts $x_1=1$, $x_1=2$, and $x_1=3$ each contain two vertices and give a cover of size three.

**Order four.** The permutations of $(1,2,3,4)$ give 24 vertices in the three-dimensional affine space $x_1+x_2+x_3+x_4=10$. The three equations

```math
x_1+x_2=5,\qquad x_1+x_3=5,\qquad x_1+x_4=5
```

give a cover. At every vertex, the entry complementary to $x_1$ under $r\mapsto5-r$ occurs in exactly one other coordinate. These three hyperplanes therefore partition the vertices into three sets of eight. They are hyperplanes in $\mathbb R^4$, and their restrictions are planes inside $H_4$. Corollary 2 proves that three is minimal. The odd-order bound of six vertices per hyperplane does not apply here.

## The main results

**Theorem 1.** For odd $n\ge3$, any permitted real hyperplane contains at most $(n-1)!$ vertices of the standard permutohedron. No rationality, coordinate, centrality, or generic-position restriction is imposed on its normal.

**Corollary 2.** The standard permutohedron needs at least $n$ covering hyperplanes for odd $n\ge3$, and at least $n-1$ for even $n\ge4$. The repository also proves matching upper bounds, so these are the exact minima:

```math
\text{minimum cover size}=
\begin{cases}
n,&n\ge3\text{ odd},\\
n-1,&n\ge4\text{ even}.
\end{cases}
```

The coordinate equations $x_1=j$, $1\le j\le n$, give the odd upper bound. For even order, $x_1+x_j=n+1$, $2\le j\le n$, give the upper bound because every entry has a distinct complementary entry. The dimension restrictions ensure that each equation is a genuine permitted hyperplane. At $n=2$, the sole complementary-pair equation would be the excluded ambient hyperplane.

**Theorem 3** gives a sufficient condition for the stronger $n$-member lower bound for an arbitrary injective real tuple. Define

```math
G_a(z)=\prod_i(z-a_i),\quad F_a(z)=G_a(z)-G_a(0),\quad
p_{a,y}(z)=F_a(z)+(-1)^n y.
```

The branch parameters are

```math
B_a=\{v\in\mathbb C:\exists p\in\mathbb C,
\ F_a'(p)=0\ \text{and}\ F_a(p)+(-1)^n v=0\}.
```

For $n\ge2$, injectivity already implies that the $n-1$ critical points are distinct, simple, and real. The additional hypothesis is that their **branch values are distinct**: $|B_a|=n-1$. A branch value is $(-1)^{n+1}F_a(p)$, so it agrees with an ordinary critical value in odd degree and is its negative in even degree. Lean's `HasDistinctCriticalValues` explicitly includes a finite set representing $B_a$; an infinite set cannot satisfy the condition by a cardinality convention.

Under this condition, a permitted hyperplane contains at most $(n-1)!$ permutation vertices. Any cover consequently has at least $n$ members. The equations $x_1=a_j$ always give a cover of size $n$, so the exact minimum is $n$. Theorem 1 follows by proving the critical-value condition for the odd standard tuple.

The order-one case is stated separately. Its sole vertex is its ambient affine hyperplane in $\mathbb R$, so every permitted hyperplane misses it. The intersection count is zero, and no finite permitted cover exists. The source supplies no order-zero convention.

## The proof from root motion to a counting bound

For this walkthrough, assume $n\ge2$, an injective real tuple, and $n-1$ distinct branch values, as in Theorem 3.

The parameter $y$ changes only the constant term of $p_{a,y}$. At

```math
y_0=\prod_i a_i,
```

the polynomial is exactly $G_a$. Thus its $n$ roots are the original generating numbers, and its $n!$ ordered root tuples are exactly the permutation vertices. Away from $B_a$, the roots remain distinct and form a genuine $n$-sheeted covering of the punctured parameter plane.

```mermaid
flowchart TD
  W[Reused Weierstrass preparation] --> L[Small meridian swaps two roots]
  I[Complete coordinate at infinity] --> C[Large circle gives an n-cycle]
  L --> S[Full symmetric root monodromy]
  C --> S
  M[Compatible meridian product] --> S
  S --> N[Analytic continuation proves norm nonzero]
  D[Symmetry and weighted degree] --> B[Sharp hyperplane intersection bound]
  N --> B
  V[Vanishing multiplicity counts vertices] --> B
  B --> T[Theorem 3]
  O[Odd standard critical-value separation] --> T1[Theorem 1]
  T --> T1
  T1 --> K[Counting and even facet reduction]
  K --> R[Corollary 2]
```

### 1. Local monodromy: corrected Claim 4

Near a simple critical pair $(p,v)$, the reused classical complex Weierstrass preparation theorem writes the family as a quadratic factor times a nonvanishing analytic unit. Completing the square gives local coordinates in which

```math
p_{a,y}(z)=(w^2-\beta(y))\gamma(z,y),\qquad
\beta(v)=0,\quad \beta'(v)\ne0,\quad \gamma(p,v)\ne0.
```

A sufficiently small once-traversed circle around $v$ exchanges the two square-root branches. All other roots are simple at $v$, so each has a single-valued analytic branch on a neighborhood and returns to itself. Moving this loop to another regular basepoint along a branch-avoiding connector conjugates the root permutation, preserving the fact that it is a transposition.

The public contract concerns actual continuous root lifts and their unique endpoints. It proves the existence of suitable small circles and of connectors to every regular basepoint; every such connector gives a transposition. It does not define monodromy by choosing a permutation with the desired property.

### 2. Monodromy at infinity: corrected Claim 5

For a sufficiently large basepoint $y_*$, the explicit loop

```math
y(t)=y_*\exp(2\pi i t),\qquad 0\le t\le1,
```

avoids all branch values. A reciprocal analytic coordinate reduces the equation for **every root** to

```math
\eta(1/z)^n=1/y.
```

The proof includes the uniform size estimate that brings all roots into this coordinate chart. Inverting $y$ reverses the circle's orientation. The resulting power-map rotation, with this sign accounted for, is still a full $n$-cycle. The public contract proves genuine path lifting, fiber cardinality $n$, cycle order $n$, and absence of fixed roots. This result holds for every real tuple when $n\ge2$; it does not require the tuple to be injective.

### 3. From these loops to the full symmetric group

The small loops must use compatible access paths. The proof constructs those paths together with a based homotopy identifying the appropriate product of meridians with the once-positive outer circle. With the critical-value hypothesis, every local factor is a transposition and their product acts as an $n$-cycle.

A group generated by these transpositions acts transitively because it contains that cycle. The graph joining the two labels swapped by each generator is therefore connected, and edge transpositions of a connected graph generate $S_n$. Transitivity together with just one transposition would not suffice for this conclusion; the proof uses the complete generating family.

There are two different actions here. Root monodromy acts on $n$ roots. Its induced action acts on the $n!$ orderings of those roots. A swap of two root labels moves every ordered tuple when $n\ge2$; it is not a swap of only two points of the ordered fiber. The development proves that the induced action agrees with actual path lifting in the ordered-root space.

### 4. The symmetric norm and the intersection bound

Let $L(x)=b\cdot x-c$ be the hyperplane equation, now over $\mathbb C$. Multiply its values over all orderings:

```math
N(x)=\prod_{\sigma\in S_n}L(x_{\sigma(1)},\ldots,x_{\sigma(n)}).
```

This polynomial is symmetric and has total degree at most $n!$. Express it in the elementary symmetric polynomials, assigning weight $d$ to the $d$-th elementary symmetric polynomial. On the root family, the first $n-1$ of those coordinates are fixed and the last is $y$. The result is a one-variable polynomial $Q(y)$ with

```math
\deg Q\le n!/n=(n-1)!.
```

Two further facts are essential:

1. **$Q$ is nonzero.** If the product vanished identically, one factor would vanish as an analytic germ. Analytic continuation along actual ordered-root paths, together with full symmetric monodromy, would force $L$ to vanish at every original permutation vertex. The affine-span theorem would then force the hyperplane to equal $H_a$, contradicting admissibility.
2. **Multiplicity counts every covered vertex.** At the regular parameter $y_0$, the roots admit simultaneous analytic labels. Each original vertex on the hyperplane supplies a vanishing factor of $Q$, hence contributes at least one to its vanishing order at $y_0$. All these vertices share the same parameter: counting distinct parameter values would not work.

Consequently,

```math
|\mathcal V(a)\cap H|\le\mathrm{ord}_{y_0}Q\le\deg Q\le(n-1)!.
```

This is the repository's F2 route. The supporting F1 geometry establishes finite fibers, component and density facts, and irreducibility via a prime vanishing ideal under the source hypotheses. The selected intersection proof uses the norm argument above; no general Bézout theorem or general curve-degree theorem is asserted. Neither irreducibility nor a bound of Bézout type is an added hypothesis of Theorem 3.

### 5. Counting, parity, and further consequences

For odd standard order, the real critical-point analysis separates all branch values. Theorem 3 therefore gives Theorem 1, and counting $n!$ vertices against at most $(n-1)!$ per hyperplane gives $m\ge n$.

For even $n\ge4$, consider the $n$ vertex facets $x_j=n$. Each becomes the standard permutohedron of odd order $n-1$ after deleting coordinate $j$. A permitted hyperplane cannot contain two whole such facets. If $m\le n-2$, at least one facet is contained in none of the covering hyperplanes. Restrict the cover to it, treating empty restrictions separately. The odd-order bound gives

```math
(n-1)!\le m\,(n-2)!,
```

contradicting $m\le n-2$. Thus $m\ge n-1$.

The generic consequence packages suitable nondegeneracy conditions into a nonzero polynomial on the space of real tuples. Its nonvanishing locus is nonempty, Euclidean open dense, and Zariski open dense; all tuples there are injective and require at least $n$ covering hyperplanes. The coordinate construction makes that minimum exact. The four-element consequence says that a strictly increasing tuple covered by three permitted hyperplanes must satisfy $a_1+a_4=a_2+a_3$.

## All 18 selected contracts

Every declaration below is in the namespace `PermutohedronCover`. The numbers are navigation labels for this submission, not additional paper theorem numbers. The implementation column names the file where the public theorem is proved; the independent statements all live in [PermutohedronChallenge.lean](PermutohedronChallenge.lean).

| # | Declaration | Readable contract | Implementation |
| --- | --- | --- | --- |
| 1 | `odd_hyperplane_vertex_bound` | Theorem 1: odd $n\ge3$, standard tuple, arbitrary permitted real hyperplane; intersection count at most $(n-1)!$. | [Main.lean](PermutohedronCover/Main.lean) |
| 2 | `odd_vertex_cover_lower_bound` | Corollary 2, odd case: every permitted standard cover has $m\ge n$, for odd $n\ge3$. | [Main.lean](PermutohedronCover/Main.lean) |
| 3 | `even_vertex_cover_lower_bound` | Corollary 2, even case: every permitted standard cover has $m\ge n-1$, for even $n\ge4$. | [Main.lean](PermutohedronCover/Main.lean) |
| 4 | `distinct_critical_values_hyperplane_bound` | Theorem 3: $n\ge2$, injective real tuple, $n-1$ distinct branch values; each permitted hyperplane contains at most $(n-1)!$ vertices. | [Main.lean](PermutohedronCover/Main.lean) |
| 5 | `distinct_critical_values_cover_lower_bound` | Theorem 3's cover consequence: under the same tuple and branch-value hypotheses, every permitted cover has $m\ge n$. | [Main.lean](PermutohedronCover/Main.lean) |
| 6 | `coordinate_vertex_cover_exists` | For every injective real tuple of order $n\ge2$, a permitted cover with $n$ hyperplanes exists. | [CoveringNumbers.lean](PermutohedronCover/CoveringNumbers.lean) |
| 7 | `even_standard_vertex_cover_exists` | For even $n\ge4$, a permitted standard cover with $n-1$ hyperplanes exists. | [CoveringNumbers.lean](PermutohedronCover/CoveringNumbers.lean) |
| 8 | `fiberPolynomial_at_product` | For every real tuple, including tuples with repeated entries, $p_{a,\prod_i a_i}=G_a$. | [SymmetricPolynomials.lean](PermutohedronCover/SymmetricPolynomials.lean) |
| 9 | `meridian_root_path_lifting_is_transposition` | Corrected Claim 4: for $n\ge2$, at a simple critical pair with all other roots simple over its branch value, sufficiently small once-positive meridians transported to any regular basepoint induce a transposition by actual root lifting. | [MonodromyContracts.lean](PermutohedronCover/MonodromyContracts.lean) |
| 10 | `large_circle_root_path_lifting_is_nCycle` | Corrected Claim 5: for any real tuple of order $n\ge2$, every sufficiently large once-positive circle has genuine root monodromy a full $n$-cycle on a fiber of cardinality $n$. | [MonodromyContracts.lean](PermutohedronCover/MonodromyContracts.lean) |
| 11 | `generic_vertex_cover_lower_bound` | For $n\ge2$, a nonzero real polynomial has a nonempty nonvanishing locus, open dense in both Euclidean and Zariski topology, consisting of injective tuples whose every permitted cover has $m\ge n$. | [Consequences.lean](PermutohedronCover/Consequences.lean) |
| 12 | `four_element_three_cover_pair_sums` | For a strictly increasing real tuple of order four, an actual permitted three-hyperplane cover implies $a_1+a_4=a_2+a_3$. This selected contract is the necessary direction. | [Consequences.lean](PermutohedronCover/Consequences.lean) |
| 13 | `extremePoints_convexHull_vertexSet` | For every real tuple, even with repeated entries, the permutation orbit equals the extreme-point set of its convex hull. | [ConvexVertices.lean](PermutohedronCover/ConvexVertices.lean) |
| 14 | `coe_affineSpan_vertexSet` | For a positive-order injective tuple, the affine span of its permutation vertices is exactly $H_a$. | [Hyperplanes.lean](PermutohedronCover/Hyperplanes.lean) |
| 15 | `exists_affineHyperplane_of_isCoatom` | Every nonempty affine subspace maximal among proper affine subspaces has an equation $b\cdot x=c$ with $b\ne0$. | [Hyperplanes.lean](PermutohedronCover/Hyperplanes.lean) |
| 16 | `AffineHyperplane.exists_isCoatom` | Every hyperplane given by such a nonzero-normal equation is a nonempty affine subspace maximal among proper affine subspaces. | [Hyperplanes.lean](PermutohedronCover/Hyperplanes.lean) |
| 17 | `dimension_one_intersectionCount_eq_zero` | For an order-one tuple, every permitted hyperplane has zero intersection with the sole permutation vertex. | [DimensionOne.lean](PermutohedronCover/DimensionOne.lean) |
| 18 | `dimension_one_vertex_cover_impossible` | For an order-one tuple, no finite family of permitted hyperplanes covers its sole permutation vertex. | [DimensionOne.lean](PermutohedronCover/DimensionOne.lean) |

## Why the source corrections are visible

The completion label is **`COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS`**. The proof preserves the paper's main results and analytic mechanism, while stating the needed auxiliary hypotheses precisely. [SOURCE_REPAIRS.md](SOURCE_REPAIRS.md) gives locations, mathematical justifications, and implementation references.

| Item | What needs care | What the formalization establishes |
| --- | --- | --- |
| R1: Claim 4 | Winding numbers record only abelian information; they do not determine a loop's possibly nonabelian root permutation. | A based transport of a sufficiently small once-traversed meridian swaps exactly two roots. The source-audit document gives a counterexample to the stronger printed wording. |
| R2: Claim 5 | A circle's image does not specify how many times a loop traverses it. Reciprocal coordinates also reverse orientation. | An explicit once-positive large circle induces an $n$-cycle, with the inversion sign accounted for. |
| R3: odd extrema | The printed endpoint range asks for one nonexistent adjacent extremum. | Comparisons are made only when both intervals exist: $j\le n-2$ in the source's indexing. Theorem 1's statement is unchanged. |
| R4: product of meridians | Independently chosen access paths need not give the claimed outer-boundary product. | A compatible system is constructed, with a based homotopy and the actual path-composition convention. |
| R5: even facet reduction | The cited reduction introduces the facet $x_j=n$, but later prints its hull using $x_j=1$. | The restriction uses the intended facet $x_j=n$, including all empty or degenerate restriction cases. |

R1 and R2 repair literal statement hypotheses. R3–R5 explain proof details or a cited typo. The symmetric norm argument is a separately documented proof adaptation. The illustrative counterexamples in the source-audit prose are not themselves claimed as Lean theorems. Original papers, bibliography, and the source figure remain unchanged under [sources/](sources/).

## Reading and checking the submission

For the mathematical boundary, read the [Challenge](PermutohedronChallenge.lean). Its deliberate theorem holes are independent statements, not accepted solution proofs. The [Solution](PermutohedronSolution.lean) imports the proved development. The single [Comparator configuration](comparator.json) selects all 18 contracts, checks their proof types and fixed definitions, permits only `propext`, `Quot.sound`, and `Classical.choice`, and enables independent NanoDa replay.

For implementation details, start at [Main.lean](PermutohedronCover/Main.lean), then follow the modules in the declaration map. The analytic local model reuses ClassicalComplexWPT rather than reproving its central theorem. The pinned versions are Lean `4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, and ClassicalComplexWPT `b4a7273fe5c9752753c52e10494097569089642d`; [WPT_DEPENDENCY_AUDIT.md](WPT_DEPENDENCY_AUDIT.md) records that provenance.

For verification evidence, use [VERIFICATION.md](VERIFICATION.md). Source correspondence is recorded in [PAPER_THEOREM_MAP.md](PAPER_THEOREM_MAP.md) and [SOURCE_AUDIT.md](SOURCE_AUDIT.md), with the overall audit in [AUDIT_REPORT.md](AUDIT_REPORT.md). A verification certificate applies to its recorded source commit and configuration; it is not automatically a certificate for a later refactor. Repository preparation and local checks do not themselves create a public Palomar registration.
