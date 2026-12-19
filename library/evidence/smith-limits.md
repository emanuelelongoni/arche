# Diagrams, cones and limits in Smith, Introducing Category Theory

The atoms below close places in Chapters 12, 17 and 20 of Peter Smith,
*Introducing Category Theory*, third edition 3.4a (edition code `S`). Pages
are PDF pages. The printed numbers are 18 lower. The atoms were written for
the tickets named here, in our own words. Each one gives this page as its
source.

## The category of cones, and uniqueness of limits

Ticket #499. Cluster [cat-limits](../clusters/cat-limits.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d19*` | 183 | [Diagram in a category](../atoms/cat-limits/cat.limits.diagram.yaml) |
| `S.n20.1.sample`, `S.n20.1.vertex-inside` | 183 | [Cone over a diagram](../atoms/cat-limits/cat.limits.cone.yaml), the example and the last paragraph |
| `S.d80`, `S.d81` | 186–187 | [The category of cones](../atoms/cat-limits/cat.limits.cone-category.yaml), clauses 1 and 2, with the [proof](../atoms/cat-limits/cat.limits.cone-category.proof.yaml) |
| `S.t84` | 185–186 | [Limits are unique up to a unique isomorphism](../atoms/cat-limits/cat.limits.unique.yaml) with the [direct proof](../atoms/cat-limits/cat.limits.unique.proof.yaml) |
| `S.n20.3.succinct` | 187 | The [second proof](../atoms/cat-limits/cat.limits.unique.proof-terminal.yaml), from uniqueness of terminal objects |
| `S.t85` | 187–189 | [Copies of a limit are limits](../atoms/cat-limits/cat.limits.copy.yaml) with the [proof](../atoms/cat-limits/cat.limits.copy.proof.yaml), [problem](../atoms/cat-limits/x.cat.limits.copies-and-arrows.yaml) (a) |
| `S.t86` | 187–189 | [Cones are arrows into the limit](../atoms/cat-limits/cat.limits.arrows-into.yaml) with the [proof](../atoms/cat-limits/cat.limits.arrows-into.proof.yaml), [problem](../atoms/cat-limits/x.cat.limits.copies-and-arrows.yaml) (b) |
| `S.n20.6.cocone-category` | 191 | [Colimits are limits in the opposite category](../atoms/cat-limits/cat.limits.dual.yaml), clause 2, with the [proof by duality](../atoms/cat-limits/cat.limits.dual.proof-by-duality.yaml), and the [problem](../atoms/cat-limits/x.cat.limits.cocones.yaml) with a direct solution |

The [limit](../atoms/cat-limits/cat.limits.limit.yaml) and the
[colimit](../atoms/cat-limits/cat.limits.colimit.yaml) were held before. They
are defined again here for a diagram of any shape, so that later atoms can
cite one notion.

Where we differ from the book:

* Our diagrams have edges as well as indices. The book speaks of arrows
  between the indexed objects. The two agree when different indices carry
  different objects. When an object is repeated, an arrow of the category does
  not say between which of its copies it stands, and an edge does.
* For Theorem 85 we add the converse. A cone that factors through a limit by
  an arrow which is not an isomorphism is not a limit.
* For Theorem 86 we name the inverse map and check both round trips. We also
  prove the converse, that the bijections characterise limits, and the
  behaviour under a change of vertex, which the book mentions in one sentence.
* The book does not prove the claims on cocones. We derive them by duality,
  and the solution of the problem proves them directly.

**A slip in print, PDF 190.** Definition 84 says that the colimit factors
through every cocone. By the usage of Definition 79 it is the other cocones
that factor through the colimit. The displayed equation is right.
[Our definition](../atoms/cat-limits/cat.limits.colimit.yaml) names the
directions.

## Products, equalisers and their duals as limits

Ticket #500. Clusters [cat-limits](../clusters/cat-limits.json),
[cat-products](../clusters/cat-products.json) and
[cat-equalisers](../clusters/cat-equalisers.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.n12.3.factors-through`, `S.d49` | 121 | [The category of wedges](../atoms/cat-limits/cat.limits.wedge-category.yaml), and a [problem](../atoms/cat-limits/x.cat.limits.recorded-ends.yaml) on the footnote question |
| `S.d50`, `S.n20.2.2-product` | 122, 185 | [Familiar limits](../atoms/cat-limits/cat.limits.familiar.yaml), clause 2, with the [proof](../atoms/cat-limits/cat.limits.familiar.proof.yaml) |
| `S.n12.4.succinct-proof` | 123 | [Second proof](../atoms/cat-products/cat.products.comparison.proof-terminal.yaml) that products are unique |
| `S.t41` | 124 | [Copies of a product](../atoms/cat-products/cat.products.copy.yaml) with the [proof](../atoms/cat-products/cat.products.copy.proof.yaml) |
| `S.n12.6.universal-property` | 125 | [Universal properties](../atoms/cat-limits/cat.limits.universal-property.yaml) |
| `S.n12.7.initial-corner` | 126 | [Problem on corners](../atoms/cat-limits/x.cat.limits.corners.yaml) with its [solution](../atoms/cat-limits/x.cat.limits.corners.solution.yaml) |
| `S.t67` | 157–158 | [Equalisers are unique](../atoms/cat-equalisers/cat.equalisers.unique.yaml) with the [direct proof](../atoms/cat-equalisers/cat.equalisers.unique.proof.yaml) |
| `S.n17.3.slick` | 159 | The [second proof](../atoms/cat-equalisers/cat.equalisers.unique.proof-terminal.yaml) |
| `S.d69`, `S.n17.3.triangles` | 158 | [The category of forks](../atoms/cat-limits/cat.limits.fork-category.yaml). Why the ends are recorded is said for every diagram in [the category of cones](../atoms/cat-limits/cat.limits.cone-category.yaml) |
| `S.d67*`, `S.n20.2.3-equalizer` | 158, 185 | [Familiar limits](../atoms/cat-limits/cat.limits.familiar.yaml), clause 3 |
| `S.n20.2.1-terminal` | 184–185 | The same theorem, clause 1 |
| `S.n20.3.terminal-summary` | 186 | The same theorem, last paragraph |
| `S.n20.6.1-initial`, `S.n20.6.2-coproduct`, `S.n20.6.3-coequalizer` | 191 | [Familiar colimits](../atoms/cat-limits/cat.limits.familiar-dual.yaml), clauses 1 to 3, with the [proof by duality](../atoms/cat-limits/cat.limits.familiar-dual.proof-by-duality.yaml) |

Where we differ from the book:

* Wedges are cones over two objects without edges. So the category of wedges
  is an instance of the category of cones, and its laws need no new check.
* The book leaves the laws of the category of forks to the reader. We see the
  category as a full subcategory of a slice category.
* For a parallel pair the book shows that the second leg is determined by the
  first. It also has to be shown that it puts no condition on a map between
  cones. We do this in step 4 of the proof.
* The book does not say why it does no harm to leave out the ends of an arrow
  of wedges. The solution of the problem gives a reason.
* We give the common pattern of universal properties a name and a table, and
  no formal definition. The book does not give one here either.

## Small diagrams, and the closure of a diagram

Ticket #510. Cluster [cat-diagram-size](../clusters/cat-diagram-size.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d82` | 189 | [Closure of a diagram](../atoms/cat-diagram-size/cat.diagram-size.closure.yaml), and [the closure is the smallest closed diagram](../atoms/cat-diagram-size/cat.diagram-size.closure-laws.yaml) with the [proof](../atoms/cat-diagram-size/cat.diagram-size.closure-laws.proof.yaml) |
| `S.t87.cone`, `S.t87.limit` | 188–190 | [The same cones and limits](../atoms/cat-diagram-size/cat.diagram-size.same-cones.yaml), clauses 2 and 3, with the [proof](../atoms/cat-diagram-size/cat.diagram-size.same-cones.proof.yaml), and the [problem](../atoms/cat-diagram-size/x.cat.diagram-size.closure.yaml) |
| `S.n20.4.query-a` | 187–188 | The same theorem, and the [problem on five diagrams](../atoms/cat-diagram-size/x.cat.diagram-size.five-queries.yaml) (a) |
| `S.n20.4.query-b`, `S.n20.4.query-d`, `S.n20.4.query-e` | 187–189 | [A diagram that starts at one object](../atoms/cat-diagram-size/cat.diagram-size.first-index.yaml), clauses 3 to 5, with the [proof](../atoms/cat-diagram-size/cat.diagram-size.first-index.proof.yaml), and the problem on five diagrams (b), (d), (e) |
| `S.n20.4.query-c` | 187–188 | [Familiar limits](../atoms/cat-limits/cat.limits.familiar.yaml), clause 2, and the problem on five diagrams (c) |

**An edge case in print, PDF 188–190.** The remark after Definition 82
identifies the closure of a diagram with the smallest subcategory that contains
it, and Theorem 87 is stated for that subcategory. This is right if different
indices carry different objects. The book does not ask for that. Definition 19*
speaks of objects with indices and does not say that they are different. And
§20.2 reads the product of two objects as a limit over the two objects, which
for X × X needs the same object at two indices. Then the theorem can fail. Let X
be a set with two elements. The diagram with X at two indices and no arrows has
the products X × X as limits. The smallest subcategory that contains X has only
one object, and its limits are copies of X. The same happens to cones: two
different legs to X are a cone over the diagram, but a cone over the subcategory
has only one leg to X. The
[refuted claim](../atoms/cat-diagram-size/cat.diagram-size.subcategory.yaml) and
its [witness](../atoms/cat-diagram-size/cat.diagram-size.subcategory.witness.yaml)
say this for limits. We take the closure index by index. Then the theorem holds
for every diagram. If different indices carry different objects, the closure is
the smallest subcategory, as the book says.

Where else we differ from the book:

* The book leaves the part of Theorem 87 on limits to the reader. It needs
  that the diagram and its closure have the same cones, in both directions.
* We prove the theorem for every diagram between the given one and its
  closure, and for colimits.
* The book answers the questions on one object, on one arrow and on a wedge
  one after the other, and calls the last two answers evident. We prove them
  together. The decisive step, which shows that the leg is an isomorphism, is
  the one the book gives for one object.

## Lean certificates

Every proof, solution and witness above has a `lean:` block with its declaration
and scope. Some statements and definitions have a block for their examples or remarks. These examples and remarks have no certificate: the example with six arrows and the one on the vertex in the [cone](../atoms/cat-limits/cat.limits.cone.yaml), the examples in sets and in a partial order in the [limit](../atoms/cat-limits/cat.limits.limit.yaml), the example in the [colimit](../atoms/cat-limits/cat.limits.colimit.yaml), the example in sets in the [category of wedges](../atoms/cat-limits/cat.limits.wedge-category.yaml) and in [copies of a product](../atoms/cat-products/cat.products.copy.yaml), and the examples in the [closure](../atoms/cat-diagram-size/cat.diagram-size.closure.yaml). The files are in `lean/Arche/Lessons/Category/`. The
diagrams, cones and limits are those of `Universal.lean`, and Mathlib's limits are
not used. The [explanation of universal properties](../atoms/cat-limits/cat.limits.universal-property.yaml)
has no certificate of its own. Its table rests on the theorems it cites.

| Ticket | Files |
|---|---|
| #499 | [LimitCones.lean](../../lean/Arche/Lessons/Category/LimitCones.lean) |
| #500 | [FamiliarLimits.lean](../../lean/Arche/Lessons/Category/FamiliarLimits.lean) |
| #510 | [DiagramClosure.lean](../../lean/Arche/Lessons/Category/DiagramClosure.lean) |
