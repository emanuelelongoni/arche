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
