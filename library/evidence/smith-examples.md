# Examples of categories, and collections that form no set

These atoms close units of the first five chapters of Peter Smith, *Introducing
Category Theory* (third edition 3.4a, edition code `S`). They were written for
the tickets named here, in our own words. Each atom gives this page as its
source. PDF page numbers are used, and the printed number is 18 lower.

The book says for most of its examples that they are categories, and leaves the
check to the reader or calls it evident. The checks here are ours, and so are
the numerical examples.

## Partial functions, relations, matrices, graphs and sets with an action

Ticket #487.

* `S.c18`, page 67. [Partial functions](../atoms/cat-examples/cat.examples.partial-functions.yaml), with the [proof](../atoms/cat-examples/cat.examples.partial-functions.proof.yaml) of associativity that the book asks for
* `S.c19`, page 67. [Pointed sets](../atoms/cat-examples/cat.examples.pointed-sets.yaml)
* `S.c20`, page 67. [Sets with a self-map](../atoms/cat-graphs/cat.graphs.self-map.yaml)
* `S.c21`, page 68. [Sets with an action of a monoid](../atoms/cat-graphs/cat.graphs.monoid-action.yaml)
* `S.c22`, page 68. [Sets with an idempotent](../atoms/cat-graphs/cat.graphs.idempotent-set.yaml), and the [comparison](../atoms/cat-graphs/cat.graphs.idempotent-actions.yaml) with actions of the two-element monoid, with its [proof](../atoms/cat-graphs/cat.graphs.idempotent-actions.proof.yaml)
* `S.c23`, page 68. [Relations between different sets](../atoms/cat-examples/cat.examples.relations.yaml), with the [proof](../atoms/cat-examples/cat.examples.relations.proof.yaml)
* `S.c24`, page 68. [Rectangular matrices](../atoms/cat-examples/cat.examples.matrices.yaml), with the [proof](../atoms/cat-examples/cat.examples.matrices.proof.yaml)
* `S.c25`, page 69. [Directed multigraphs](../atoms/cat-graphs/cat.graphs.multigraph.yaml) and [their category](../atoms/cat-graphs/cat.graphs.category.yaml), with the [proof](../atoms/cat-graphs/cat.graphs.category.proof.yaml)
* `S.n5.7.category-as-graph`, pages 69 and 70. [The graph of a category](../atoms/cat-graphs/cat.graphs.underlying.yaml), with the [proof](../atoms/cat-graphs/cat.graphs.underlying.proof.yaml)
* The checks left to the reader for partial functions and for sets with a self-map, and the one called easy for relations, are set as one [problem](../atoms/cat-examples/x.cat.examples.composition.yaml) with a [solution](../atoms/cat-examples/x.cat.examples.composition.solution.yaml)

Most of these categories are sets with structure. [Two checks suffice](../atoms/cat-examples/cat.examples.concrete-laws.yaml)
says once that only identities and composites need attention, and
[maps that preserve operations](../atoms/cat-examples/cat.examples.operations.yaml) does both checks
for pointed sets, self-maps and actions together. Both are ours.

Where we differ from the book:

* Matrices have entries in any commutative ring. The book takes real numbers.
  It also says only that composition is matrix multiplication. We define the
  product as the matrix of the composite map, so associativity costs nothing.
* For `S.c22` the book reads an action of the two-element monoid as an idempotent
  function. We prove that the two passages, on objects and on arrows, are
  inverse to each other.
* For `S.n5.7.category-as-graph` the book says that the graph of a category is
  one on which a suitable composition can be defined. That the graph does not
  settle the composition or the identities is shown here by two loops at one
  vertex. This example is ours.
