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

## Orders, entailment and algebraic structures

Ticket #486.

* `S.n2.9.examples`, page 39. [Several choices of arrows between the same groups](../atoms/cat-examples/cat.examples.choices-of-groups.yaml), with the [proof](../atoms/cat-examples/cat.examples.choices-of-groups.proof.yaml)
* `S.d16`, page 60. [Preorders and monotone maps](../atoms/cat-examples/cat.examples.monotone-maps.yaml)
* `S.c2`, page 61, and `S.c10`, page 64. [The categories of preorders and of partial orders](../atoms/cat-examples/cat.examples.orders.yaml), with the [proof](../atoms/cat-examples/cat.examples.orders.proof.yaml)
* `S.c8` and `S.c9`, pages 63 and 64. [Rings, Boolean algebras and complete atomic Boolean algebras](../atoms/cat-examples/cat.examples.rings-and-boolean-algebras.yaml), with the [proof](../atoms/cat-examples/cat.examples.rings-and-boolean-algebras.proof.yaml)
* `S.c12`, page 64. [Metric spaces](../atoms/cat-examples/cat.examples.metric-spaces.yaml), with the [proof](../atoms/cat-examples/cat.examples.metric-spaces.proof.yaml)
* `S.c14`, page 64. [Sentences under entailment](../atoms/cat-examples/cat.examples.entailment.yaml), with the [proof](../atoms/cat-examples/cat.examples.entailment.proof.yaml)
* `S.c16` and `S.c17`, page 67. [Finite sets and finite ordinals](../atoms/cat-examples/cat.examples.finite-sets.yaml)
* `S.n5.7.concrete`. [Concrete categories](../atoms/cat-examples/cat.examples.concrete.yaml). The passage is in section 5.6(c), on page 66, and not in section 5.7

Where we differ from the book:

* The book uses "concrete" informally on page 66. Our definition makes the
  underlying sets and the admissible functions part of the data. It is narrower
  in form than Definition 111 of section 28.5, which asks only for a faithful
  functor to the category of sets. Both admit a single preorder once suitable
  underlying sets are chosen. The book makes this point in section 28.5 with
  the sets of smaller elements. We use one set with one element for all objects.
* The book does not say whether a ring homomorphism preserves 1. We say that it
  does, and point to a map that fails only this condition.
* For entailment the book names reflexivity and transitivity as the reason. The
  proof here is the same, through the models of a sentence. That entailment is
  not a partial order is our addition.
