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

## Collections that are too large to be sets

Ticket #489.

* `S.n2.9.mega-category`, page 39. The question is set as a [problem](../atoms/cat-size/x.cat.size.all-groups.yaml) with a [solution](../atoms/cat-size/x.cat.size.all-groups.solution.yaml)
* `S.n3.2.russell`, page 42. [Some sets do not form a set](../atoms/cat-size/cat.size.russell.yaml), with the [proof](../atoms/cat-size/cat.size.russell.proof.yaml)
* `S.n4.1.arena`, pages 44 to 47. [What group theory takes for granted](../atoms/cat-size/cat.size.toolkit.yaml)
* `S.n4.2.big-functions`, pages 48 and 50. [Functions and relations too big to have a graph](../atoms/cat-size/cat.size.no-graph.yaml), with the [proof](../atoms/cat-size/cat.size.no-graph.proof.yaml)
* `S.n4.2.arbitrary-coding`, pages 48 to 50. [One function, many codes](../atoms/cat-size/cat.size.graph-codes.yaml), with the [proof](../atoms/cat-size/cat.size.graph-codes.proof.yaml), and [the argument that a graph represents a function](../atoms/cat-size/cat.size.graph-represents.yaml)
* `S.n5.3.choice-groups`, page 59. [A monoid structure on every non-empty set](../atoms/foundations/grp.foundations.every-nonempty-set-a-monoid.yaml), with the [proof](../atoms/foundations/grp.foundations.every-nonempty-set-a-monoid.proof-first-factor-that-counts.yaml). The claim about groups was already held as [a theorem](../atoms/order/grp.order.every-set-a-group.yaml). Its two proofs are outlines. They quote three facts of set theory that the library has not proved: the Schröder–Bernstein theorem, Hartogs' lemma, and that $X \times X$ is in bijection with $X$ for every infinite $X$. The sources are given below
* `S.n5.6.other-universe`, page 66. [Does the category of sets need set theory?](../atoms/cat-size/cat.size.other-settings.yaml)

Where we differ from the book:

* Russell's paradox is recalled in the book without an argument. The book adds
  that the sets, the ordinals and the singletons form no set either. The first
  and the last are parts of our theorem. The ordinals are in part 3 of the
  theorem on functions and relations too big to have a graph.
* The book says that the pairs of a set and its singleton are as many as all the
  sets, and so too many. We do not compare sizes. The union of the union of a
  set of such pairs would contain every set.
* The arguments that a function is not a set are the book's. The example of one
  set that is the code of two functions is ours.
* For the monoid the book chooses two elements, an identity and an absorbing
  element, and treats a set with one element apart. Our product keeps the first
  factor that is not the identity. It needs one chosen element, and a set
  with one element needs no separate treatment.

In print, page 59, note 6: the claim that making every set-sized collection a
group is equivalent to the axiom of choice must leave out the empty set. The
empty set carries no group structure, since a group has an identity element.
The sentence before it, on monoids, does say non-empty.

Sources for the claim about groups. The book gives no argument for it. We read
these two, which are open, and we describe them in our own words.

* A. Hajnal and A. Kertész, [*Some new algebraic equivalents of the Axiom of
  Choice*](https://publi.math.unideb.hu/paper/3243), Publ. Math. Debrecen 19 (1972),
  339–340. The theorem on page 339 says, in ZF, that choice is equivalent to the
  claim that every non-empty set carries an operation with cancellation. Item (e)
  of the corollary on page 340 is the claim about groups. Hartogs' lemma is proved
  on page 339. From group structures to choice their argument is the one in our
  outline. From choice to group structures they quote the upward
  Löwenheim–Skolem theorem, and our outline uses finite subsets instead.
* T. Banakh, [*Classical Set Theory: Theory of Sets and Classes*](https://arxiv.org/abs/2006.01613),
  arXiv:2006.01613, version 6. It proves the three facts that our outlines quote:
  the Schröder–Bernstein theorem (Theorem 42.6, page 100), Hartogs' lemma
  (Theorem 26.9, page 49), and, under choice, the bijection between $X \times X$
  and $X$ for infinite $X$ (Theorem 45.10, (4) ⇒ (3), pages 109 and 110, which
  rests on Theorem 45.5). It works in a set theory with classes.

## Lean certificates

Every proof and solution listed above has a Lean certificate, and its scope says
which steps are covered. They are in `lean/Arche/Lessons/Category/`, in the files
`ConcreteCategories`, `ComposedArrows`, `SetsWithAction`, `MultigraphCategory`,
`StructuredCategories` and `SizeOfCategories`, and in
`lean/Arche/Lessons/Foundations/NonemptySetMonoid.lean`. The outlines for groups
have none.

For ticket #489 the sets are those of `ZFSet`, a model of set theory inside Lean.
So membership, pairs, unions and power sets are those of the text. Lean's types
would not do, because one type cannot be an element of another. The certificates
say that a statement holds in this model, for each universe of Lean. They do not
formalise a derivation from the axioms. Part 1 of the theorem on Russell's
paradox is certified for every relation on every type.
