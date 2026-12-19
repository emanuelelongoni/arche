# Initial and terminal objects and equalisers in particular categories, for Smith, Introducing Category Theory

The atoms below close places in Chapters 10 and 17 of Peter Smith,
*Introducing Category Theory*, third edition 3.4a (edition code `S`). Pages
are PDF pages. The printed numbers are 18 lower. The atoms were written for
the tickets named here, in our own words. Each one gives this page as its
source.

## Initial and terminal objects in the standard categories

Ticket #492. Cluster [cat-ends-examples](../clusters/cat-ends-examples.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.n10.1.pos`, `S.n10.1.m2`, `S.n10.1.top` | 100, 101, 101 | [Ordered sets, spaces and sets with an idempotent](../atoms/cat-ends-examples/cat.ends-examples.structured-sets.yaml) and the [proof](../atoms/cat-ends-examples/cat.ends-examples.structured-sets.proof.yaml) |
| `S.n10.1.preorder`, `S.n10.3.no-elements` | 100, 103 | [Least and greatest objects](../atoms/cat-ends-examples/cat.ends-examples.preorder.yaml), clauses 1 and 4, and clause 2, with the [proof](../atoms/cat-ends-examples/cat.ends-examples.preorder.proof.yaml) |
| `S.n10.1.prop` | 101 | [Contradictions and tautologies](../atoms/cat-ends-examples/cat.ends-examples.sentences.yaml) and the [proof](../atoms/cat-ends-examples/cat.ends-examples.sentences.proof.yaml) |
| `S.n10.1.pointed-sets`, `S.n10.1.rel`, `S.n10.1.pfn` | 100, 101, 101 | [Three categories with a null object](../atoms/cat-ends-examples/cat.ends-examples.null-objects.yaml), clauses 1, 2 and 3, with the [proof](../atoms/cat-ends-examples/cat.ends-examples.null-objects.proof.yaml) |
| `S.n10.1.grp` | 101 | [The one-element groups](../atoms/cat-terminal/cat.terminal.trivial-group.yaml), written with ticket #491 |
| `S.n10.1.ring`, `S.n10.1.bool` | 101 | [Rings and Boolean algebras](../atoms/cat-ends-examples/cat.ends-examples.algebras.yaml), clauses 1 and 2, and clauses 3 and 4, with the [proof](../atoms/cat-ends-examples/cat.ends-examples.algebras.proof.yaml) |
| `S.n10.1.arrow-category-initial` | 101 | [The ends of an arrow category](../atoms/cat-ends-examples/cat.ends-examples.arrow-category.yaml) and the [proof](../atoms/cat-ends-examples/cat.ends-examples.arrow-category.proof.yaml) |
| `S.n10.1.graph` | 102 | [The ends of the category of graphs](../atoms/cat-ends-examples/cat.ends-examples.graph.yaml) and the [proof](../atoms/cat-ends-examples/cat.ends-examples.graph.proof.yaml) |

One [problem in three parts](../atoms/cat-ends-examples/x.cat.ends-examples.three-categories.yaml)
sets the questions of the book on the arrow category of sets, on rings and on
graphs.

Where our argument differs from the book:

* The book names an initial and a terminal object in most of these categories,
  and does not always say whether there are others. We find all of them.
* For relations the book compares two sets with members. We also use the
  simplest case, an object with two different arrows to itself. The same test
  settles partial functions and pointed sets.
* For the arrow category the book treats sets. We treat every category. The
  initial object, which the book leaves as a question, is the identity arrow of
  an initial object. We also show that the two ends of any initial arrow are
  initial.
* The book says that contradictions are initial and tautologies terminal in the
  category of sentences. We add that there are no others if the language has
  negation.

## Equalisers of monoids, groups, spaces and sets with an idempotent

Ticket #503. Cluster [cat-equaliser-examples](../clusters/cat-equaliser-examples.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.n17.2.mon` | 155–156 | [Equalisers of monoids and of groups](../atoms/cat-equaliser-examples/cat.equaliser-examples.monoids.yaml), clauses 1 and 2, with the [proof](../atoms/cat-equaliser-examples/cat.equaliser-examples.monoids.proof.yaml) |
| `S.n17.2.separation` | 156 | [A category of monoids without some equalisers](../atoms/cat-equaliser-examples/cat.equaliser-examples.separation.yaml) |
| `S.n17.2.top` | 156 | [Equalisers of spaces](../atoms/cat-equaliser-examples/cat.equaliser-examples.spaces.yaml) and the [proof](../atoms/cat-equaliser-examples/cat.equaliser-examples.spaces.proof.yaml) |
| `S.n17.2.grp-kernel` | 156–157 | [The kernel described by arrows](../atoms/cat-equaliser-examples/cat.equaliser-examples.kernel.yaml) with the [proof](../atoms/cat-equaliser-examples/cat.equaliser-examples.kernel.proof.yaml), and the [definition in any category with a null object](../atoms/cat-equaliser-examples/cat.equaliser-examples.arrow-kernel.yaml) |
| `S.t71` | 159, 161–162 | [Equalisers of sets with an idempotent](../atoms/cat-equaliser-examples/cat.equaliser-examples.idempotents.yaml) and the [proof](../atoms/cat-equaliser-examples/cat.equaliser-examples.idempotents.proof.yaml), and the [problem](../atoms/cat-equaliser-examples/x.cat.equaliser-examples.three-categories.yaml), part (a) |
| `S.n17.4.bonus-arrow`, `S.n17.4.bonus-slice` | 159 | [Arrow categories and slices](../atoms/cat-equaliser-examples/cat.equaliser-examples.arrows-and-slices.yaml) with the [proof](../atoms/cat-equaliser-examples/cat.equaliser-examples.arrows-and-slices.proof.yaml), and the [problem](../atoms/cat-equaliser-examples/x.cat.equaliser-examples.three-categories.yaml) for sets, parts (b) and (c) |

Where our argument differs from the book:

* The book says that a category of monoids taken by itself would need an axiom
  for equalisers, and gives no example. Our example of a category of monoids
  without some equalisers shows that such an axiom does not follow
  from the laws of a category.
* For spaces the book names the equaliser without an argument. We prove it, and
  say what goes wrong with a finer topology.
* For the kernel the book shows that the inclusion is an equaliser. We also
  find all the others, the injective homomorphisms onto the kernel. The book
  suggests a definition of kernels of groups by arrows. We give it for every
  category with a null object.
* For the arrow category and the slices the book sets the task for sets and
  gives no answer. The problem sets the same task. The theorem treats every
  category.
* For sets with an idempotent the book says that the idempotent must map the
  agreement set into itself if its cube of maps is to commute (PDF 161). This is right, because the faces of the cube on the right say that both maps commute with the idempotents. The book does not write out the equations. Step 1 of our proof does, for every element of the set.

## Lean certificates

Every proof, solution and witness written for this page has a `lean:` block with
its declaration and scope. The files are in `lean/Arche/Lessons/Category/`.

| Ticket | Files |
| --- | --- |
| #492 | [EndsExamples.lean](../../lean/Arche/Lessons/Category/EndsExamples.lean) |
| #503 | [EqualiserExamples.lean](../../lean/Arche/Lessons/Category/EqualiserExamples.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.
