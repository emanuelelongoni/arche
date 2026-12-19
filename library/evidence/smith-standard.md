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
| `S.n10.1.preorder`, `S.n10.3.no-elements`, `S.n10.1.prop` | 100, 103, 101 | [Least and greatest objects](../atoms/cat-ends-examples/cat.ends-examples.preorder.yaml), clauses 1 and 4, clause 2, and clause 5, with the [proof](../atoms/cat-ends-examples/cat.ends-examples.preorder.proof.yaml) |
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
  an initial object.
* The book says that contradictions are initial and tautologies terminal in the
  category of sentences. We add that there are no others if the language has
  negation.
