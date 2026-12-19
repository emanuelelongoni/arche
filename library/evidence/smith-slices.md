# Slices, the opposite of sets, and products in particular categories

These atoms close units of Chapters 7, 12 and 14 of Peter Smith, *Introducing
Category Theory* (third edition 3.4a, edition code `S`). They were written for
the tickets named here, in our own words. Each atom gives this page as its
source. Pages are PDF pages. The printed number is 18 lower.

## Slices, coslices and arrow categories

Ticket #485. Cluster [cat-slices](../clusters/cat-slices.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d27.provisional`, `S.n7.3.snag` | 81–82 | [The first attempt, with bare arrows](../atoms/cat-slices/cat.slices.bare-triangles.yaml) and the [witness](../atoms/cat-slices/cat.slices.bare-triangles.witness.yaml), and part (d) of the [problem](../atoms/cat-slices/x.cat.slices.composites.yaml) |
| `S.n7.3.adjust`, `S.n7.3.coslice` | 82 | [Slices and coslices are categories](../atoms/cat-slices/cat.slices.slice-laws.yaml), the [proof](../atoms/cat-slices/cat.slices.slice-laws.proof.yaml), and parts (a) and (b) of the [problem](../atoms/cat-slices/x.cat.slices.composites.yaml) |
| `S.n7.3.coloured` | 80 | [Coloured sets](../atoms/cat-slices/cat.slices.coloured.yaml) |
| `S.n7.3.pointed` | 80 | [Pointed sets and pointed spaces](../atoms/cat-slices/cat.slices.pointed.yaml) and the [proof](../atoms/cat-slices/cat.slices.pointed.proof.yaml) |
| `S.d28` | 82–83 | [The arrow category](../atoms/cat-slices/cat.slices.arrow-category.yaml) |
| `S.n7.4.composition` | 83 | [Commuting squares compose](../atoms/cat-slices/cat.slices.arrow-laws.yaml), the [proof](../atoms/cat-slices/cat.slices.arrow-laws.proof.yaml), and part (c) of the problem |
| `S.n7.4.variable-sets` | 83 | [A set at two stages](../atoms/cat-slices/cat.slices.two-stages.yaml) |

Where our argument differs from the book:

* The book rejects bare arrows because two objects would share an identity
  arrow. We give the same argument with two colours, and add that every bare
  arrow into B has as many targets as there are arrows from B to the base.
* The book changes what an arrow of the slice is, and asks the reader to adjust
  the identities and composites. It leaves the coslice as an exercise. Both are
  written out, with the sense in which each is the dual of the other.
* Definition 28 asks in passing how squares compose. The problem sets this as a
  question. The book does not mention that a bare pair of arrows has the same
  defect as a bare triangle. We do.
* The coloured sets and the two-stage sets are worked out with our own numbers.

## The opposite of the category of sets

Ticket #490, unit `S.n7.2.set-op`, page 78. The atoms are in the cluster
[cat-examples](../clusters/cat-examples.json), next to the definition of the
category of complete atomic Boolean algebras.

* [The opposite of the category of sets](../atoms/cat-examples/cat.examples.opposite-of-sets.yaml), with its [proof](../atoms/cat-examples/cat.examples.opposite-of-sets.proof.yaml)
* [Functions and complete homomorphisms between power sets](../atoms/cat-examples/cat.examples.preimages.yaml), with its [proof](../atoms/cat-examples/cat.examples.preimages.proof.yaml)
* [Every complete atomic Boolean algebra is a power set](../atoms/cat-examples/cat.examples.atoms.yaml), with its [proof](../atoms/cat-examples/cat.examples.atoms.proof.yaml)

The book states the two facts about power sets in a footnote, without proof,
and says that a function induces a homomorphism. It leaves out that every
complete homomorphism arises in this way, which is needed for the comparison.
We prove all of it. The book announces that the two categories are equivalent
in a sense explained later. We do not use that word. We say what is matched
with what.

## Products and coproducts in particular categories

Ticket #498. Cluster [cat-product-examples](../clusters/cat-product-examples.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.n12.2.pos` | 117–118 | [Products of ordered sets](../atoms/cat-product-examples/cat.product-examples.ordered-sets.yaml) and the [proof](../atoms/cat-product-examples/cat.product-examples.ordered-sets.proof.yaml) |
| `S.n12.2.prop`, `S.n12.7.prop` | 118–119, 127 | [Conjunction and disjunction](../atoms/cat-product-examples/cat.product-examples.entailment.yaml) and the [proof](../atoms/cat-product-examples/cat.product-examples.entailment.proof.yaml) |
| `S.n12.2.slice` | 119 | [Products in a slice are pullbacks](../atoms/cat-product-examples/cat.product-examples.slice.yaml) and the [proof](../atoms/cat-product-examples/cat.product-examples.slice.proof.yaml) |
| `S.n12.2.two-set` | 119 | [Two categories without all products](../atoms/cat-product-examples/cat.product-examples.missing.yaml), second half |
| `S.n12.2.preorder`, `S.n12.7.preorder` | 119–120, 127 | [Products and coproducts in a preorder](../atoms/cat-product-examples/cat.product-examples.preorder.yaml), the [proof](../atoms/cat-product-examples/cat.product-examples.preorder.proof.yaml), and the first half of the atom on missing products |
| `S.n12.4.swap-on-square` | 122 | [The swap on a square](../atoms/cat-product-examples/cat.product-examples.swap.yaml) and the [proof](../atoms/cat-product-examples/cat.product-examples.swap.proof.yaml) |
| `S.n12.7.injections` | 126 | [The claim that injections are injective](../atoms/cat-product-examples/cat.product-examples.injections.yaml) and the [witness](../atoms/cat-product-examples/cat.product-examples.injections.witness.yaml) |
| `S.n12.7.set` | 126 | [The coproduct of two sets](../atoms/cat-product-examples/cat.product-examples.disjoint-union.yaml) and the [proof](../atoms/cat-product-examples/cat.product-examples.disjoint-union.proof.yaml) |
| `S.n12.7.finord` | 126–127 | [Addition and multiplication](../atoms/cat-product-examples/cat.product-examples.finite-ordinals.yaml) and the [proof](../atoms/cat-product-examples/cat.product-examples.finite-ordinals.proof.yaml) |
| `S.t59.1` | 141 | [Products of graphs](../atoms/cat-product-examples/cat.product-examples.graphs.yaml) and the [proof](../atoms/cat-product-examples/cat.product-examples.graphs.proof.yaml) |
| `S.t59.2` | 141–142 | [Products of sets with an idempotent](../atoms/cat-product-examples/cat.product-examples.idempotents.yaml) and the [proof](../atoms/cat-product-examples/cat.product-examples.idempotents.proof.yaml) |

One [problem](../atoms/cat-product-examples/x.cat.product-examples.two-categories.yaml)
sets the two-part challenge of §14.6.

Where our argument differs from the book:

* **A fault in print, PDF 122.** The book names the identity and the swap on
  X × X as two isomorphisms, without a condition on the set X. They are equal
  if X has at most one member. Our statement gives the exact condition, in any category.
* For sets with at most two members the book says that a product of two
  two-member sets needs four members. This has to be shown for every object of
  that category, not only for the set of pairs. We count the arrows from
  a one-element set.
* For preorders the book says that some pairs have no greatest lower bound and
  gives no example. We give one with two lower bounds and no greatest one.
* The book warns that injections need not be injective and gives no example.
  Ours are the rings of integers modulo 2 and modulo 3.
* For the slice the book treats sets only. We prove that a product in any slice
  is a pullback, and take the case of sets from the atom on pullbacks.
* For finite ordinals the book makes a remark. We give the arrows, and show by
  counting arrows that no other number is a coproduct or a product.
* For graphs the book calls the last check routine. It is written out. For sets
  with an idempotent the proof follows the book.

The examples on groups and spaces in §12.2 and §12.7 have atoms elsewhere, and
are not part of this ticket.

## Lean certificates

Every proof, solution and witness written for this page has a `lean:` block with
its declaration and scope. The files are in `lean/Arche/Lessons/Category/`.

| Ticket | Files |
| --- | --- |
| #485 | [SliceCategories.lean](../../lean/Arche/Lessons/Category/SliceCategories.lean) |
| #490 | [OppositeOfSets.lean](../../lean/Arche/Lessons/Category/OppositeOfSets.lean) |
| #498 | [ProductExamples.lean](../../lean/Arche/Lessons/Category/ProductExamples.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.
