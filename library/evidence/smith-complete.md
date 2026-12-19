# Complete and cocomplete categories in Smith, Introducing Category Theory

The atoms below close places in Chapter 22 of Peter Smith, *Introducing
Category Theory*, third edition 3.4a (edition code `S`). Pages are PDF pages.
The printed numbers are 18 lower. The atoms were written for the tickets named
here, in our own words. Each one gives this page as its source.

## Limits from products and equalisers

Ticket #514. Cluster [cat-complete](../clusters/cat-complete.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d87` | 206 | [Finite limits, and properly Cartesian closed categories](../atoms/cat-complete/cat.complete.finitely-complete.yaml) |
| `S.d88`, `S.d89` | 214 | [Small diagrams and complete categories](../atoms/cat-complete/cat.complete.complete.yaml) |
| `S.t99*` | 211–212 | [A limit is an equaliser between two products](../atoms/cat-complete/cat.complete.equaliser-of-products.yaml) with the [proof](../atoms/cat-complete/cat.complete.equaliser-of-products.proof.yaml) |
| `S.t99`, `S.t101` | 207, 210–212 | [All finite limits from a few](../atoms/cat-complete/cat.complete.finite-limits.yaml), clauses 2 and 3, with the [proof](../atoms/cat-complete/cat.complete.finite-limits.proof.yaml) |
| `S.t103` | 214 | [All small limits from products and equalisers](../atoms/cat-complete/cat.complete.small-limits.yaml) with the [proof](../atoms/cat-complete/cat.complete.small-limits.proof.yaml) |
| `S.n22.2.ternary` | 209 | [A pullback from the product of all three objects](../atoms/cat-complete/cat.complete.corner-of-three.yaml) with the [proof](../atoms/cat-complete/cat.complete.corner-of-three.proof.yaml). The shortcut is [refuted](../atoms/cat-complete/cat.complete.free-coordinate.yaml) by a [witness](../atoms/cat-complete/cat.complete.free-coordinate.witness.yaml) |

Where we differ from the book:

* We prove the construction once, for a diagram of any size for which the two
  products exist. The finite case and the small case are then instances. The
  book proves the finite case and says that the proof extends.
* We use the indices of Theorem 99*. Our edges have indices as ends, so an
  object that occurs twice in a diagram causes no doubt.
* We state the results as equivalences. The book gives the direction that
  builds limits. The other one says that products, equalisers and pullbacks
  are limits themselves.
* We prove first that an arrow into the product of the objects equalises the
  two arrows exactly when its legs form a cone. The book uses this fact in both
  directions, at two places of its proof.

**Faults in print.**

* PDF 211, stage (iii) of the sketch, writes p with the index of the arrow
  where the index of the target of the arrow is meant. Theorem 99* on the same
  page has the right indices.
* PDF 209 remarks, after the proof of Theorem 98, that the argument works
  equally well from the product of all three objects of the corner, with the
  third object carried along. The remark names no other arrows and no further
  condition. With the two arrows of that proof it fails at the step of
  uniqueness: the third coordinate stays free, and the equaliser can be too
  large. The remark is true if the third coordinate is equated with the common
  value as well, as in Theorem 99\*.

## Which categories are complete

Ticket #515. Cluster [cat-complete](../clusters/cat-complete.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t102`, `S.t104` | 207, 214 | [Six complete categories](../atoms/cat-complete/cat.complete.standard.yaml) with the [proof](../atoms/cat-complete/cat.complete.standard.proof.yaml), for sets, monoids, groups, abelian groups, rings and spaces. For finite sets, clause 1 of the theorem in the next line |
| `S.n22.5.finset` | 214 | [Finite sets are finitely complete and not complete](../atoms/cat-complete/cat.complete.finite-sets.yaml) with the [proof](../atoms/cat-complete/cat.complete.finite-sets.proof.yaml) |
| `S.n22.1.incomplete` | 207 | [Completeness of a partial order](../atoms/cat-complete/cat.complete.poset.yaml) with the [proof](../atoms/cat-complete/cat.complete.poset.proof.yaml) and three examples |

The products of monoids and of abelian groups, and the equalisers of abelian
groups and of rings, were not held before. They are in
[one theorem](../atoms/cat-complete/cat.complete.algebras.yaml) with its
[proof](../atoms/cat-complete/cat.complete.algebras.proof.yaml). The table in the
theorem on six categories names the source of every other product and
equaliser. The product topology is the one of
[rings and spaces](../atoms/cat-families/cat.families.rings-and-spaces.yaml),
where the coordinate test for continuity is quoted.

Where we differ from the book:

* The book draws both theorems at once from the ingredients. We name the
  ingredient for each category, and give one formula for the limit.
* Our rings have an identity element, and homomorphisms preserve it. This fits
  the book, where the ring of integers is initial (PDF 101). We say that the
  theorem holds for commutative rings as well.
* The book calls it evident that the finite sets are not complete. We prove
  that a countable family of two-element sets has no product among them.
* The book says that a partial order may lack products. We say exactly when a
  partial order is finitely complete and when it is complete.

## Colimits from coproducts and coequalisers

Ticket #516. Cluster [cat-cocomplete](../clusters/cat-cocomplete.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d90` | 214 | [Finitely cocomplete and cocomplete categories](../atoms/cat-cocomplete/cat.cocomplete.cocomplete.yaml). Colimits of diagrams of any shape are in [cocone and colimit](../atoms/cat-limits/cat.limits.colimit.yaml) |
| `S.t105` | 215 | [Colimits from coproducts and coequalisers](../atoms/cat-cocomplete/cat.cocomplete.few-colimits.yaml), clauses 2 and 3, with the [proof by duality](../atoms/cat-cocomplete/cat.cocomplete.few-colimits.proof-by-duality.yaml) |
| `S.t106` | 215 | [Six cocomplete categories](../atoms/cat-cocomplete/cat.cocomplete.standard.yaml) with the [proof](../atoms/cat-cocomplete/cat.cocomplete.standard.proof.yaml) |
| `S.n22.6.poset` | 215 | The claim that finite limits bring finite colimits is [refuted](../atoms/cat-cocomplete/cat.cocomplete.from-limits.yaml) by a [witness](../atoms/cat-cocomplete/cat.cocomplete.from-limits.witness.yaml) with three partial orders. The finite limits come from [completeness of a partial order](../atoms/cat-complete/cat.complete.poset.yaml) |

Coproducts and coequalisers that were not held before:

* [coproducts of families of sets and of spaces](../atoms/cat-cocomplete/cat.cocomplete.disjoint-unions.yaml), with the [proof](../atoms/cat-cocomplete/cat.cocomplete.disjoint-unions.proof.yaml);
* [both for monoids](../atoms/cat-cocomplete/cat.cocomplete.monoids.yaml), with the [proof](../atoms/cat-cocomplete/cat.cocomplete.monoids.proof.yaml);
* [both for rings](../atoms/cat-cocomplete/cat.cocomplete.rings.yaml), commutative or not, with the [proof](../atoms/cat-cocomplete/cat.cocomplete.rings.proof.yaml), and for this the [free ring on a set](../atoms/cat-cocomplete/cat.cocomplete.free-ring.yaml), with the [proof](../atoms/cat-cocomplete/cat.cocomplete.free-ring.proof.yaml);
* [coequalisers of abelian groups](../atoms/cat-cocomplete/cat.cocomplete.abelian.yaml), with the [proof](../atoms/cat-cocomplete/cat.cocomplete.abelian.proof.yaml).

Where we differ from the book:

* The book states Theorem 105 as the dual of earlier results. We write out the
  dual construction. The products of the targets become coproducts of the
  sources.
* The book states Theorem 106 without a proof. We prove it. For monoids, groups and
  rings we build coproducts from words and divide by the relations of the given
  structures.
* The book does not say whether its rings are commutative. We treat both cases,
  and show that the two coproducts can differ.
* The book describes the kind of partial order that has finite limits and may
  lack finite colimits, and gives no particular one. We give one without an
  initial object and one without a coproduct.
* The book also says that a complete category need not be cocomplete. A partial order whose elements form a set cannot show this,
  because it is a complete lattice if it is complete. Our third example is the
  reversed order on all ordinals of the universe.

## Lean certificates

Every proof and every witness above has a `lean:` block with its declaration and
scope. Some statements and definitions have a block for their examples or
remarks. Two remarks have no certificate: the one on
families with at most countably many members in
[small limits](../atoms/cat-complete/cat.complete.small-limits.yaml), and the one on
reduced words in the proof that
[groups are cocomplete](../atoms/cat-cocomplete/cat.cocomplete.standard.proof.yaml).

The diagrams, limits and colimits are those of `Universal.lean`. Mathlib's limits
and colimits, generated congruences, free products, free algebras and ring
quotients by relations are not used.

The coproduct of groups is built, in the prose and in Lean, as the coproduct of
the groups as monoids. Every class of words has an inverse, so it is a group. It
is the free product, described by classes of words and not by reduced words. The
theorem on reduced words is named as another view and is not used.

Where a product or a coproduct is stated in a category of all structures of one
universe, the index set is taken from the same universe. The theorems on the six
categories then cover every index set that is in bijection with one of it.

The facts on ordinals in the third example of the
[witness](../atoms/cat-cocomplete/cat.cocomplete.from-limits.witness.yaml) are quoted there, from the Stacks project.
In Lean they are theorems of Mathlib.

| Ticket | Files |
|---|---|
| #514 | [FiniteLimits.lean](../../lean/Arche/Lessons/Category/FiniteLimits.lean) |
| #515 | [CompleteCategories.lean](../../lean/Arche/Lessons/Category/CompleteCategories.lean) |
| #516 | [Cocomplete.lean](../../lean/Arche/Lessons/Category/Cocomplete.lean), [MonoidColimits.lean](../../lean/Arche/Lessons/Category/MonoidColimits.lean), [FreeRings.lean](../../lean/Arche/Lessons/Category/FreeRings.lean), [CocompleteCategories.lean](../../lean/Arche/Lessons/Category/CocompleteCategories.lean) |
