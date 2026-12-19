# Building categories and diagrams: gaps in the index of Smith

The index of Peter Smith's *Introducing Category Theory* (third edition 3.4a,
edition code `S`) lists places in the book whose mathematics the library held
only in part, or not at all. The atoms below close some of them. They are
Archē's own work for the tickets named here, in our own words. Each atom gives
this page as its source. Pages are PDF pages. The printed number is 18 lower.

## Monoids as categories with one object

Ticket #481, units `S.c1`, `S.c3.1`, `S.c3.2`, `S.n5.1.composition-is-data`,
`S.n5.4.one`, `S.n5.4.other-order`, `S.n9.5.group-as-category` and
`S.n9.1.nat-int`.

* [Monoids form a category](../atoms/cat-group/cat.group.monoids.yaml), with its [proof](../atoms/cat-group/cat.group.monoids.proof.yaml), for C1 on page 60
* [Monoids and categories with one object](../atoms/cat-group/cat.group.monoid.yaml), with its [proof](../atoms/cat-group/cat.group.monoid.proof.yaml), for C3, the remark after it and footnote 7 on page 61. The book asks the reader to check the axioms, so a [problem](../atoms/cat-group/x.cat.group.one-object.yaml) sets this
* [Groups and invertible arrows](../atoms/cat-group/cat.group.invertible.yaml), with its [proof](../atoms/cat-group/cat.group.invertible.proof.yaml), for page 98
* [Composition is part of the data](../atoms/cat-group/cat.group.composition-is-data.yaml), with a [witness](../atoms/cat-group/cat.group.composition-is-data.witness.yaml), for remark (ii) on page 57
* [The category with one arrow](../atoms/cat-group/cat.group.one-arrow.yaml), with its [proof](../atoms/cat-group/cat.group.one-arrow.proof.yaml), for C5 on page 62
* [The natural numbers in the integers](../atoms/cat-group/cat.group.nat-int.yaml), with its [proof](../atoms/cat-group/cat.group.nat-int.proof.yaml), for page 93

The book asserts the converse of C3 without an argument, and it names no
example for the remark on page 57. The round trips, the two multiplication
tables and the uniqueness of the functor are ours. For the natural numbers the
book treats −1 first and then goes down step by step. We use the same
cancellation for every −n at once, so no induction is needed.

## Drawings, diagrams and pasting

Ticket #484, units `S.d19`, `S.d20`, `S.d20-star`, `S.n6.2.triangles`,
`S.n6.2.paste-squares`, `S.n6.2.planar` and `S.n6.2.identity-square`.

* [A drawing, and the diagram it shows](../atoms/cat-diagrams/cat.diagrams.drawing.yaml), for Definition 19 on page 71
* [When a drawing commutes](../atoms/cat-diagrams/cat.diagrams.commute.yaml), our convention for loops, round trips and identity arrows
* [What loops and round trips would force](../atoms/cat-diagrams/cat.diagrams.loops.yaml), with its [proof](../atoms/cat-diagrams/cat.diagrams.loops.proof.yaml)
* [Pasting triangles and squares](../atoms/cat-diagrams/cat.diagrams.pasting.yaml), with its [proof](../atoms/cat-diagrams/cat.diagrams.pasting.proof.yaml), for pages 72 and 73
* [Adding one polygon at a time](../atoms/cat-diagrams/cat.diagrams.polygons.yaml), with its [proof](../atoms/cat-diagrams/cat.diagrams.polygons.proof.yaml)
* [The false rule for drawings in the plane](../atoms/cat-diagrams/cat.diagrams.planar.yaml), with a [witness](../atoms/cat-diagrams/cat.diagrams.planar.witness.yaml)

Definition 18 on page 71 allows loops. Definition 20 on page 72 and its
revision 20* on page 74 then compare the path once round a loop with the path
twice round it, and so force every drawn loop to be its own square. The
revision is meant to leave two parallel arrows alone, but an identity loop
drawn at their target still makes them equal. Both definitions also say that a
diagram commutes if it *can* be represented by a commuting drawing. This is too
weak, since every diagram can be drawn with a separate pair of nodes for each
arrow. Our convention compares simple paths between different nodes and speaks
of the drawing only.

On page 73 the book says that in ordinary planar cases the smallest polygons
decide, by induction on their number, and gives no proof. It does not say what
is ordinary. Our theorem names a condition: each polygon is closed by a new
directed route beside a directed path that is already there. These polygons are
the smallest ones if each route is drawn outside the part that is already there
and nothing lies between the two. The witness shows that the plane alone is not
enough. We do not decide which drawings in the
plane can be built in this way.

## Subcategories, products and quotients

Ticket #483, units `S.d21`, `S.n7.1.subcategory-examples`,
`S.n7.1.grp-not-in-set`, `S.d23`, `S.d24.1`, `S.d24.2`, `S.n7.1.htop` and
`S.n7.1.monoid-quotient`.

* [Subcategories](../atoms/cat-build/cat.build.subcategory.yaml), full and wide, for Definition 21 on page 75. They are [categories](../atoms/cat-build/cat.build.subcategory-laws.yaml), with a [proof](../atoms/cat-build/cat.build.subcategory-laws.proof.yaml), and there are [examples](../atoms/cat-build/cat.build.subcategory-examples.yaml)
* [Groups are not their sets of elements](../atoms/cat-build/cat.build.groups-in-sets.yaml), with a [witness](../atoms/cat-build/cat.build.groups-in-sets.witness.yaml), for page 76
* [The product of two categories](../atoms/cat-build/cat.build.product.yaml), with a [proof](../atoms/cat-build/cat.build.product.proof.yaml), for Definition 23 on pages 76–77
* [Congruences](../atoms/cat-build/cat.build.congruence.yaml) and the [quotient category](../atoms/cat-build/cat.build.quotient.yaml), with a [proof](../atoms/cat-build/cat.build.quotient.proof.yaml), for Definition 24 on page 77
* [The homotopy category](../atoms/cat-build/cat.build.homotopy.yaml), with a [proof](../atoms/cat-build/cat.build.homotopy.proof.yaml), for page 77
* [Two ways to the quotient of a monoid](../atoms/cat-build/cat.build.monoid-quotient.yaml), with a [proof](../atoms/cat-build/cat.build.monoid-quotient.proof.yaml), and the [problem](../atoms/cat-build/x.cat.build.monoid-quotient.yaml) for the challenge on page 77

Definition 24 assigns a source and a target to each class, but it does not say
how classes are composed or what the identities are. Our statement gives both
rules and shows that they do not depend on the chosen arrows. The checks that
the book calls trivial or immediate are written out. On page 76 the book codes
a group as a triple and observes that a homomorphism is no function between the
triples. We add two groups on one set, which answers the reader who would
rather take a group as its set of elements.

## Epimorphisms of groups

Ticket #480, units `S.n2.6.group-epis` and `S.n8.1.grp-epis`.

* [Epic homomorphisms of groups are surjective](../atoms/cat-group/cat.group.epis.yaml), with its [proof](../atoms/cat-group/cat.group.epis.proof.yaml), for pages 34 and 86

The book states the theorem twice and refers to another text for a proof. Its
footnote on page 86 says why the proof for sets cannot be reused: the two test
functions have to be homomorphisms. Our proof is a known argument, with the
cosets of the image and one further point. It works for all groups at once.
The remark that the two functions used for sets are homomorphisms only if the
image has index two is ours.

## Lean certificates

Every proof, solution and witness written for this page has a `lean:` block with
its declaration and scope. The files are in `lean/Arche/Lessons/Category/`.

| Ticket | Files |
| --- | --- |
| #480 | [GroupEpis.lean](../../lean/Arche/Lessons/Category/GroupEpis.lean) |
| #481 | [OneObjectMonoids.lean](../../lean/Arche/Lessons/Category/OneObjectMonoids.lean) |
| #483 | [BuildCategories.lean](../../lean/Arche/Lessons/Category/BuildCategories.lean) |
| #484 | [CommutingDrawings.lean](../../lean/Arche/Lessons/Category/CommutingDrawings.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.
