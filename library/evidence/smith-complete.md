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
* PDF 209 says that the proof of Theorem 98 works equally well if it starts
  from the product of all three objects of the corner. With the two arrows of
  that proof it does not. The third coordinate stays free, and the
  equaliser can be too large. It has to be equated with the common value as
  well, as in Theorem 99*.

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
* In the book a ring has an identity element and homomorphisms preserve it. We
  use the same convention, and say that commutative rings are included.
* The book calls it evident that the finite sets are not complete. We prove
  that a countable family of two-element sets has no product among them.
* The book says that a partial order may lack products. We say exactly when a
  partial order is finitely complete and when it is complete.
