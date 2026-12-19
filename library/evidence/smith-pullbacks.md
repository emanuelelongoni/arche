# Pullbacks and pushouts in Smith, Introducing Category Theory

The atoms below close places in Chapters 21 and 22 of Peter Smith,
*Introducing Category Theory*, third edition 3.4a (edition code `S`). Pages
are PDF pages. The printed numbers are 18 lower. The atoms were written for
the tickets named here, in our own words. Each one gives this page as its
source.

## Uniqueness, isomorphisms and monic arrows

Ticket #511. Cluster [cat-pullback-laws](../clusters/cat-pullback-laws.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t88` | 193 | [Pullbacks are unique](../atoms/cat-pullback-laws/cat.pullback-laws.unique.yaml) with the [proof](../atoms/cat-pullback-laws/cat.pullback-laws.unique.proof.yaml). The printed claim is [refuted](../atoms/cat-pullback-laws/cat.pullback-laws.one-leg.yaml) by a [witness](../atoms/cat-pullback-laws/cat.pullback-laws.one-leg.witness.yaml) |
| `S.t93` | 198–200 | [Pulling back an isomorphism](../atoms/cat-pullback-laws/cat.pullback-laws.isomorphism.yaml) with the [proof](../atoms/cat-pullback-laws/cat.pullback-laws.isomorphism.proof.yaml), [problem](../atoms/cat-pullback-laws/x.cat.pullback-laws.which-arrows.yaml) (a) |
| `S.t94` | 198–200 | [Pulling back a monic arrow](../atoms/cat-pullback-laws/cat.pullback-laws.monic.yaml) with the [proof](../atoms/cat-pullback-laws/cat.pullback-laws.monic.proof.yaml), the same problem (b) |
| `S.t95` | 199–201 | [Monic arrows through a pullback square](../atoms/cat-pullback-laws/cat.pullback-laws.monic-test.yaml) with the [proof](../atoms/cat-pullback-laws/cat.pullback-laws.monic-test.proof.yaml), the same problem (c) |
| `S.t97` | 199–203 | [A copy of a pullback is a pullback](../atoms/cat-pullback-laws/cat.pullback-laws.copy.yaml) with the [proof](../atoms/cat-pullback-laws/cat.pullback-laws.copy.proof.yaml), the same problem (d). The general form is [copies of a limit](../atoms/cat-limits/cat.limits.copy.yaml) |
| `S.n21.1.product-comparison`, `S.n21.1.notation` | 193 | [The vertex does not depend on the objects alone](../atoms/cat-pullback-laws/cat.pullback-laws.objects-only.yaml), with a [witness](../atoms/cat-pullback-laws/cat.pullback-laws.objects-only.witness.yaml) that is also no product |
| `S.n21.2.inverse-image`, `S.n21.2.pull-identity`, `S.n21.2.intersection` | 194–195 | [Inverse images and intersections](../atoms/cat-pullback-laws/cat.pullback-laws.sets.yaml), clauses 1, 2 and 3, with the [proof](../atoms/cat-pullback-laws/cat.pullback-laws.sets.proof.yaml), and a [problem](../atoms/cat-pullback-laws/x.cat.pullback-laws.inverse-images.yaml) that asks why the matching pairs correspond to the inverse image |

Where we differ from the book:

* For Theorem 88 we say why the leg to the corner can be left out. The book
  applies its theorem on limits without this remark.
* The book treats intersections first, and compares them with the matching
  pairs. We prove the case of inverse images, and read off the intersection as
  the inverse image of one subset along the inclusion of the other.

**Faults in print.**

* Theorem 88, PDF 193, mentions only the legs to one of the two objects, and
  claims exactly one isomorphism. Both legs are needed. Over the corner of two
  arrows to a one-element set, from a one-element set and from a set with two
  elements, the two-element set is a pullback. Both of its bijections to itself
  respect the leg to the one-element set.
* Theorem 97, PDF 199 and 202, says that the isomorphism goes from the old
  vertex to the new one. The picture next to it and the proof on PDF 202–203 use the
  other direction. We state the theorem for that direction and say how to pass from
  one to the other.
* On PDF 195 the text says that the arrow c sends each element into the inverse
  image of all of Y. That is all of X. It should be the inverse image of the
  subset Y′.

## The pullback lemma, and products in a slice

Ticket #512. Cluster [cat-pullback-laws](../clusters/cat-pullback-laws.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t92.1`, `S.t92.2` | 197–198 | [The pullback lemma](../atoms/cat-pullback-laws/cat.pullback-laws.pasting.yaml), parts 1 and 2, with the [proof](../atoms/cat-pullback-laws/cat.pullback-laws.pasting.proof.yaml), and for the second part a [problem](../atoms/cat-pullback-laws/x.cat.pullback-laws.cut-and-slice.yaml) (a) |
| `S.n21.4.composite` | 198 | [Pulling back along a composite](../atoms/cat-pullback-laws/cat.pullback-laws.in-two-steps.yaml) with the [proof](../atoms/cat-pullback-laws/cat.pullback-laws.in-two-steps.proof.yaml) |
| `S.t96` | 199–201 | [Products in a slice are pullbacks](../atoms/cat-product-examples/cat.product-examples.slice.yaml), written before for #490, with the [proof](../atoms/cat-product-examples/cat.product-examples.slice.proof.yaml). The same problem (b) sets it |

Where we differ from the book:

* The book proves the first part of the lemma and leaves the second to the
  reader. We match the test data of the two squares once, and both parts
  follow. The book does not say why the factor through the rectangle is unique.
  Our second step does.
* We show by an example that the second part needs the right-hand square.
* The book states Theorem 96 in one direction. The atom has both.
