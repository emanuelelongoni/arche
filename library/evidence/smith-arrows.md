# Arrows, duality and cancelling, written for Smith's Introducing Category Theory

The index of Peter Smith's *Introducing Category Theory* lists places whose
mathematics the library held only for sets or groups, or not at all. The atoms
below close some of them, for an arbitrary category where the book states
them so. They are Archē's own work for the tickets named here, in our own
words. Each atom gives this page as its source. Pages are physical PDF pages of
the edition coded `S`. The printed number is 18 lower.

## Identities, inverses and isomorphic objects

Ticket #476.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.t2.1` | 31 | [problem](../atoms/cat-arrows/x.cat.arrows.composite-homomorphism.yaml) for the theorem [held before](../atoms/cat-arrows/cat.arrows.composite.yaml) |
| `S.t10.1`, `S.t10.2` | 58 | [One identity for each object](../atoms/cat-iso/cat.iso.identity-unique.yaml) |
| `S.n5.2.arrows-only` | 58–59 | [Definition](../atoms/cat-iso/cat.iso.arrows-only.yaml) and [equivalence](../atoms/cat-iso/cat.iso.arrows-only-equivalent.yaml) |
| `S.t20` | 90 | [A left and a right inverse agree](../atoms/cat-iso/cat.iso.inverse-unique.yaml) |
| `S.t21.1`, `S.t21.2`, `S.t21.3` | 93–94 | [How isomorphisms combine](../atoms/cat-iso/cat.iso.closure.yaml), [problem](../atoms/cat-iso/x.cat.iso.composites-and-one-sided-inverses.yaml) |
| `S.d36` | 95 | [Isomorphic objects](../atoms/cat-iso/cat.iso.isomorphic.yaml) |
| `S.t24` | 95 | [An equivalence relation](../atoms/cat-iso/cat.iso.equivalence-relation.yaml) |
| `S.t25` | 96 | [Matching arrows](../atoms/cat-iso/cat.iso.hom-bijections.yaml) |
| `S.n8.2.idempotent` | 90–91 | [One-sided inverses and idempotents](../atoms/cat-iso/cat.iso.one-sided-idempotent.yaml), [problem](../atoms/cat-iso/x.cat.iso.composites-and-one-sided-inverses.yaml) |
| `S.n9.2.iso-examples` | 94 | [Isomorphisms among functions](../atoms/cat-iso/cat.iso.concrete.yaml) |
| `S.n9.3.examples` | 95 | [Isomorphic objects in three categories](../atoms/cat-iso/cat.iso.isomorphic-examples.yaml) |

Where we differ from the book:

* The book says that objects could be dropped in favour of identity arrows,
  and refers elsewhere for the details. We state the axioms, and prove that the
  two definitions describe the same thing.
* It leaves Theorem 21 and Theorem 24 to the reader. We prove them.
* It proves Theorem 25 for arrows to the two objects, by showing that the rule
  is injective and surjective. We name the inverse rule, and treat the arrows
  from the two objects as well.
* It calls any two closed intervals isomorphic. This needs intervals with
  more than one point. Our statement says so.

## Cancelling monics and epics

Ticket #477.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.t16.1`, `S.t16.2.mono`, `S.t16.3.mono` | 87 | [Rules for monic arrows](../atoms/cat-cancel/cat.cancel.monic-rules.yaml) |
| `S.t16.1`, `S.t16.2.epi`, `S.t16.3.epi` | 87 | [Rules for epic arrows](../atoms/cat-cancel/cat.cancel.epic-rules.yaml), [problem](../atoms/cat-cancel/x.cat.cancel.epic-rules.yaml) |
| `S.t18.2.epi` | 89 | [An epic arrow without a right inverse](../atoms/cat-cancel/cat.cancel.epic-splits.yaml) |
| `S.t22.mono`, `S.t22.epi`, `S.n9.2.iso-monic-epic` | 94 | [When cancelling gives an isomorphism](../atoms/cat-cancel/cat.cancel.iso-criteria.yaml) |
| `S.t23` | 94 | [Monic arrows that factor through each other](../atoms/cat-cancel/cat.cancel.mutual-factors.yaml) |
| `S.n9.1.preorder` | 92 | [Every arrow of a preorder cancels](../atoms/cat-cancel/cat.cancel.thin-arrows.yaml) |
| `S.n8.2.even-integers` | 89 | [Multiples in the integers](../atoms/cat-cancel/cat.cancel.monic-splits.witness-multiples-in-the-integers.yaml), [problem](../atoms/cat-cancel/x.cat.cancel.even-integers.yaml) |
| `S.n8.3.polar` | 91 | [The plane without its origin](../atoms/cat-cancel/cat.cancel.punctured-plane.yaml) |

Where we differ from the book:

* It proves the rules for monic arrows and gets those for epic arrows by
  duality, or leaves the direct argument to the reader. We write the direct
  argument in full. The argument by duality is a second proof, under #478.
* It proves the last part of Theorem 18 by the same two-object category. We
  say separately why the arrow has no right inverse.
* We state the example of the even integers for the multiples of any n ≥ 2.
* The book shows that an arrow of a partial order cancels. The argument uses
  no antisymmetry, so we state it for a preorder.
