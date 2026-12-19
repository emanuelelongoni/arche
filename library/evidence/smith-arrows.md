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
