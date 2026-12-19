# Slices, the opposite of sets, and products in particular categories

These atoms close units of Chapters 7, 12 and 14 of Peter Smith, *Introducing
Category Theory* (third edition 3.4a, edition code `S`). They were written for
the tickets named here, in our own words. Each atom gives this page as its
source. Pages are PDF pages. The printed number is 18 lower.

## Slices, coslices and arrow categories

Ticket #485. Cluster [cat-slices](../clusters/cat-slices.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d27.provisional`, `S.n7.3.snag` | 81–82 | [The first attempt, with bare arrows](../atoms/cat-slices/cat.slices.bare-triangles.yaml) and the [witness](../atoms/cat-slices/cat.slices.bare-triangles.witness.yaml) |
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
