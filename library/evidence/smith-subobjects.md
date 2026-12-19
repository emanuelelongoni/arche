# Factorisations, subobjects and images, written for Smith's Introducing Category Theory

The index of Peter Smith's *Introducing Category Theory* lists places whose
mathematics the library held only for sets or groups, or not at all. The atoms
below close some of them. They are Archē's own work for the tickets named here,
in our own words. Each new atom gives this page as its source. Pages are
physical PDF pages of the edition coded `S`. The printed number is 18 lower.

## An epic arrow followed by a monic one

Ticket #482.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.d37` | 96 | [Definition](../atoms/cat-factor/cat.factor.epi-mono.yaml) |
| `S.t26` | 96–97 | [Every function factors through its image](../atoms/cat-factor/cat.factor.through-image.yaml), part 1 |
| `S.t27` | 97 | [In one way, up to a bijection](../atoms/cat-factor/cat.factor.sets-unique.yaml), [problem](../atoms/cat-factor/x.cat.factor.sets.yaml), part (a) |
| `S.n9.4.no-factorisation` | 97 | [An arrow without a factorisation](../atoms/cat-factor/cat.factor.always-exists.witness.yaml), against [the claim that there always is one](../atoms/cat-factor/cat.factor.always-exists.yaml) |
| `S.n9.4.nat-int` | 97 | [The natural numbers in the integers](../atoms/cat-factor/cat.factor.same-middle.witness.yaml), against [the claim that the middle object is determined](../atoms/cat-factor/cat.factor.same-middle.yaml) |
| `S.n9.4.disjoint-union` | 97 | [Every function factors through its image](../atoms/cat-factor/cat.factor.through-image.yaml), part 2, and the [problem](../atoms/cat-factor/x.cat.factor.sets.yaml), part (b) |

Where we differ from the book:

* The book leaves Theorem 27 to the reader, and refers to a theorem about
  toposes. We prove it for sets by comparing the values of the two monic
  functions. We also show that the bijection is the only function that respects
  the monic arrows, and that it respects the epic arrows.
* For the category with one object we take the numbers 1 and 0 with
  multiplication, and try every pair of arrows.
* The book says that the natural numbers and the integers are not isomorphic.
  We prove this for monoids: every homomorphism from the integers to the natural
  numbers is zero at 1.

## Subobjects

Ticket #518.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.d91`, `S.n23.2.grp` | 218 | [Definition](../atoms/cat-subobjects/cat.subobjects.subobject.yaml), with sets and groups as examples |
| `S.n23.2.inclusion-monic` | 217–218 | [Injections and inclusions](../atoms/cat-subobjects/cat.subobjects.inclusions.yaml) |
| `S.n23.3.mediating`, `S.t107.1`, `S.t107.2`, `S.t107.3`, `S.t108.1` | 219–220 | [How subobjects compare](../atoms/cat-subobjects/cat.subobjects.order.yaml), parts 1 to 5 in this order |
| `S.t109` | 221 | [Classes of subobjects of a set match its subsets](../atoms/cat-receipts/cat.receipts.image.yaml), held before as a quotation, now with a [proof](../atoms/cat-receipts/cat.receipts.image.proof.yaml) and a [proof from subsets to classes](../atoms/cat-receipts/cat.receipts.image.proof-from-subsets.yaml), #466 |
| `S.n23.5.singleton` | 221 | [Subobjects of a one-element set](../atoms/cat-subobjects/cat.subobjects.singleton.yaml) |
| `S.n23.5.grp-vect` | 221 | [Subobjects of groups and of vector spaces](../atoms/cat-subobjects/cat.subobjects.subgroups-and-subspaces.yaml) |
| `S.n23.5.top` | 221 | [Problem](../atoms/cat-subobjects/x.cat.subobjects.spaces.yaml) and [solution](../atoms/cat-subobjects/x.cat.subobjects.spaces.solution.yaml) |

Where we differ from the book:

* Like the book we call each single monic arrow a subobject. The classes of
  equivalent ones were [in the library before](../atoms/cat-receipts/cat.receipts.sub.yaml).
  The definition explains both uses of the word.
* The book shows in two pictures how injections and inclusions correspond. We
  state this as two rules that are inverse to each other.
* For Theorem 109 the book goes from subsets to classes, calls it evident that
  every class occurs, and tells classes apart by their images. The proof under
  #466 takes this route. It proves the evident part, and adds a last step for
  the order. Our other proof goes from classes to subsets. Its main step says
  when one injection factors through another, in terms of the images.
* The book says that a singleton has more subobjects than a set can hold. We
  derive it from the theorem that no set contains every singleton.
* It mentions groups and vector spaces without a proof. We prove that the
  comparing function respects the structure, and that monic linear maps are
  injective.
* For spaces the book leaves the reason to the reader. Our solution also counts
  the classes for a space with two points. So no other matching can work there.

## Images

Ticket #519.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.d93` | 221 | [Definition](../atoms/cat-subobjects/cat.subobjects.image.yaml) |
| `S.n23.4.set-image` | 220 | [The image of a function is an image](../atoms/cat-subobjects/cat.subobjects.image-of-function.yaml), parts 1 and 3, and the [problem](../atoms/cat-subobjects/x.cat.subobjects.way-back.yaml) |
| `S.n23.4.set-source` | 221 | [The image of a function is an image](../atoms/cat-subobjects/cat.subobjects.image-of-function.yaml), part 2 |
| `S.n23.4.unique` | 221 | [Uniqueness](../atoms/cat-subobjects/cat.subobjects.image-unique.yaml) and [an arrow without an image](../atoms/cat-subobjects/cat.subobjects.always-has-image.witness.yaml), against [the claim that there always is one](../atoms/cat-subobjects/cat.subobjects.always-has-image.yaml) |

Where we differ from the book:

* The book says that an arrow need not have an image, and gives no example. Ours
  is a category with three sets and eight functions.
* It announces for a later chapter that images are unique up to isomorphism in
  categories that are enough like the category of sets. Uniqueness needs no such
  condition. Wherever an arrow has an image, the definition determines it up to
  equivalence. What can fail is that there is one.
* It asks why there is in general no arrow back from a larger subobject. We give
  an example and say exactly when there is one.
* We add that the arrow from the source to the image need not be epic, with the
  category of two arrows used under #482.

## Lean certificates

Every proof, solution and witness above has a `lean:` block with its declaration
and scope. So do the three definitions, for their examples. The files are in
`lean/Arche/Lessons/Category/`.

| Ticket | File |
| --- | --- |
| #482 | [Factorisations.lean](../../lean/Arche/Lessons/Category/Factorisations.lean) |
| #518 | [Subobjects.lean](../../lean/Arche/Lessons/Category/Subobjects.lean) |
| #466 | [SecondProofs.lean](../../lean/Arche/Lessons/Category/SecondProofs.lean) |
| #519 | [ImagesInCategories.lean](../../lean/Arche/Lessons/Category/ImagesInCategories.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Part 2 of the theorem on one-element sets is proved for Mathlib's
model `ZFSet` of set theory.
