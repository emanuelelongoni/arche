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

*Fault in print.* PDF 95, §9.3, says any two closed intervals. A one-point
interval must be excluded.

## Cancelling monics and epics

Ticket #477.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.t16.1`, `S.t16.2.mono`, `S.t16.3.mono` | 87 | [Rules for monic arrows](../atoms/cat-cancel/cat.cancel.monic-rules.yaml) |
| `S.t16.1`, `S.t16.2.epi`, `S.t16.3.epi` | 87 | [Rules for epic arrows](../atoms/cat-cancel/cat.cancel.epic-rules.yaml), [problem](../atoms/cat-cancel/x.cat.cancel.epic-rules.yaml) |
| `S.t18.1.epi` | 88–89 | [A left inverse is epic](../atoms/cat-cancel/cat.cancel.loop.yaml), held before, now also with a [proof by duality](../atoms/cat-cancel/cat.cancel.loop.proof-by-duality.yaml), #466 |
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
* For the first part of Theorem 18 it uses the rules for monic arrows and then
  duality. The proof under #466 does the same. The older one is a direct
  calculation.
* It proves the last part of Theorem 18 by the same two-object category. We
  say separately why the arrow has no right inverse.
* We state the example of the even integers for the multiples of any n ≥ 2.
* The book shows that an arrow of a partial order cancels. The argument uses
  no antisymmetry, so we state it for a preorder.

## The duality principle

Ticket #478.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.d26` | 79 | [The language](../atoms/cat-duality/cat.duality.language.yaml) and [the dual of a formula](../atoms/cat-duality/cat.duality.dual-formula.yaml) |
| `S.t11` | 79–80 | [The principle for truth](../atoms/cat-duality/cat.duality.principle.yaml) and [for proofs](../atoms/cat-duality/cat.duality.derivations.yaml), with [the axioms and their duals](../atoms/cat-duality/cat.duality.axioms.yaml), [the dual formula in the opposite category](../atoms/cat-duality/cat.duality.opposite-reading.yaml) and [the rules of proof](../atoms/cat-duality/cat.duality.derivation.yaml) |
| `S.n8.1.mono-epi-dual`, `S.n8.2.dual-inverses`, `S.n10.1.op-duality` | 86, 88, 100 | [Dual notions](../atoms/cat-duality/cat.duality.notions.yaml) |
| `S.n8.1.by-duality` | 87 | [The rules for epic arrows by duality](../atoms/cat-cancel/cat.cancel.epic-rules.proof-by-duality.yaml), [problem](../atoms/cat-duality/x.cat.duality.epic-rules.yaml) |
| `S.d53` | 125 | [Co-widgets](../atoms/cat-duality/cat.duality.co-notions.yaml) |

Where we differ from the book:

* The book's language has a function symbol for composition, used only for
  arrows that compose. In first-order logic a function symbol has a value
  everywhere. We use a relation "g ∘ f is defined and equals h" instead. An
  equation between composites is translated with a quantifier.
* The book says that the duals of the axioms are quickly checked. We list the
  axioms and check each dual.
* It proves one theorem in two ways, and passes between provable and true in
  every category by the completeness of first-order logic. We state the two
  forms separately. Each has its own proof, and neither uses completeness.
* Our rules of proof list the variables in use, because the category without
  objects is allowed and the usual rules exclude an empty domain.
* A sentence can hold in one category while its dual fails there. We say this
  with an example.

## Monics and epics in categories of functions

Ticket #479.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.t12`, `S.t14` | 85, 86 | [Injective gives monic, surjective gives epic](../atoms/cat-cancel/cat.cancel.by-underlying-function.yaml), for [categories whose arrows are functions](../atoms/cat-iso/cat.iso.category-of-functions.yaml) |
| `S.t13.pos` | 85 | [One point detects injectivity](../atoms/cat-cancel/cat.cancel.monic-by-points.yaml) |
| `S.t5`, `S.t13.grp` | 34, 85 | [Monic homomorphisms of groups](../atoms/cat-cancel/cat.cancel.monic-groups.yaml) |
| `S.t7` | 35 | [Subgroups are the images of homomorphisms](../atoms/homomorphisms/grp.homs.subgroups-are-images.yaml) |
| `S.n2.6.injective-no-left-inverse` | 34 | [The integers in the reals](../atoms/cat-cancel/cat.cancel.integers-in-reals.yaml) |
| `S.n8.1.not-always` | 86–87 | [Monic and not injective](../atoms/cat-cancel/cat.cancel.monic-not-injective.witness.yaml), [epic and not surjective](../atoms/cat-cancel/cat.cancel.epic-not-surjective.witness.yaml) |
| `S.n9.1.discrete-to-chain`, `S.n9.2.balanced-examples` | 92, 95 | [Monic and epic without an inverse](../atoms/cat-cancel/cat.cancel.unbalanced-functions.yaml) |

Where we differ from the book:

* The book treats Set and Pos by a one-element object and says that the second
  case works like the first. We state what such an object must satisfy, and add
  preorders and spaces.
* Its proof for groups uses two elements with the same image. Ours quotes that
  a homomorphism with trivial kernel is injective. The two arrows from the
  kernel are the same.
* A footnote says that divisible groups have monic arrows that are not
  injective, and gives no example. We prove it for the quotient of the
  rationals by the integers.
* For an epic arrow that is not surjective the book uses the natural numbers
  inside the integers, with addition. That unit is covered by [another atom](../atoms/cat-group/cat.group.nat-int.yaml) (#481). We use
  the positive integers inside the positive rationals, with multiplication.

*Fault in print.* PDF 86–87 promises an epic arrow that is not surjective
"later in this chapter", in §9.2. The example is in the next chapter, in
§9.1(3), PDF 93.

## Lean certificates

Every proof, solution and witness above has a `lean:` block with its declaration
and scope. The files are in `lean/Arche/Lessons/Category/`.

| Ticket | Files |
| --- | --- |
| #476 | [IsomorphismRules.lean](../../lean/Arche/Lessons/Category/IsomorphismRules.lean), [ArrowsOnly.lean](../../lean/Arche/Lessons/Category/ArrowsOnly.lean) |
| #477 | [CancelRules.lean](../../lean/Arche/Lessons/Category/CancelRules.lean) |
| #466 | [SecondProofs.lean](../../lean/Arche/Lessons/Category/SecondProofs.lean), for the proof that left inverses are epic by duality |
| #478 | [FormalDuality.lean](../../lean/Arche/Lessons/Category/FormalDuality.lean) for truth, [FormalDerivations.lean](../../lean/Arche/Lessons/Category/FormalDerivations.lean) for proofs |
| #479 | [FunctionCategories.lean](../../lean/Arche/Lessons/Category/FunctionCategories.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. In the certificates for duality the variables are numbers and not
names, so formulas that differ only in the names of bound variables are equal.
