# Products in Smith, Introducing Category Theory

The atoms below close places in Chapters 2 and 11 to 16 of Peter Smith,
*Introducing Category Theory*, third edition 3.4a (edition code `S`). Pages
are PDF pages. The printed numbers are 18 lower. The atoms were written for
the tickets named here, in our own words. Each one gives this page as its
source. The book writes double brackets for the arrow into a product with two
given components. We write ⟨f, g⟩.

## Calculating with arrows into a product

Ticket #494. Cluster [cat-pairing](../clusters/cat-pairing.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t42` | 124 | [Equal pairings have equal components](../atoms/cat-pairing/cat.pairing.components.yaml), clause 1, with its [proof](../atoms/cat-pairing/cat.pairing.components.proof.yaml) |
| `S.d52` | 124–125 | [The diagonal arrow](../atoms/cat-pairing/cat.pairing.diagonal.yaml) |
| `S.t52` | 132, 136 | [Composing into a pairing](../atoms/cat-pairing/cat.pairing.precompose.yaml), its [proof](../atoms/cat-pairing/cat.pairing.precompose.proof.yaml) and the [problem](../atoms/cat-pairing/x.cat.pairing.feed.yaml) |
| `S.n14.2.diagonal-corollary` | 136 | [Laws of the diagonal](../atoms/cat-pairing/cat.pairing.diagonal-laws.yaml), clause 1 |
| `S.d60` | 136–137 | [The componentwise arrow](../atoms/cat-pairing/cat.pairing.times.yaml) |
| `S.t53` | 137–138 | [A componentwise arrow after a pairing](../atoms/cat-pairing/cat.pairing.times-after-pair.yaml) and its [proof](../atoms/cat-pairing/cat.pairing.times-after-pair.proof.yaml) |
| `S.t54` | 137–138 | [Swapping and acting componentwise](../atoms/cat-pairing/cat.pairing.swap-natural.yaml) and its [proof](../atoms/cat-pairing/cat.pairing.swap-natural.proof.yaml) |
| `S.t55` | 137–139 | [Laws of the diagonal](../atoms/cat-pairing/cat.pairing.diagonal-laws.yaml), clause 2, with its [proof](../atoms/cat-pairing/cat.pairing.diagonal-laws.proof.yaml) |
| `S.t56`, `S.t57` | 137, 139–140 | [Identities and interchange](../atoms/cat-pairing/cat.pairing.interchange.yaml) and its [proof](../atoms/cat-pairing/cat.pairing.interchange.proof.yaml) |
| `S.n14.5.pairing-vs-times` | 138 | [Pair or times](../atoms/cat-pairing/cat.pairing.pair-or-times.yaml) |
| `S.n14.5.product-functor` | 141 | [Taking products is a functor](../atoms/cat-pairing/cat.pairing.functor.yaml) and its [proof](../atoms/cat-pairing/cat.pairing.functor.proof.yaml) |

One [problem in five parts](../atoms/cat-pairing/x.cat.pairing.componentwise.yaml)
sets Theorems 53 to 57, as §14.4 does, with the question why each ought to hold.

Where our argument differs from the book:

* Theorem 54 is printed for f : X → X and g : Y → Y. We allow four different
  objects, with one swap for each pair. The book speaks of an order-swapping
  isomorphism. We say that the swap is meant, and show that the law fails for
  another isomorphism.
* Theorem 55 is printed for parallel arrows. We ask only for a common source.
  The book pastes the diagram again. We take Theorem 53 with two identities.
* The book announces the product functor for a later chapter. We prove it here,
  from the two laws in Theorems 56 and 57.

## Internal groups in groups and among manifolds

Ticket #501. Cluster [cat-internal](../clusters/cat-internal.json), with one
general fact in [top-interchange](../clusters/top-interchange.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t61.2` | 146 | [Manifolds and their products](../atoms/cat-internal/cat.internal.manifolds.yaml), [Lie groups](../atoms/cat-internal/cat.internal.lie-group.yaml), [the internal groups in Man](../atoms/cat-internal/cat.internal.smooth.yaml) and the [proof](../atoms/cat-internal/cat.internal.smooth.proof.yaml) |
| `S.t62` | 147–148 | [Internal groups in Grp](../atoms/cat-internal/cat.internal.groups-in-groups.yaml) and the [proof](../atoms/cat-internal/cat.internal.groups-in-groups.proof.yaml) |
| `S.n15.3.units-agree` | 147 | [Interchange forces equal units](../atoms/top-interchange/top.interchange.units-agree.yaml) and the [proof](../atoms/top-interchange/top.interchange.units-agree.proof.yaml) |
| `S.n15.3.what-are-they` | 146 | The [problem](../atoms/cat-internal/x.cat.internal.groups-in-groups.yaml), part (a), and its [solution](../atoms/cat-internal/x.cat.internal.groups-in-groups.solution.yaml) |
| `S.n15.3.not-an-object` | 146–148 | [The internal group as a tuple](../atoms/cat-internal/cat.internal.tuple.yaml), and parts (b) and (c) of the problem, which set the question in note 2 on PDF 148 |
| `S.n15.3.not-every-group` | 148 | [The claim that every group is internal](../atoms/cat-internal/cat.internal.every-group-is-internal.yaml) and the [witness](../atoms/cat-internal/cat.internal.every-group-is-internal.witness.yaml) |
| `S.n15.4.homomorphisms` | 148 | [Homomorphisms of internal groups](../atoms/cat-internal/cat.internal.homomorphism.yaml), the [comparison in sets](../atoms/cat-internal/cat.internal.homomorphism-in-sets.yaml) and its [proof](../atoms/cat-internal/cat.internal.homomorphism-in-sets.proof.yaml) |

Where our argument differs from the book:

* The proof of Theorem 62 follows the book. We add the converse, that every
  abelian group is an internal group, so that the question on PDF 146 has a
  complete answer. Note 1 on PDF 147 leaves open how the two units are related.
  We point out that they agree at once, because e is a homomorphism too.
* For manifolds the book gives no details. We quote the facts about product
  manifolds and state the conventions. The sources are the pinned Mathlib and
  the pages named in the atoms.
* For homomorphisms between groups in sets we also prove that the first square
  implies the other two.

## Products of families

Ticket #497. Cluster [cat-families](../clusters/cat-families.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d59` | 130–131 | [Having all small products](../atoms/cat-families/cat.families.small.yaml), with the [definition of a product of a family](../atoms/cat-families/cat.families.product.yaml) (Definition 58) |
| `S.n13.3.uniqueness` | 130 | [Comparison of two products](../atoms/cat-families/cat.families.comparison.yaml) and the [proof](../atoms/cat-families/cat.families.comparison.proof.yaml) |
| `S.n13.3.set` | 130 | [Sets have all small products](../atoms/cat-families/cat.families.sets.yaml) with the [proof](../atoms/cat-families/cat.families.sets.proof.yaml), and [the limit on size](../atoms/cat-families/cat.families.size-limit.yaml) with the [proof](../atoms/cat-families/cat.families.size-limit.proof.yaml) |
| `S.n13.3.ring-top` | 131 | [Rings and spaces](../atoms/cat-families/cat.families.rings-and-spaces.yaml) and the [proof](../atoms/cat-families/cat.families.rings-and-spaces.proof.yaml) |

The same page of the book names groups. They are covered by
[the product of a family of groups](../atoms/products/grp.products.product-universal-property-family.yaml).

**A fault in print, PDF 130.** The book says that a family of sets indexed by
all the ordinals cannot have a product, because there are too many indices.
This is too strong. If one factor is empty, the empty set is a product. If
every factor has one member, so does the product. The book does not claim a
proof. Our statement gives the exact condition, for families with a given
member in each factor: the indices of the factors with at least two members
have to form a set. The argument is ours.

For spaces the coordinate test for continuity is quoted from the pinned
Mathlib, as in the atom that states it.

## Pairing schemes

Ticket #488. Clusters [cat-pairing](../clusters/cat-pairing.json),
[cat-forks](../clusters/cat-forks.json) for quotients and
[foundations](../clusters/foundations.json) for multiplication tables.

| Unit | PDF | Atoms |
|---|---|---|
| `S.d3`, `S.d3*` | 26–27, 110 | [Pairing scheme](../atoms/cat-pairing/cat.pairing.scheme.yaml) |
| `S.d4` | 27 | [The product of two groups by any scheme](../atoms/cat-pairing/cat.pairing.group-product.yaml), part 1, with the [proof](../atoms/cat-pairing/cat.pairing.group-product.proof.yaml) |
| `S.d7` | 28–29 | [The quotient group by any scheme](../atoms/cat-forks/cat.forks.scheme-group.yaml), parts 1 and 2, with the [proof](../atoms/cat-forks/cat.forks.scheme-group.proof.yaml). The book changes one factor of a product at a time; we change both at once |
| `S.d46` | 114 | [Product of two sets](../atoms/cat-pairing/cat.pairing.product-of-sets.yaml) |
| `S.t34`, `S.t35.1`, `S.t35.2` | 111 | [Laws of a scheme](../atoms/cat-pairing/cat.pairing.scheme-laws.yaml), clauses 1 to 4, with the [proof](../atoms/cat-pairing/cat.pairing.scheme-laws.proof.yaml) |
| `S.t36` | 112 | [Two schemes compared](../atoms/cat-pairing/cat.pairing.scheme-comparison.yaml) and the [proof](../atoms/cat-pairing/cat.pairing.scheme-comparison.proof.yaml) |
| `S.t37`, `S.t38` | 112–114 | [The test by projections](../atoms/cat-pairing/cat.pairing.scheme-test.yaml) and the [proof](../atoms/cat-pairing/cat.pairing.scheme-test.proof.yaml) |
| `S.n2.3.coding-pairs`, `S.n11.1.prime-powers`, `S.n11.2.number-scheme` | 27, 108, 110 | [Codes by numbers and by sets](../atoms/cat-pairing/cat.pairing.number-codes.yaml) |
| `S.n11.1.cantor` | 108 | [Cantor's coding](../atoms/cat-pairing/cat.pairing.cantor.yaml) and the [proof](../atoms/cat-pairing/cat.pairing.cantor.proof.yaml) |
| `S.n2.3.remainder-scheme` | 28 | [Remainders as a quotient scheme](../atoms/cat-forks/cat.forks.remainders.yaml) |
| `S.n2.5.same-table` | 33 | [One table, two groups](../atoms/foundations/grp.foundations.same-table.yaml) and the [proof](../atoms/foundations/grp.foundations.same-table.proof.yaml) |
| `S.n2.5.schemes-agree` | 33 | Part 2 of the atom on products, and part 3 of the atom on quotients |
| `S.t9.1` | 36 | [The image is a quotient](../atoms/cat-forks/cat.forks.image-scheme.yaml) and the [proof](../atoms/cat-forks/cat.forks.image-scheme.proof.yaml), both #466. Held before as the [first isomorphism theorem](../atoms/homomorphisms/grp.homs.first-isomorphism.yaml) |
| `S.t65` | 152 | [Two schemes for one relation](../atoms/cat-forks/cat.forks.scheme-comparison.yaml) and the [proof](../atoms/cat-forks/cat.forks.scheme-comparison.proof.yaml), both #466. Held before for [initial pairs](../atoms/cat-quotients/cat.quotients.compare-initial.yaml) |
| `S.n12.2.grp-needs-pairing` | 118 | [Products of groups need pairs](../atoms/cat-pairing/cat.pairing.needs-pairs.yaml) |

The book leaves the group laws in Definitions 4 and 7 to the reader. One
[problem](../atoms/cat-pairing/x.cat.pairing.groups-by-schemes.yaml) sets both.

Where our argument differs from the book:

* Theorem 34 says that both projections are onto. For sets this needs the
  other factor to have a member. The book speaks of some objects in the
  plural, and so does not meet the empty case.
* **A gap in print, PDF 114.** The second half of the proof of Theorem 38
  assumes that the pairing function of a scheme is the only function that
  satisfies rule (I). Theorem 35 compares schemes only, so it gives uniqueness
  among functions that satisfy rule (II) as well. Our proof fills the step:
  a code with readings x and y is pr(x, y), by rule (II). The theorem is
  correct.
* Theorem 36 is proved in print by showing that the map is injective and
  surjective. We name the inverse map and check both composites.
* For Theorem 9 and Theorem 65 the proofs under #466 follow the book. The
  older proofs take other routes: cosets of the kernel for the first, and
  initial objects for the second. For Theorem 65 we add that no other map of
  any kind fits, not only no other bijection.
* We add that every faithful coding gives a scheme on its set of values. This
  serves for both examples on PDF 110.
* The caution about groups without a pairing scheme is words in the book. We
  add a category of groups in which one product does not exist.

## Lean certificates

Every proof, solution and witness written for this page has a `lean:` block with
its declaration and scope. The files are in `lean/Arche/Lessons/Category/`.

| Ticket | Files |
| --- | --- |
| #488 | [PairingSchemes.lean](../../lean/Arche/Lessons/Category/PairingSchemes.lean) and, for `cat.pairing.needs-pairs`, [GroupObjects.lean](../../lean/Arche/Lessons/Category/GroupObjects.lean) |
| #466 | [SecondProofs.lean](../../lean/Arche/Lessons/Category/SecondProofs.lean) |
| #494 | [ProductArrows.lean](../../lean/Arche/Lessons/Category/ProductArrows.lean) |
| #497 | [FamilyProducts.lean](../../lean/Arche/Lessons/Category/FamilyProducts.lean) |
| #501 | [GroupObjects.lean](../../lean/Arche/Lessons/Category/GroupObjects.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.
