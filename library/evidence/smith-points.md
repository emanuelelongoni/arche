# Terminal objects, finite products and points in Smith, Introducing Category Theory

The atoms below close places in Chapters 2, 10, 13 and 14 of Peter Smith,
*Introducing Category Theory*, third edition 3.4a (edition code `S`). Pages
are PDF pages. The printed numbers are 18 lower. The atoms were written for
the tickets named here, in our own words. Each one gives this page as its
source.

## Initial, terminal and null objects

Ticket #491. Cluster [cat-terminal](../clusters/cat-terminal.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.n2.4.to-from-one-object` | 30 | [The one-element groups](../atoms/cat-terminal/cat.terminal.trivial-group.yaml), clause 1, with the [proof](../atoms/cat-terminal/cat.terminal.trivial-group.proof.yaml) |
| `S.n2.9.one-object-by-arrows` | 39 | The same theorem, clause 2 |
| `S.d39` | 102 | [Null object](../atoms/cat-terminal/cat.terminal.null.yaml) |
| `S.t29` | 102 | [An isomorphic copy of an end](../atoms/cat-terminal/cat.terminal.closed-under-iso.yaml) and the [proof](../atoms/cat-terminal/cat.terminal.closed-under-iso.proof.yaml) |
| `S.t30.1`, `S.t30.2` | 103 | [Arrows out of a terminal object](../atoms/cat-terminal/cat.terminal.monic.yaml) and the [proof](../atoms/cat-terminal/cat.terminal.monic.proof.yaml) |
| `S.n10.1.zero-one-many` | 102 | [How many ends a category can have](../atoms/cat-terminal/cat.terminal.any-number.yaml) and the [proof](../atoms/cat-terminal/cat.terminal.any-number.proof.yaml) |
| `S.n10.4.initial-separator` | 105 | [An initial separator](../atoms/cat-terminal/cat.terminal.initial-separator.yaml) and the [proof](../atoms/cat-terminal/cat.terminal.initial-separator.proof.yaml) |
| `S.n10.6.arrows-to-initial` | 107 | [Arrows into an initial object](../atoms/cat-terminal/cat.terminal.arrows-to-initial.yaml), the [proof](../atoms/cat-terminal/cat.terminal.arrows-to-initial.proof.yaml) and the [problem](../atoms/cat-terminal/x.cat.terminal.arrows-to-initial.yaml) |

Where our argument differs from the book:

* The book says that the one-element groups are recognised by their
  homomorphisms, and gives no argument. It speaks of every other group. We
  count the homomorphisms from the group to itself as well, and these already
  decide.
* The book lists examples for the number of initial and terminal objects. We
  prove that every combination occurs, by one construction for all cases. The
  construction is ours.
* We state the converse for an initial separator too. It is immediate.

**A fault in print, PDF 107.** The book says that in a preordered set with a
bottom element no arrow leads down to the initial object. This needs a partial
order. In a preorder the initial object receives an arrow from each of its
copies. Clause 2 of our theorem on arrows into an initial object says so.

## Products with a terminal or an initial factor

Ticket #495. Cluster [cat-terminal](../clusters/cat-terminal.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t49`, `S.t51` | 132–135 | [A terminal factor can be dropped](../atoms/cat-terminal/cat.terminal.product-with-terminal.yaml), clauses 1 and 2, with the [proof](../atoms/cat-terminal/cat.terminal.product-with-terminal.proof.yaml) |
| `S.t50` | 132, 134 | [The claim that 0 × X is a copy of 0](../atoms/cat-terminal/cat.terminal.zero-times.yaml) and the [witness](../atoms/cat-terminal/cat.terminal.zero-times.witness.yaml) |
| `S.t58` | 137, 140–141 | [A point, carried along and copied](../atoms/cat-terminal/cat.terminal.point-twice.yaml) and the [proof](../atoms/cat-terminal/cat.terminal.point-twice.proof.yaml) |
| `S.n14.2.projection-not-epic` | 135 | [The claim that projections are epic](../atoms/cat-terminal/cat.terminal.projections-epic.yaml) and the [witness with four objects](../atoms/cat-terminal/cat.terminal.projections-epic.witness-four-objects.yaml), as in the book. A second [witness](../atoms/cat-terminal/cat.terminal.projections-epic.witness.yaml) is in the category of sets |
| `S.n14.5.times-identity-not-faithful` | 139 | [The claim that f × 1 determines f](../atoms/cat-terminal/cat.terminal.times-identity-faithful.yaml) and the [witness with four objects](../atoms/cat-terminal/cat.terminal.times-identity-faithful.witness-four-objects.yaml), as in the book. A second [witness](../atoms/cat-terminal/cat.terminal.times-identity-faithful.witness.yaml) is in the category of sets |
| `S.n14.2.monoid-like` | 134 | [Products as a multiplication of objects](../atoms/cat-families/cat.families.monoid-like.yaml), written with ticket #496 because it needs the regrouping of three factors |

One [problem in four parts](../atoms/cat-terminal/x.cat.terminal.product-with-an-end.yaml)
sets Theorems 49, 51, 50 and 58, as Chapter 14 does.

Where our argument differs from the book:

* The book gets the isomorphisms of Theorem 49 from the uniqueness of products,
  and then proves Theorem 51 separately. We prove Theorem 51 by the book's two
  factorisations and read off the isomorphisms from it.
* For Theorem 58 the book pastes a diagram. We move the arrows inside the
  pairings, by Theorems 52 and 53.

**A fault in print, PDF 135.** The text says that in the category of sets one
can always cancel a projection on the right. This fails when the other factor
is empty and the first is not. So the category of sets already refutes the
general claim, and one of our witnesses uses it. The four-object category in
the book is correct. We have it as the other witness, with all its arrows and
the proof that it is a category.

**A step missing in print, PDF 139.** The book uses the same four-object
category to show that f × 1 = g × 1 does not give f = g. The definition of
f × 1 needs a product of X′ and Y there, and the book does not say that there
is one. There is: V, with f ∘ π₁ and π₂, is the only object with arrows to both,
and it has only one arrow to each. Our witness with four objects contains this
check. The witness in the category of sets does not need it.

## Finite products

Ticket #496. Cluster [cat-families](../clusters/cat-families.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t43` | 128 | [Comparison of two products](../atoms/cat-families/cat.families.comparison.yaml) of any family, held since #497, and the [problem](../atoms/cat-families/x.cat.families.three-factors.yaml) for three factors |
| `S.t44` | 128–129 | [One more factor](../atoms/cat-families/cat.families.one-more-factor.yaml) with the [proof](../atoms/cat-families/cat.families.one-more-factor.proof.yaml), and [regrouping](../atoms/cat-families/cat.families.regroup.yaml), clause 1 |
| `S.t45` | 129 | [Regrouping three factors](../atoms/cat-families/cat.families.regroup.yaml), clause 3, with the [proof](../atoms/cat-families/cat.families.regroup.proof.yaml) |
| `S.n13.1.identity-question` | 129 | The [problem on equality](../atoms/cat-families/x.cat.families.strict-bracketing.yaml) and its [solution](../atoms/cat-families/x.cat.families.strict-bracketing.solution.yaml) |
| `S.n13.2.n-ary`, `S.n13.2.unary`, `S.t46` | 129–130 | [Finite products](../atoms/cat-families/cat.families.finite-products.yaml), clauses 2, 1 and 3, with the [proof](../atoms/cat-families/cat.families.finite-products.proof.yaml) |
| `S.d57` | 130 | [Binary and finite products](../atoms/cat-families/cat.families.finite.yaml) |
| `S.n13.2.dualize` | 130 | [Finite coproducts](../atoms/cat-families/cat.families.finite-coproducts.yaml) with the [proof by duality](../atoms/cat-families/cat.families.finite-coproducts.proof-by-duality.yaml), the [definition of a coproduct of a family](../atoms/cat-families/cat.families.coproduct.yaml) and the [problem](../atoms/cat-families/x.cat.families.dualize.yaml) |

Where our argument differs from the book:

* The book proves Theorem 44 for three factors and says that more factors work
  in the same way. We prove the step from any family to the same family with
  one more member, by the book's argument. Theorem 44 is the case of two
  factors and a third. The induction for finite families uses the same step.
* We also give a formula for the isomorphism in Theorem 45.
* The book asks in which categories the two bracketings are equal, and gives no
  answer. We separate two questions, equality of the objects and equality of
  the isomorphism with the identity. Partial orders give yes to both. Pairs of
  sets, and one object with all functions on the natural numbers, show what can
  go wrong. We do not list all categories in which the answer is yes.
* The book asks how the theorems dualise. We apply them in the opposite
  category, and write out the dictionary.

## Points, separators and generalised elements

Ticket #493. Cluster [cat-points](../clusters/cat-points.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.n10.3.set-elements`, `S.t31.1` | 103–105 | [Points of a set](../atoms/cat-points/cat.points.sets.yaml), clauses 1 to 3 and clause 4, with the [proof](../atoms/cat-points/cat.points.sets.proof.yaml) |
| `S.d42` | 104 | [Point-injective and point-surjective arrows](../atoms/cat-points/cat.points.point-maps.yaml) |
| `S.n10.3.monic-vs-point` | 104 | [Points compared with cancelling](../atoms/cat-points/cat.points.compare.yaml) with the [proof](../atoms/cat-points/cat.points.compare.proof.yaml), [points of a group](../atoms/cat-points/cat.points.groups.yaml), clauses 2 and 3, and [an epic arrow that is not point-surjective](../atoms/cat-points/cat.points.epic-point-surjective.yaml) with its [witness](../atoms/cat-points/cat.points.epic-point-surjective.witness.yaml) |
| `S.t31.2`, `S.t32` | 105 | [Points of a group](../atoms/cat-points/cat.points.groups.yaml), clauses 4 and 5, with the [proof](../atoms/cat-points/cat.points.groups.proof.yaml) |
| `S.d45`, `S.n10.5.loops` | 106 | [Generalised element](../atoms/cat-points/cat.points.generalised.yaml) |
| `S.t33` | 106 | [Arrows are determined by generalised elements](../atoms/cat-points/cat.points.all-probes.yaml) and the [proof](../atoms/cat-points/cat.points.all-probes.proof.yaml) |

Where our argument differs from the book:

* The book says that monic and point-injective, and epic and point-surjective,
  agree in categories that are enough like the category of sets, and gives no
  precise statement. We prove three of the four implications. Two of them need
  that the terminal object is a separator. The fourth, from epic to
  point-surjective, fails even then. The two-object order refutes it.
* The book shows for sets that the choice of the terminal object does not
  matter. We prove it for every category, so that the two definitions do not
  depend on the choice.
* For loops we add an example of two loops with the same points.

## Lean certificates

Every proof, solution and witness above has a `lean:` block with its declaration
and scope. The files are in `lean/Arche/Lessons/Category/`.

| Ticket | File |
|---|---|
| #491 | [TerminalObjects.lean](../../lean/Arche/Lessons/Category/TerminalObjects.lean) |
| #495 | [TerminalFactors.lean](../../lean/Arche/Lessons/Category/TerminalFactors.lean), and [FourObjects.lean](../../lean/Arche/Lessons/Category/FourObjects.lean) for the two witnesses with four objects |
| #496 | [FiniteProducts.lean](../../lean/Arche/Lessons/Category/FiniteProducts.lean) |
| #493 | [PointsAndProbes.lean](../../lean/Arche/Lessons/Category/PointsAndProbes.lean) |

The notions are written out as "exactly one arrow such that". Mathlib's limits
and its separators are not used. The declarations depend on no axioms other
than `propext`, `Classical.choice` and `Quot.sound`.
