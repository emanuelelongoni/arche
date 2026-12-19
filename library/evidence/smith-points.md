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
| `S.n14.2.projection-not-epic` | 135 | [The claim that projections are epic](../atoms/cat-terminal/cat.terminal.projections-epic.yaml) and the [witness](../atoms/cat-terminal/cat.terminal.projections-epic.witness.yaml) |
| `S.n14.5.times-identity-not-faithful` | 139 | [The claim that f × 1 determines f](../atoms/cat-terminal/cat.terminal.times-identity-faithful.yaml) and the [witness](../atoms/cat-terminal/cat.terminal.times-identity-faithful.witness.yaml) |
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
general claim, and our witness uses it. The four-object category in the book
is correct, but it is not needed.

**A step missing in print, PDF 139.** The book uses the same four-object
category to show that f × 1 = g × 1 does not give f = g. The definition of
f × 1 needs a product of X′ and Y there, and the book does not say that there
is one. There is: V, with f ∘ π₁ and π₂, is the only object with arrows to both,
and it has only one arrow to each. Our witness in the category of sets does not
need this check.
