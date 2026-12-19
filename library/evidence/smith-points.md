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
