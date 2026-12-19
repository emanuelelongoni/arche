# Products in Smith, Introducing Category Theory

The atoms below close places in Chapters 2 and 11 to 15 of Peter Smith,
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
