# Natural numbers objects in Smith, Introducing Category Theory

The atoms below close places in Chapter 26 of Peter Smith, *Introducing
Category Theory*, third edition 3.4a (edition code `S`). Pages are PDF pages.
The printed numbers are 18 lower. The atoms were written for the tickets named
here, in our own words. Each one gives this page as its source. Definitions 100
and 102, recursion in sets, Theorem 128 and addition were held before, in
[cat-recursion](../clusters/cat-recursion.json). See [their guide](recursion.md).

## Natural numbers objects are infinite

Ticket #525. Cluster [cat-numbers](../clusters/cat-numbers.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d101`, `S.n26.1.constraint` | 243 | [The category of sequence objects](../atoms/cat-numbers/cat.numbers.sequences.yaml), clauses 1 and 3, with the [proof](../atoms/cat-numbers/cat.numbers.sequences.proof.yaml) |
| `S.t123` | 244 | [Uniqueness](../atoms/cat-numbers/cat.numbers.unique.yaml) and the [proof](../atoms/cat-numbers/cat.numbers.unique.proof.yaml) |
| `S.d103` | 244 | [Non-trivial natural numbers object](../atoms/cat-numbers/cat.numbers.non-trivial.yaml) |
| `S.n26.1.trivial` | 244 | [When the natural numbers collapse](../atoms/cat-numbers/cat.numbers.trivial.yaml), clause 3, with the [proof](../atoms/cat-numbers/cat.numbers.trivial.proof.yaml) |
| `S.t124` | 245 | [False and negation](../atoms/cat-numbers/cat.numbers.not-trivial.yaml), clause 2, with the [proof](../atoms/cat-numbers/cat.numbers.not-trivial.proof.yaml) |
| `S.d104.1`, `S.d104.2` | 245 | [Two ways of being infinite](../atoms/cat-numbers/cat.numbers.infinite-object.yaml) |
| `S.t125.1`, `S.t125.2` | 245–246 | [A non-trivial natural numbers object is infinite](../atoms/cat-numbers/cat.numbers.infinite.yaml), clause 2 and clauses 1 and 3, with the [proof](../atoms/cat-numbers/cat.numbers.infinite.proof.yaml). With a product N × N, as in the book: [the predecessor shows that the numbers are infinite](../atoms/cat-numbers/cat.numbers.infinite-with-product.yaml), clauses 2 and 1, with the [proof by the predecessor](../atoms/cat-numbers/cat.numbers.infinite-with-product.proof.yaml) |
| `S.t126` | 245–247 | [The predecessor arrow](../atoms/cat-numbers/cat.numbers.predecessor.yaml) and the [proof](../atoms/cat-numbers/cat.numbers.predecessor.proof.yaml). Without the product it is [refuted](../atoms/cat-numbers/cat.numbers.predecessor-always.yaml) by a [witness](../atoms/cat-numbers/cat.numbers.predecessor-always.witness.yaml) |
| `S.n26.0.finord` | 242 | [Everything except infinity](../atoms/cat-numbers/cat.numbers.finite-ordinals.yaml) with the [proof](../atoms/cat-numbers/cat.numbers.finite-ordinals.proof.yaml) |
| `S.n26.2.finset` | 245 | [Problem](../atoms/cat-numbers/x.cat.numbers.finite-sets.yaml) and [solution](../atoms/cat-numbers/x.cat.numbers.finite-sets.solution.yaml). In general, [finitely many points leave no room](../atoms/cat-numbers/cat.numbers.finitely-many-points.yaml) with the [proof](../atoms/cat-numbers/cat.numbers.finitely-many-points.proof.yaml) |
| `S.n26.0.assumptions` | 242 | [Problem](../atoms/cat-numbers/x.cat.numbers.assumptions.yaml) and [solution](../atoms/cat-numbers/x.cat.numbers.assumptions.solution.yaml), with a table for Theorems 123 to 128 and addition |

### What each theorem uses

The book states most of these theorems for a "nice enough" category: not
degenerate, with all finite limits, all exponentials, an initial object and a
subobject classifier. Every result needs a terminal object, since the
definition does. Beyond that:

* Theorem 123 uses nothing.
* Theorem 124 uses the arrows false and negation, and that false is not true.
  So it uses the initial object, the classifier, that 0 → 1 is monic, and that
  there is no arrow 1 → 0. The last two conditions follow from exponentials and
  non-degeneracy. Of the classifier it uses only that not-false is true and that
  false is not true. Three examples show that the classifier, the exponentials
  and non-degeneracy cannot be left out: the order with two elements, pointed
  sets, and the category with one arrow. The initial object can be left out, by
  another argument.
* There is a simpler criterion that needs no classifier. A natural numbers
  object is non-trivial if and only if some object has two different points.
* Theorem 125 (1) uses only that the successor of zero is not zero.
* Theorem 125 (2) uses the same, and the product N × N.
* Theorem 126 uses only the product N × N. A category with two objects shows
  that it cannot be left out.

Where our argument differs from the book:

* For Theorem 124 we prove an equivalence. The natural numbers object is
  non-trivial exactly if false is not true.
* For Theorem 125 we have two proofs. One is the book's, by the predecessor,
  and it uses N × N throughout. The other shows that the numerals are different,
  and that zero is not a successor, without any product. For the first it cuts
  the sequence off and compares even with odd places. For the second it uses a
  sequence that jumps back to zero.
* For Theorem 126 we add that the predecessor is the only arrow with the two
  equations.
* The book says that finite sets have no natural numbers object and asks why.
  The solution finds a repetition. The theorem counts points.
* The book does not prove that finite ordinals have the listed limits, colimits,
  exponentials and classifier. We obtain them from finite sets.

*Misprint.* PDF 246, in the proof of Theorem 126, says that the arrow from 1 to
N × N intuitively sends the initial object to a pair of zeros. The source 1 is
the terminal object. What is meant is its one element, or the initial member of
the sequence.

## Peano's postulates and the integers

Ticket #526. Cluster [cat-numbers](../clusters/cat-numbers.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.n26.1.why` | 244 | [Natural numbers objects in sets](../atoms/cat-numbers/cat.numbers.sets.yaml), from (a) to (b), with the [proof](../atoms/cat-numbers/cat.numbers.sets.proof.yaml), steps 1 and 2 |
| `S.n26.3.postulates` | 247 | [The Dedekind-Peano postulates](../atoms/cat-numbers/cat.numbers.postulates.yaml), with both forms of induction |
| `S.n26.3.categorial` | 247 | [The first four postulates](../atoms/cat-numbers/cat.numbers.peano.yaml) and the [proof](../atoms/cat-numbers/cat.numbers.peano.proof.yaml) |
| `S.t127` | 248 | [Induction for subobjects](../atoms/cat-numbers/cat.numbers.induction.yaml) and the [proof](../atoms/cat-numbers/cat.numbers.induction.proof.yaml). With a subobject classifier, as in the book: [induction by way of epic arrows](../atoms/cat-numbers/cat.numbers.induction-with-classifier.yaml), clause 2, with the [proof](../atoms/cat-numbers/cat.numbers.induction-with-classifier.proof.yaml) |
| `S.n26.5.integers` | 251 | [Construction](../atoms/cat-numbers/cat.numbers.integers.yaml), [check in sets](../atoms/cat-numbers/cat.numbers.integers-in-sets.yaml) with the [proof](../atoms/cat-numbers/cat.numbers.integers-in-sets.proof.yaml), [problem](../atoms/cat-numbers/x.cat.numbers.integers.yaml) and [solution](../atoms/cat-numbers/x.cat.numbers.integers.solution.yaml) |

Assumptions, besides the terminal object:

* The first two postulates use nothing. Zero is not a successor if the
  natural numbers object is non-trivial. The successor is monic if N × N exists.
* Theorem 127 uses nothing. In particular it needs no subobject classifier. The
  book's proof uses one, but not that all pullbacks exist, which the book's
  definition of a classifier includes.
* The construction of the integers uses binary products, the exponential of N by
  N for addition, one equaliser and one coequaliser.

Where our argument differs from the book:

* For Theorem 127 we have two proofs with the same beginning. One is the book's.
  It goes from "right inverse" to "epic", and from "monic and epic" to
  "isomorphism" by the subobject classifier (Theorem 118). The other cancels the
  monic arrow at once and needs no classifier.
* We conclude that the given arrow is an isomorphism. The book states that the
  two objects are isomorphic, which says less. Its proof gives the arrow.
* That an initial sequence in sets has no stray members is a remark in the book.
  We prove it, with the sequence itself as the target, and we add the converse.
* For the fourth postulate we prove that the successor is monic. The book cancels it at
  points.
* For the integers the book asks why the relation is the expected one. We prove
  it, and we add the bijection with the usual integers. The second cross sum
  is, read literally, n₁ + m₂. The book writes m₂ + n₁. For
  ordinary numbers this is the same.

## Lean certificates

Every proof, solution and witness above has a `lean:` block with its declaration
and scope. So have the definitions with claims that can be checked. The files are
in `lean/Arche/Lessons/Category/`.

| Ticket | Files |
| --- | --- |
| #525 | [NumbersObjects.lean](../../lean/Arche/Lessons/Category/NumbersObjects.lean), [InfiniteNumbers.lean](../../lean/Arche/Lessons/Category/InfiniteNumbers.lean), [NonTrivialNumbers.lean](../../lean/Arche/Lessons/Category/NonTrivialNumbers.lean) and [FiniteOrdinals.lean](../../lean/Arche/Lessons/Category/FiniteOrdinals.lean) |
| #526 | [PeanoNumbers.lean](../../lean/Arche/Lessons/Category/PeanoNumbers.lean) and [IntegersFromNumbers.lean](../../lean/Arche/Lessons/Category/IntegersFromNumbers.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. The table in part (a) of the
[problem on assumptions](../atoms/cat-numbers/x.cat.numbers.assumptions.solution.yaml)
has no certificate of its own. Its rows are the hypotheses of the declarations
that its block names.

Theorems 125 and 127 have two certificates each, one for each proof. The book's
routes are `infiniteWithProduct` in InfiniteNumbers.lean and
`inductionWithClassifier` in PeanoNumbers.lean. Neither uses the certificate of
the other proof.
