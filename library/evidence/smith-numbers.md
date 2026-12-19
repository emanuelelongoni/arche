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
| `S.t125.1`, `S.t125.2` | 245–246 | [A non-trivial natural numbers object is infinite](../atoms/cat-numbers/cat.numbers.infinite.yaml), clause 2 and clauses 1 and 3, with the [proof](../atoms/cat-numbers/cat.numbers.infinite.proof.yaml) |
| `S.t126` | 245–247 | [The predecessor arrow](../atoms/cat-numbers/cat.numbers.predecessor.yaml) and the [proof](../atoms/cat-numbers/cat.numbers.predecessor.proof.yaml). Without the product it is [refuted](../atoms/cat-numbers/cat.numbers.predecessor-always.yaml) by a [witness](../atoms/cat-numbers/cat.numbers.predecessor-always.witness.yaml) |
| `S.n26.0.finord` | 242 | [Everything except infinity](../atoms/cat-numbers/cat.numbers.finite-ordinals.yaml) with the [proof](../atoms/cat-numbers/cat.numbers.finite-ordinals.proof.yaml) |
| `S.n26.2.finset` | 245 | [Problem](../atoms/cat-numbers/x.cat.numbers.finite-sets.yaml) and [solution](../atoms/cat-numbers/x.cat.numbers.finite-sets.solution.yaml). In general, clause 6 of the theorem in the line above |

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
  false is not true. The order with two elements shows that the classifier
  cannot be left out.
* There is a simpler criterion that needs no classifier. A natural numbers
  object is non-trivial if and only if some object has two different points.
* Theorem 125 (1) uses only that the successor of zero is not zero.
* Theorem 125 (2) uses the same, and the product N × N.
* Theorem 126 uses only the product N × N. A category with two objects shows
  that it cannot be left out.

Where our argument differs from the book:

* For Theorem 124 we prove an equivalence. The natural numbers object is
  non-trivial exactly if false is not true.
* For Theorem 125 (1) the book cancels successors with the predecessor, so it
  uses N × N. Our proof does without the product. The shorter way is given at
  the end of the proof.
* That zero is not a successor is proved in the book with the predecessor, and
  by us with a sequence that jumps back to zero.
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
