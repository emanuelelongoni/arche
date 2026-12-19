# Subobject classifiers and power objects in Smith, Introducing Category Theory

The atoms below close places in Chapters 23 to 25 of Peter Smith,
*Introducing Category Theory*, third edition 3.4a (edition code `S`). Pages
are PDF pages. The printed numbers are 18 lower. The atoms were written for
the tickets named here, in our own words. Each one gives this page as its
source.

## Subobject classifiers in any category

Ticket #520. Cluster [cat-classifiers](../clusters/cat-classifiers.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d95`, `S.n24.1.monic-not-source` | 224–226 | [Definition](../atoms/cat-classifiers/cat.classifiers.classifier.yaml), with one set that has two different characteristic functions |
| `S.t112.1`, `S.t112.2` | 226–227 | [Subobjects and their characteristic arrows](../atoms/cat-classifiers/cat.classifiers.matching.yaml), clauses 1, 2 and 4, with the [proof](../atoms/cat-classifiers/cat.classifiers.matching.proof.yaml) |
| `S.n24.2.discriminating` | 226 | [Problem](../atoms/cat-classifiers/x.cat.classifiers.larger-subset.yaml) and [solution](../atoms/cat-classifiers/x.cat.classifiers.larger-subset.solution.yaml). For every category, clause 1 of the theorem in the line above |
| `S.t116.1`, `S.t116.2` | 233–234, 236 | [Uniqueness](../atoms/cat-classifiers/cat.classifiers.unique.yaml), clauses 1 and 2, with a [proof by pasting](../atoms/cat-classifiers/cat.classifiers.unique.proof.yaml) and a [proof from terminal objects](../atoms/cat-classifiers/cat.classifiers.unique.proof-terminal.yaml). For `S.t116.2` also [carrying *true* along an isomorphism](../atoms/cat-classifiers/cat.classifiers.transport.yaml) and its [proof by pasting](../atoms/cat-classifiers/cat.classifiers.transport.proof.yaml), #466 |
| `S.n24.5.choice-of-true` | 233 | [Uniqueness](../atoms/cat-classifiers/cat.classifiers.unique.yaml), clause 3, with sets as example. For graphs, clause 5 of [their classifier](../atoms/cat-classifiers/cat.classifiers.graphs.yaml) |
| `S.t117` | 234–235 | [The source of a generic monic](../atoms/cat-classifiers/cat.classifiers.terminal-source.yaml) and the [proof](../atoms/cat-classifiers/cat.classifiers.terminal-source.proof.yaml) |
| `S.d98`, `S.t119` | 235–236 | [The category of monic arrows](../atoms/cat-classifiers/cat.classifiers.monic-category.yaml) and [a classifier is a terminal object](../atoms/cat-classifiers/cat.classifiers.terminal-monic.yaml), with the [proof](../atoms/cat-classifiers/cat.classifiers.terminal-monic.proof.yaml) |
| `S.t118.1`, `S.t118.2` | 235 | [A classifier forces balance](../atoms/cat-classifiers/cat.classifiers.equaliser.yaml) and the [proof](../atoms/cat-classifiers/cat.classifiers.equaliser.proof.yaml) |

One lemma is used throughout: [three ways to say that an arrow classifies a subobject](../atoms/cat-classifiers/cat.classifiers.test.yaml), with the [proof](../atoms/cat-classifiers/cat.classifiers.test.proof.yaml). It replaces a pullback square
with the condition that an arrow factors through the subobject exactly when its
composite is true.

Where we differ from the book:

* The book speaks of a subobject classifier only in a category with all
  pullbacks. Our definition needs a terminal object only. We name pullbacks
  where they are used, which is for the claim that every arrow is
  characteristic.
* For equivalent subobjects the book carries a pullback along an isomorphism.
  We observe that the same arrows factor through both.
* Two classifiers may have different terminal objects. We show that only one
  isomorphism respects the arrows *true*. From this we read off which points of
  a given object can serve as true.
* For the second part of Theorem 116 the book pastes squares. The proof under
  #466 does the same. In the proof of uniqueness we cancel the isomorphism in
  the lemma above.
* The category of monic arrows needs no pullbacks beyond the squares that are
  its arrows. So we drop the hypothesis that all pullbacks exist.

## False and negation

Ticket #521. Clusters [cat-classifiers](../clusters/cat-classifiers.json) and
[cat-subobjects](../clusters/cat-subobjects.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t108.2` | 220 | [The initial object as a least subobject](../atoms/cat-subobjects/cat.subobjects.least.yaml) and the [proof](../atoms/cat-subobjects/cat.subobjects.least.proof.yaml) |
| `S.d96`, `S.d97`, `S.n24.3.false-set` | 227–228 | [Definition of false and negation](../atoms/cat-classifiers/cat.classifiers.false.yaml), with sets as example |
| `S.t113`, `S.t114` | 228–229 | [True, false and negation](../atoms/cat-classifiers/cat.classifiers.true-and-false.yaml), clauses 3 and 1, with the [proof](../atoms/cat-classifiers/cat.classifiers.true-and-false.proof.yaml) |

Where we differ from the book:

* The book assumes a Cartesian closed category, which makes the arrow 0 → 1
  monic. We assume only that this arrow is monic, and show that then every
  arrow out of 0 is monic.
* We say exactly when true and false agree: when there is an arrow 1 → 0. The
  theorem for Cartesian closed categories follows from this.

**Fault in print.** PDF 228 says that false is defined in a category with a
subobject classifier and an initial object. This is not enough. PDF 227 itself
asks that 0 → 1 be monic and therefore takes a Cartesian closed category.
Definition 97 drops this condition. The claim is
[refuted](../atoms/cat-classifiers/cat.classifiers.false-always.yaml) by a [witness](../atoms/cat-classifiers/cat.classifiers.false-always.witness.yaml): the sets with two marked elements have all
pullbacks, a subobject classifier and both ends, and 0 → 1 is not monic.

## Particular classifiers

Ticket #522. Cluster [cat-classifiers](../clusters/cat-classifiers.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t115.1`, `S.n24.4.set2-points` | 229–230 | [Pairs of sets](../atoms/cat-classifiers/cat.classifiers.pairs.yaml) and the [proof](../atoms/cat-classifiers/cat.classifiers.pairs.proof.yaml). [Problem](../atoms/cat-classifiers/x.cat.classifiers.three.yaml), part (a), and its [solution](../atoms/cat-classifiers/x.cat.classifiers.three.solution.yaml) |
| `S.t115.2`, `S.n24.4.graph-points` | 230–231 | [Graphs](../atoms/cat-classifiers/cat.classifiers.graphs.yaml), clauses 3 and 4, and the [proof](../atoms/cat-classifiers/cat.classifiers.graphs.proof.yaml) |
| `S.t115.3`, `S.n24.4.m2-points` | 231–233 | [Sets with an idempotent](../atoms/cat-classifiers/cat.classifiers.idempotents.yaml), clauses 3 and 4, and the [proof](../atoms/cat-classifiers/cat.classifiers.idempotents.proof.yaml) |
| `S.n24.4.finset`, `S.n24.4.two-set` | 229 | [Some of the sets](../atoms/cat-classifiers/cat.classifiers.some-sets.yaml), clauses 2 to 4, and the [proof](../atoms/cat-classifiers/cat.classifiers.some-sets.proof.yaml). [Pointed sets](../atoms/cat-classifiers/cat.classifiers.pointed.yaml) and the [proof](../atoms/cat-classifiers/cat.classifiers.pointed.proof.yaml) |

Where we differ from the book:

* The book leaves the check for pairs of sets to the reader. We prove it for
  the product of any two categories that have subobject classifiers.
* For graphs and for sets with an idempotent the book gives sketches and leaves
  the last check open. We prove that the characteristic arrow exists and that
  there is only one. For the second part we test with one vertex, with one
  edge, and with one element and its image.
* In the example of a category with a classifier and without exponentials we
  name the countable sets and the pointed sets.

**Fault in print.** PDF 229 gives the sets with at most two members as an
example of a category with a subobject classifier. But Definition 95 asks for
all pullbacks, and the corner 2 → 1 ← 2 has none there. The characteristic
arrows and their squares do exist.

## Categories without a classifier

Ticket #523. Cluster [cat-classifiers](../clusters/cat-classifiers.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.n24.4.pos-top`, `S.n24.4.ring` | 229 | [Categories without a subobject classifier](../atoms/cat-classifiers/cat.classifiers.none.yaml) and the [proof](../atoms/cat-classifiers/cat.classifiers.none.proof.yaml) |
| `S.n24.4.grp` | 229 | [Groups](../atoms/cat-classifiers/cat.classifiers.groups.yaml) and the [proof](../atoms/cat-classifiers/cat.classifiers.groups.proof.yaml) |
| `S.n24.6.no-dual` | 236 | [Quotient classifiers](../atoms/cat-classifiers/cat.classifiers.quotient-classifier.yaml), [categories without one](../atoms/cat-classifiers/cat.classifiers.no-quotient-classifier.yaml) and the [proof](../atoms/cat-classifiers/cat.classifiers.no-quotient-classifier.proof.yaml) |

Where we differ from the book:

* The book says that the category of groups has no classifier and does not prove
  it. Our proof: a classified subgroup is a kernel, and some subgroup is not.
* For rings we show that the truth-value object would have one element, and
  that then the integers and the rational numbers would be equivalent subobjects
  of the rational numbers.
* The book treats the dual notion for sets. We prove that it fails wherever
  every arrow into an initial object is an isomorphism.

**Fault in print.** In the diagram on PDF 236 the corner mark is at the object
Ψ. By the convention that the book introduces for pushouts it belongs at S.

## Power objects

Ticket #524. Cluster [cat-power-objects](../clusters/cat-power-objects.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d99` | 238 | [Definition](../atoms/cat-power-objects/cat.power-objects.power-object.yaml), with sets as example |
| `S.n25.2.points` | 238–239 | [Arrows into a power object match subobjects](../atoms/cat-power-objects/cat.power-objects.matching.yaml), clause 4, and the [proof](../atoms/cat-power-objects/cat.power-objects.matching.proof.yaml) |
| `S.t120` | 239 | [Uniqueness](../atoms/cat-power-objects/cat.power-objects.unique.yaml) and the [proof](../atoms/cat-power-objects/cat.power-objects.unique.proof.yaml), [problem](../atoms/cat-power-objects/x.cat.power-objects.unique.yaml) and [solution](../atoms/cat-power-objects/x.cat.power-objects.unique.solution.yaml) |
| `S.t121` | 239–241 | [From a classifier and exponentials](../atoms/cat-power-objects/cat.power-objects.from-classifier.yaml) and the [proof](../atoms/cat-power-objects/cat.power-objects.from-classifier.proof.yaml) |
| `S.t122.1` | 239, 241 | [The power object of 1](../atoms/cat-power-objects/cat.power-objects.give-classifier.yaml) and the [proof](../atoms/cat-power-objects/cat.power-objects.give-classifier.proof.yaml) |
| `S.t122.2` | 239 | [Exponentials from power objects](../atoms/cat-power-objects/cat.power-objects.give-exponentials.yaml) and the [proof](../atoms/cat-power-objects/cat.power-objects.give-exponentials.proof.yaml), with the [singleton arrow](../atoms/cat-power-objects/cat.power-objects.singleton.yaml) and its [proof](../atoms/cat-power-objects/cat.power-objects.singleton.proof.yaml) |

Where we differ from the book:

* The book does not say that its definition needs products. We ask for the
  products X × Y with Y, and for no others.
* The book matches points with subobjects. We match all arrows X → PY with
  subobjects of X × Y, and show how both sides change with X. The last theorem
  needs this.
* For Theorem 121 we state which products, which exponential and which pullback
  are used.
* For the classifier the book says that the products with 1 can be removed. We
  carry this out. No other limits are needed than a terminal object.
* The book states without a proof that finite limits and power objects give
  exponentials. We prove it. A function is described as a relation with one
  value at each place, and the singleton arrow turns this condition into an
  equation.

**Step missing in print.** The proof of Theorem 121 on PDF 239–241 shows that
the transpose of the characteristic arrow gives a pullback square. It does not
show that no other arrow does. If f gives a pullback square, then pasting shows
that ev ∘ (f × 1) is the characteristic arrow, so f is its transpose. This is
the first half of step 2 of our proof.

## Lean certificates

Every proof, solution and witness written for this page has a `lean:` block with
its declaration and scope. The files are in `lean/Arche/Lessons/Category/`.

| Ticket | Files |
| --- | --- |
| #520 | [Classifiers.lean](../../lean/Arche/Lessons/Category/Classifiers.lean) |
| #466 | [SecondProofs.lean](../../lean/Arche/Lessons/Category/SecondProofs.lean) |
| #521 | [TruthValues.lean](../../lean/Arche/Lessons/Category/TruthValues.lean) |
| #522 | [ClassifierExamples.lean](../../lean/Arche/Lessons/Category/ClassifierExamples.lean) |
| #523 | [NoClassifier.lean](../../lean/Arche/Lessons/Category/NoClassifier.lean) |
| #524 | [PowerObjects.lean](../../lean/Arche/Lessons/Category/PowerObjects.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.
