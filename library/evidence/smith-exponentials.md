# Exponentials and Cartesian closed categories in Smith, Introducing Category Theory

The atoms below close places in Chapters 18 and 19 of Peter Smith,
*Introducing Category Theory*, third edition 3.4a (edition code `S`). Pages
are PDF pages. The printed numbers are 18 lower. The atoms were written for
the tickets named here, in our own words. Each one gives this page as its
source.

We write f♯ for the transpose of f, where the book puts a tilde over f, and
g♭ for ev ∘ (g × 1).

## Transposing, uniqueness, and a terminal base or exponent

Ticket #505. Cluster [cat-transpose](../clusters/cat-transpose.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d73` | 166 | [Transposes, having all exponentials](../atoms/cat-transpose/cat.transpose.all.yaml) |
| `S.n18.2.i-recover`, `S.n18.2.ii-evaluation`, `S.t77` | 166, 172 | [Transposing is a bijection](../atoms/cat-transpose/cat.transpose.correspondence.yaml), clauses 1, 2 and 1, with the [proof](../atoms/cat-transpose/cat.transpose.correspondence.proof.yaml) |
| `S.t74` | 169–170 | [Uniqueness](../atoms/cat-transpose/cat.transpose.unique.yaml) and the [direct proof](../atoms/cat-transpose/cat.transpose.unique.proof-direct.yaml) |
| `S.d74` | 170 | [Parameterised arrows](../atoms/cat-transpose/cat.transpose.parameterised.yaml), and clause 1 of the next theorem for the laws |
| `S.t75` | 170 | [An exponential is a terminal object](../atoms/cat-transpose/cat.transpose.terminal.yaml), clause 2, with the [proof](../atoms/cat-transpose/cat.transpose.terminal.proof.yaml) |
| `S.n18.4.second-proof` | 170 | The [proof of uniqueness from terminal objects](../atoms/cat-transpose/cat.transpose.unique.proof-terminal.yaml) |
| `S.t76.1`, `S.t76.2` | 171–172 | [Two exponentials that always exist](../atoms/cat-transpose/cat.transpose.trivial.yaml) and the [proof](../atoms/cat-transpose/cat.transpose.trivial.proof.yaml) |
| `S.t78` | 172 | [Exchanging the two inputs](../atoms/cat-transpose/cat.transpose.exchange.yaml) and the [proof](../atoms/cat-transpose/cat.transpose.exchange.proof.yaml) |
| `S.n18.5.global-elements` | 172 | [The points of an exponential](../atoms/cat-transpose/cat.transpose.points.yaml) and the [proof](../atoms/cat-transpose/cat.transpose.points.proof.yaml) |

Where our argument differs from the book:

* The book shows that transposing is injective and surjective. We name the
  inverse and check both composites. We add the rule for a new parameter
  (clause 3), which the laws of exponents need.
* The book says that an exponential is a terminal object of the category of
  parameterised arrows. We also state the converse, and that the isomorphisms
  of that category are the isomorphisms of C between its objects. The book
  leaves this last step, and the check of the laws, to the reader.
* For the exponent 1 the book first builds the arrow into C × 1 and then
  reads off the transpose. We write the condition on the transpose as an
  equation with the projection of A × 1 to A, and cancel this projection.
* The book gives the rule for exchanging the inputs in one sentence. We write
  out both maps.

## Exponentials in particular categories

Ticket #506. Cluster [cat-exponentials](../clusters/cat-exponentials.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.n18.1.addition` | 164 | [Addition, one number at a time](../atoms/cat-exponentials/cat.exponentials.addition.yaml) |
| `S.n18.3.none` | 167 | [Categories without exponentials](../atoms/cat-exponentials/cat.exponentials.none.yaml) |
| `S.n18.3.1-nf` | 167 | [Which sets?](../atoms/cat-exponentials/cat.exponentials.universe.yaml), quoted |
| `S.n18.3.3-pos` | 167–168 | [Ordered sets](../atoms/cat-exponentials/cat.exponentials.ordered-sets.yaml) and the [proof](../atoms/cat-exponentials/cat.exponentials.ordered-sets.proof.yaml) |
| `S.n18.3.4-graph` | 168 | [Graphs](../atoms/cat-exponentials/cat.exponentials.graphs.yaml) and the [proof](../atoms/cat-exponentials/cat.exponentials.graphs.proof.yaml) |
| `S.n18.3.5-m2` | 168 | [Sets with an idempotent](../atoms/cat-exponentials/cat.exponentials.idempotents.yaml) and the [proof](../atoms/cat-exponentials/cat.exponentials.idempotents.proof.yaml) |
| `S.n18.3.6-prop` | 168 | [The conditional](../atoms/cat-exponentials/cat.exponentials.entailment.yaml) and the [proof](../atoms/cat-exponentials/cat.exponentials.entailment.proof.yaml), from [preorders](../atoms/cat-exponentials/cat.exponentials.preorder.yaml) and their [proof](../atoms/cat-exponentials/cat.exponentials.preorder.proof.yaml) |
| `S.n18.3.7-count` | 169 | [Countable sets](../atoms/cat-exponentials/cat.exponentials.countable.yaml) and the [proof](../atoms/cat-exponentials/cat.exponentials.countable.proof.yaml) |
| `S.n18.3.8-top` | 169 | [Core-compact spaces](../atoms/cat-exponentials/cat.exponentials.core-compact.yaml), [exponentiable spaces](../atoms/cat-exponentials/cat.exponentials.spaces.yaml), quoted, and the [rational numbers](../atoms/cat-exponentials/cat.exponentials.rationals.yaml) with their [proof](../atoms/cat-exponentials/cat.exponentials.rationals.proof.yaml) |

Where our argument differs from the book:

* The book states the results on graphs and on sets with an idempotent without
  proof. We prove both, directly from the definitions.
* For sentences the book argues with the rules for the connectives. We use
  what the connectives mean in a structure, and get the result from a theorem
  on every preorder with greatest lower bounds.
* For countable sets the book says that the set of all functions is
  uncountable and that nothing smaller will do. The second part is the one
  that needs an argument. We prove it for every countable candidate, every
  infinite countable B and every K with two or more members. We also settle the
  cases in between: B finite and K countable, and K with at most one member.
* The book gives no example of a category without exponentials at this place,
  and no space that is not core-compact. Both examples are ours.

Two results are quoted. The sources were opened on 19 December 2026.

* Exponentiable means core-compact: M. Escardó and R. Heckmann, *Topologies on
  spaces of continuous functions*, 2001, Theorem 5.3
  (<https://martinescardo.github.io/papers/newyork.pdf>).
* Sets in NF: M. R. Holmes on the FOM list, 30 April 1999
  (<https://fomarchive.ugent.be/1999-April/003077.html>), which is the note the
  book refers to, and Section 3.2 of T. Forster, A. Lewicki and A. Vidrine,
  *Category theory with stratified set theory*
  (<https://www.dpmms.cam.ac.uk/~tef10/lewickinonce26_5.pdf>). McLarty's paper
  was not opened. It is cited as these authors report it. For NFU we
  report what Holmes says and what the book uses: the usual construction is
  not available. The stronger statement, that no other construction works, is
  quoted for NF only.

## Cartesian closed categories and the laws of exponents

Ticket #507. Cluster [cat-closed](../clusters/cat-closed.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d75`, `S.n19.1.variation` | 174 | [Cartesian closed category](../atoms/cat-closed/cat.closed.category.yaml), and [nonempty sets](../atoms/cat-closed/cat.closed.nonempty-sets.yaml) to separate the two definitions |
| `S.t79.1` | 174–175 | [Isomorphic exponents](../atoms/cat-closed/cat.closed.same-exponent.yaml) and the [proof](../atoms/cat-closed/cat.closed.same-exponent.proof.yaml) |
| `S.t79.2` | 174–176 | [A power of a power](../atoms/cat-closed/cat.closed.power-of-power.yaml) and the [proof](../atoms/cat-closed/cat.closed.power-of-power.proof.yaml) |
| `S.t79.3` | 174 | [A power of a product](../atoms/cat-closed/cat.closed.power-of-product.yaml) and the [proof](../atoms/cat-closed/cat.closed.power-of-product.proof.yaml) |
| `S.n19.0.examples`, `S.n19.3.one` | 174, 177 | [Examples](../atoms/cat-closed/cat.closed.examples.yaml), clauses 1 to 5 and clause 6, with the [proof](../atoms/cat-closed/cat.closed.examples.proof.yaml) |

One [problem in three parts](../atoms/cat-closed/x.cat.closed.laws.yaml) sets the
third law and the check for the category with one arrow, as the book does.

Where our argument differs from the book:

* For the first law we use the book's two arrows, and write the calculation
  with transposes in place of a tower of triangles.
* For the second law the book gives an outline. We construct both arrows and
  check both composites. The step that the outline leaves out is that
  regrouping three factors is compatible with a change of the first one.
* The book leaves the third law to the reader. The proof is ours.
* The three laws are proved whenever the exponentials in them exist, in a
  category with binary products. No terminal object is needed.
* The example of nonempty sets is ours. The terminology of other authors is
  taken from the book's footnote on PDF 174. We did not open their texts.
* The terminal objects of the five examples are named in our proof. The book
  does not discuss them here. For sentences it has to be assumed that the
  language has at least one sentence.

## Initial objects in Cartesian closed categories

Ticket #508. Cluster [cat-closed](../clusters/cat-closed.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.t80.1`, `S.t80.2` | 176 | [Products and powers with an initial object](../atoms/cat-closed/cat.closed.initial.yaml), clauses 1 and 2, with the [proof](../atoms/cat-closed/cat.closed.initial.proof.yaml) |
| `S.t80.3`, `S.t80.4` | 176–177 | [Arrows into and out of an initial object](../atoms/cat-closed/cat.closed.strict.yaml), clauses 1 and 2, with the [proof](../atoms/cat-closed/cat.closed.strict.proof.yaml) |
| `S.t80.5`, `S.t81` | 176–178 | [The collapse](../atoms/cat-closed/cat.closed.collapse.yaml) with the [proof](../atoms/cat-closed/cat.closed.collapse.proof.yaml), and the definition of [degenerate](../atoms/cat-closed/cat.closed.degenerate.yaml) |
| `S.t80.6`, `S.n18.3.9-grp`, `S.n18.5.grp-fails` | 169, 172, 176–177 | [A null object forbids most exponentials](../atoms/cat-closed/cat.closed.null-object.yaml) with the [proof](../atoms/cat-closed/cat.closed.null-object.proof.yaml) |
| `S.n19.2.no-initial` | 176 | [A category without an initial object](../atoms/cat-closed/cat.closed.no-initial.yaml) |

The six challenges of Theorem 80 are set in one
[problem](../atoms/cat-closed/x.cat.closed.initial.yaml) with a
[solution](../atoms/cat-closed/x.cat.closed.initial.solution.yaml).

Where our argument differs from the book:

* The book derives that groups and pointed sets are not Cartesian closed from
  the collapse. We count points instead, as the book does for groups on PDF
  172. This gives more: it names pairs of objects without an exponential. Our
  solution of the problem follows the book.
* Theorem 81 is one of the implications in our theorem on the collapse. We
  prove that every object becomes initial, and read off the rest.
* The example without an initial object is ours. The book gives none.

**A fault in print, PDF 177.** The definition of a degenerate category is
satisfied by the category without objects, which is not Cartesian closed. Our
definition asks for at least one object.

## Names, and the fixed point theorem

Ticket #509. Cluster [cat-transpose](../clusters/cat-transpose.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d77`, `S.n19.4.correspondence` | 178 | [The name of an arrow](../atoms/cat-transpose/cat.transpose.name.yaml), and [the points of an exponential](../atoms/cat-transpose/cat.transpose.points.yaml) with the [proof](../atoms/cat-transpose/cat.transpose.points.proof.yaml) |
| `S.t82` | 178–179 | [Using a name](../atoms/cat-transpose/cat.transpose.name-value.yaml) with the [proof](../atoms/cat-transpose/cat.transpose.name-value.proof.yaml), and the [problem](../atoms/cat-transpose/x.cat.transpose.name-value.yaml) |
| `S.t83` | 179–180 | [Lawvere's fixed point theorem](../atoms/cat-transpose/cat.transpose.fixed-point.yaml) and the [proof](../atoms/cat-transpose/cat.transpose.fixed-point.proof.yaml) |
| `S.n19.5.cantor-set`, `S.n19.5.cantor-from-fixed-points` | 179–180 | [Cantor's theorem for functions](../atoms/cat-transpose/cat.transpose.cantor.yaml) and the [proof](../atoms/cat-transpose/cat.transpose.cantor.proof.yaml) |
| `S.n19.5.yanofsky` | 180 | [The scheme](../atoms/cat-transpose/cat.transpose.diagonal-scheme.yaml) with the [proof](../atoms/cat-transpose/cat.transpose.diagonal-scheme.proof.yaml), and its [three uses](../atoms/cat-transpose/cat.transpose.diagonal-uses.yaml) |

Where our argument differs from the book:

* The book assumes a Cartesian closed category throughout. We assume binary
  products, a terminal object and the one exponential that occurs.
* For Theorem 82 the book pastes two diagrams. We move the name out of the
  pairing and use the definition.
* In the proof of Theorem 83 the book computes the second value of f at a from
  the formula that recovers f from its name, and uses Theorem 58. We use
  Theorem 82 instead, so the inverse of the projection does not appear.
* For sets the book speaks of a permutation without fixed points. We use an
  explicit function that need not be a permutation. It works for every set
  with two members and needs no choice.
* The book says that the three diagonal arguments share one scheme, and refers
  to Yanofsky. We state and prove the scheme for sets, and show how the three
  arguments fit. What has to be known about formal theories is quoted from
  N. Yanofsky, *A universal approach to self-referential paradoxes,
  incompleteness and fixed points*, 2003
  (<https://arxiv.org/abs/math/0305282>), opened on 19 December 2026. That provability respects provable equivalence is not discussed there. We name the two properties of provability from which it follows, and assume them. For Tarski's theorem Yanofsky uses a fixed point, and we read the scheme backwards.
  Lawvere's paper of 1969 was not opened.

**A fault in print, PDF 179.** In the proof of Theorem 82 the second leg of the
displayed wedge, labelled with the composite of the identity of A and the
point, is printed with target C. The target is A, as the diagram above it
shows.

## Lean certificates

Every proof and solution above has a `lean:` block with its declaration and scope.
So have the definitions and the examples with claims that can be checked. The
files are in `lean/Arche/Lessons/Category/`.

| Ticket | File |
| --- | --- |
| #505 | [Transposes.lean](../../lean/Arche/Lessons/Category/Transposes.lean) |
| #506 | [ExponentialExamples.lean](../../lean/Arche/Lessons/Category/ExponentialExamples.lean), [CountableExponentials.lean](../../lean/Arche/Lessons/Category/CountableExponentials.lean) and [CoreCompact.lean](../../lean/Arche/Lessons/Category/CoreCompact.lean) |
| #507 | [CartesianClosedLaws.lean](../../lean/Arche/Lessons/Category/CartesianClosedLaws.lean) |
| #508 | [InitialInClosed.lean](../../lean/Arche/Lessons/Category/InitialInClosed.lean) |
| #509 | [FixedPoints.lean](../../lean/Arche/Lessons/Category/FixedPoints.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. They use neither Mathlib's exponentials nor its Cartesian closed
categories, and neither its fixed point lemma nor its Cantor lemmas.

Three things have no certificate: the quoted theorem on exponentiable spaces,
the note on sets in NF and NFU, and what is said about formulas and provability
in the note on the three diagonal arguments.
