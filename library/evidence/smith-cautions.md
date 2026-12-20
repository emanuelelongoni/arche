# Cautions and connections in Smith, Introducing Category Theory

The atoms below close short remarks in Chapters 2 to 24 of Peter Smith,
*Introducing Category Theory*, third edition 3.4a (edition code `S`). Pages
are PDF pages. The printed numbers are 18 lower. The atoms were written for
ticket #527, in our own words. Each new one gives this page as its source.
They stand in the clusters of the results that they concern.

| Unit | PDF | Atoms |
|---|---|---|
| `S.n2.1.objects-relative` | 25–26 | [What can be an element of a group?](../atoms/cat-arrows/cat.arrows.any-things.yaml) |
| `S.n2.4.background-functions` | 31–32 | [What the laws for homomorphisms rest on](../atoms/cat-arrows/cat.arrows.background.yaml) |
| `S.n2.8.up-to-isomorphism` | 36–37 | [Who is "the" Klein four-group?](../atoms/cat-iso/cat.iso.the-klein-group.yaml), the philosophical views quoted |
| `S.n4.2.kuratowski` | 48 | [One function, many codes](../atoms/cat-size/cat.size.graph-codes.yaml), clause 2, [codes by numbers and by sets](../atoms/cat-pairing/cat.pairing.number-codes.yaml) and [what is inside a Kuratowski pair](../atoms/cat-pairing/cat.pairing.kuratowski.yaml) |
| `S.n4.2.pure-functions` | 51 | [A theory of functions that does not begin with sets](../atoms/cat-arrows/cat.arrows.pure-functions.yaml), quoted as a programme |
| `S.n8.1.decorations` | 87 | [Decorated arrows](../atoms/cat-cancel/cat.cancel.decorations.yaml) |
| `S.n9.3.identify` | 95–96 | [May we treat isomorphic objects as one?](../atoms/cat-iso/cat.iso.identify.yaml) |
| `S.n11.1.kuratowski` | 109 | [What is inside a Kuratowski pair](../atoms/cat-pairing/cat.pairing.kuratowski.yaml), [proof](../atoms/cat-pairing/cat.pairing.kuratowski.proof.yaml) |
| `S.n11.3.unary-only` | 113 | [Two arguments in one](../atoms/cat-pairing/cat.pairing.two-arguments.yaml), [proof](../atoms/cat-pairing/cat.pairing.two-arguments.proof.yaml) |
| `S.n14.6.tensor-product` | 141 | [Another product of graphs](../atoms/cat-product-examples/cat.product-examples.box-product.yaml), [proof](../atoms/cat-product-examples/cat.product-examples.box-product.proof.yaml) |
| `S.n18.6.co-exponentials` | 173 | [Co-exponential](../atoms/cat-transpose/cat.transpose.co-exponential.yaml), [theorem](../atoms/cat-transpose/cat.transpose.co-exponential-laws.yaml), [proof](../atoms/cat-transpose/cat.transpose.co-exponential-laws.proof.yaml) |
| `S.n19.6.lambda` | 180–181 | [The lambda calculus in a Cartesian closed category](../atoms/cat-closed/cat.closed.lambda.yaml), the theorems quoted |
| `S.n20.2.not-exponentials` | 185 | [Limits and exponentials do not give each other](../atoms/cat-limits/cat.limits.exponentials-apart.yaml), [proof](../atoms/cat-limits/cat.limits.exponentials-apart.proof.yaml), [the comparison](../atoms/cat-limits/cat.limits.common-ground.yaml) |
| `S.n20.6.common-ground` | 191 | [Limits, colimits, exponentials and subobjects compared](../atoms/cat-limits/cat.limits.common-ground.yaml). For the slip in print [the false claim](../atoms/cat-transpose/cat.transpose.factors-once.yaml), [witness](../atoms/cat-transpose/cat.transpose.factors-once.witness.yaml) |
| `S.n22.0.not-limits` | 206 | [The same comparison](../atoms/cat-limits/cat.limits.common-ground.yaml), [limits and exponentials do not give each other](../atoms/cat-limits/cat.limits.exponentials-apart.yaml) |
| `S.n23.1.order` | 216–217, 225 | [What a chosen "true" can see](../atoms/cat-subobjects/cat.subobjects.monics-first.yaml), [proof](../atoms/cat-subobjects/cat.subobjects.monics-first.proof.yaml) |
| `S.n24.6.quotient-objects` | 236 | [Quotient object](../atoms/cat-coequalisers/cat.coequalisers.quotient-object.yaml), [epic arrows and coequalisers as quotients](../atoms/cat-coequalisers/cat.coequalisers.quotients-compared.yaml), [proof](../atoms/cat-coequalisers/cat.coequalisers.quotients-compared.proof.yaml) |

## Faults in print

* **PDF 109, clause (ii′).** The text says that the members of a Kuratowski
  code of m and n are not the members of the pair, and gives the reason for m
  only. For n it can fail. If n = {m}, then n is a member of the code. With
  the usual sets for numbers this happens for m = 0 and n = 1. Our theorem
  says exactly when it happens, and names the assumption that no set is a
  member of itself.
* **PDF 191.** The text can be read as saying that f factors through
  evaluation by a unique arrow A × B → K^B × B. Uniqueness holds only among
  the arrows h × 1. A witness in sets shows this.

PDF 185 says that exponentials are evidently not limits. This is right about
the definition. But in sets the object K^B, with the evaluations at the
members of B, is a limit, namely a product of copies of K. We say this, and we
show by two categories that limits and exponentials do not give each other.

## Where our treatment differs from the book

* Most of these places are remarks without an argument. Where a remark has
  mathematical content we state a theorem and prove it.
* For co-exponentials the book says that reversing the arrows is not enough.
  We prove what happens if one does only that, and we determine the
  co-exponentials in the category of sets. The book gives no example.
* For the order of definitions in §23.1 the book says that truth values have to
  come after subobjects. We prove what another choice of "true" would give in
  sets.
* For quotient objects the book prefers coequalisers without giving a reason.
  We add an epic arrow of monoids that is not a coequaliser.
* For the laws of homomorphisms we add arrows with labels, where composition
  is not associative although no law of groups has changed.

## Quoted, with the sources that were opened on 19 December 2026

* Structuralism, the identity problem and the replies: E. Reck and
  G. Schiemer, *Structuralism in the Philosophy of Mathematics*, Stanford
  Encyclopedia of Philosophy, revised 17 September 2025, Sections 1.2, 1.3, 2.1 and
  2.3
  (<https://plato.stanford.edu/entries/structuralism-mathematics/>).
* The typed lambda calculus: S. Abramsky and N. Tzevelekos, *Introduction to
  Categories and Categorical Logic*, Sections 1.6.3 to 1.6.6
  (<https://arxiv.org/abs/1102.1313>). For the exact correspondence with
  Cartesian closed categories: J. C. Baez and M. Stay, *Physics, Topology, Logic
  and Computation: A Rosetta Stone*, Section 4.2, which reports the theorem of
  Lambek and Scott (<https://arxiv.org/abs/0903.0340>).
* The products of graphs: W. Imrich, slides of a talk at Bled, 2011
  (<https://www.tbi.univie.ac.at/Bled/Slides11/imrich.pdf>), for the
  definitions and the pictures, and Wikipedia, *Tensor product of graphs*
  (<https://en.wikipedia.org/wiki/Tensor_product_of_graphs>), for the other
  names.

Not opened, and cited only as others report them: the article by Scott, the
book of Lambek and Scott, the book of Imrich and Klavžar, and the papers of
Burgess and Keränen. That the categorial product is not the one of most
interest to graph theorists is given as Smith's remark.
The category of sets in a set theory with a universal set was treated for
ticket #506, in [Which sets?](../atoms/cat-exponentials/cat.exponentials.universe.yaml).

## Lean certificates

The theorems, the witness and the examples with mathematical content have a
`lean:` block with its declaration and scope. The files are in
`lean/Arche/Lessons/Category/`.

| Atoms | File |
|---|---|
| Kuratowski's codes, two arguments in one | [PairCodesAsSets.lean](../../lean/Arche/Lessons/Category/PairCodesAsSets.lean) |
| Co-exponentials, and the false claim on factorisation | [CoExponentials.lean](../../lean/Arche/Lessons/Category/CoExponentials.lean) |
| All others | [Cautions.lean](../../lean/Arche/Lessons/Category/Cautions.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. No certificate covers what is quoted from other sources, the notation for
monic and epic arrows, and the paragraphs of explanation that only cite
other atoms.
