# Equalisers and coequalisers, written for Smith's Introducing Category Theory

The index of Peter Smith's *Introducing Category Theory* lists places whose
mathematics the library held only for sets, only inside another proof, or not
at all. The atoms below close some of them. They are Archē's own work for the
tickets named here, in our own words. Each atom gives this page as its source.
Pages are physical PDF pages of the edition coded `S`. The printed number is
18 lower.

## Equalisers in any category

Ticket #502.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.d68` | 155 | [Having all equalisers](../atoms/cat-equalisers/cat.equalisers.all.yaml) |
| `S.t68.1` | 159 | [Equal arrows, and preorders](../atoms/cat-equalisers/cat.equalisers.equal-pair.yaml), [problem](../atoms/cat-equalisers/x.cat.equalisers.parallel.yaml) (a) |
| `S.t68.2` | 159–160 | [Equalisers in a group](../atoms/cat-equalisers/cat.equalisers.group.yaml), [problem](../atoms/cat-equalisers/x.cat.equalisers.parallel.yaml) (b) |
| `S.t69.1` | 159–160 | [held before](../atoms/cat-pullback/cat.pullback.cancel.yaml), now with a [problem](../atoms/cat-equalisers/x.cat.equalisers.parallel.yaml) (c) |
| `S.t69.2` | 159–160 | [An epic equaliser is an isomorphism](../atoms/cat-equalisers/cat.equalisers.epic.yaml), [problem](../atoms/cat-equalisers/x.cat.equalisers.parallel.yaml) (d) |
| `S.t70`, `S.n23.1.subset-limit`, `S.n24.1.equaliser` | 159–161, 216, 224 | [Every subset is an equaliser](../atoms/cat-equalisers/cat.equalisers.subset.yaml), [problem](../atoms/cat-equalisers/x.cat.equalisers.subset.yaml) |
| `S.n17.4.image-in-subset` | 161 | [problem](../atoms/cat-equalisers/x.cat.equalisers.subset.yaml) (a), and step 2 of the [proof](../atoms/cat-equalisers/cat.equalisers.subset.proof.yaml) |
| `S.n16.1.constant-not-enough`, `S.n16.1.mini-challenge` | 150 | [When the kernel is as small as possible](../atoms/cat-forks/cat.forks.exact-kernel.yaml), [problem](../atoms/cat-forks/x.cat.forks.exact-kernel.yaml) |

Where we differ from the book:

* For an equaliser of two arrows the book shows that epic implies isomorphism.
  Its argument passes through the equality of the two arrows. We state this
  as a third equivalent condition.
* For preorders the book shows that the identity arrow equalises an arrow with
  itself. We add the converse: if the identity arrow equalises a pair, the
  two arrows are equal.
* The book proves the result on subsets for inclusions in Chapter 17, and for
  any injection in Chapter 24. We prove the second, and read the first from
  it. The same argument has been in the library as steps 1 to 3 of a
  [proof](../atoms/cat-cues/cat.cues.classifier.proof-equaliser.yaml) about
  classifiers.
* The book leaves the question about the kernel open on page 150, and returns
  to it on pages 152 and 153. Its answer is the universal fork, whose map has
  the right kernel. That is enough and not necessary. We give the full answer:
  the map on classes has to be injective.
* For the constant map the book says that its kernel is in general too large.
  We say when it is not: there must be at most one class.

## Coequalisers in any category, for groups and for spaces

Ticket #504.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.d70`, `S.d71` | 162 | [Cofork and coequaliser](../atoms/cat-coequalisers/cat.coequalisers.coequaliser.yaml) |
| `S.n17.5.unique` | 163 | [Unique up to a unique isomorphism](../atoms/cat-coequalisers/cat.coequalisers.unique.yaml) |
| `S.n17.5.epic` | 163 | [Coequalisers are epic](../atoms/cat-coequalisers/cat.coequalisers.epic.yaml) |
| `S.n17.6.grp` | 163 | [Coequalisers of groups](../atoms/cat-coequalisers/cat.coequalisers.groups.yaml), with an [example](../atoms/cat-coequalisers/cat.coequalisers.groups-and-sets.yaml). By the route of the book, under #466: [a coequaliser of groups is a quotient](../atoms/cat-coequalisers/cat.coequalisers.groups-quotient.yaml) and the [proof](../atoms/cat-coequalisers/cat.coequalisers.groups-quotient.proof.yaml) |
| `S.n17.6.top` | 163 | [Coequalisers of spaces](../atoms/cat-coequalisers/cat.coequalisers.spaces.yaml), [problem](../atoms/cat-coequalisers/x.cat.coequalisers.spaces.yaml) |

Where we differ from the book:

* The book leaves out the arguments for uniqueness and for epic arrows, as the
  duals of earlier ones. We write them out. For uniqueness we cancel the two
  epic arrows. The book's argument for equalisers uses instead that an
  equaliser factors through itself only by an identity arrow.
* For groups the book starts from a given coequaliser and says that it is a
  quotient by a congruence. The proof under #466 does this, and adds a step
  that the book omits (see below). The book does not say that a coequaliser
  exists, or which congruence it is. For this we construct one with the normal
  closure, and then identify every coequaliser with it.
* The example that compares groups with sets is ours.
* For spaces the book asks a question and gives no answer.

*Fault in print.* PDF 163, §17.6(b), concludes that Q is a quotient of Y with
respect to the congruence of a coequaliser q. It cites Theorem 9 (PDF 36), which gives this
for the image of q only. It also has to be shown that q is
surjective. Clause 2 for groups does this. Step 2 of the proof under #466 does
it without a construction: q factors through its image, and the only factor of
q through itself is the identity.

## Lean certificates

Every proof and solution above has a `lean:` block with its declaration and scope.
So have the two definitions, for their examples, and the example that compares
groups with sets. The files are in `lean/Arche/Lessons/Category/`.

| Ticket | File |
| --- | --- |
| #502 | [Equalisers.lean](../../lean/Arche/Lessons/Category/Equalisers.lean), and [ExactKernel.lean](../../lean/Arche/Lessons/Category/ExactKernel.lean) for the kernel question |
| #504 | [Coequalisers.lean](../../lean/Arche/Lessons/Category/Coequalisers.lean) |
| #466 | [SecondProofs.lean](../../lean/Arche/Lessons/Category/SecondProofs.lean) |

The declarations use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. They use neither Mathlib's limits nor its quotient topology.
