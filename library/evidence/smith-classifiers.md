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
| `S.t116.1`, `S.t116.2` | 233–234, 236 | [Uniqueness](../atoms/cat-classifiers/cat.classifiers.unique.yaml), clauses 1 and 2, with a [proof by pasting](../atoms/cat-classifiers/cat.classifiers.unique.proof.yaml) and a [proof from terminal objects](../atoms/cat-classifiers/cat.classifiers.unique.proof-terminal.yaml) |
| `S.n24.5.choice-of-true` | 233 | [Uniqueness](../atoms/cat-classifiers/cat.classifiers.unique.yaml), clause 3, with sets as example |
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
* For the second part of Theorem 116 the book pastes squares. We cancel the
  isomorphism in the lemma above.
* The category of monic arrows needs no pullbacks beyond the squares that are
  its arrows. So we drop the hypothesis that all pullbacks exist.
