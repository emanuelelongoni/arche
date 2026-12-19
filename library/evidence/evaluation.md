# What goes on the card?

M020 · [Study the question](../study/evaluation.html) · [Cluster](../clusters/cat-exponentials.json) · [Source map](../sources/S.p164-167.cards.json) · [Certificate](../../lean/Arche/Lessons/Category/Evaluation.lean) · [Public import tests](../../tests/evaluation.lean)

## What changes between the two readings?

The opening key is `M020/S.p164-167/evaluation/identity` under [#183](https://github.com/emanuelelongoni/arche/issues/183).
Smith starts with a two-input calculation, makes the first input
select a function, and repairs the diagram so the reader itself
takes a single pair. We start with the family and ask what remains
when every function selects itself. The first inverse equation makes
a family available. The second tells us that the procedure can recover
the very family we started from. Only then do we insist on uniqueness.

* **At rehearsal** use the two lamp labels and read left to right.
  The page introduces functions, arrows and equality on inputs.
  The short route assumes these, skips the table and removes its
  answer. Both routes introduce ordered pairs and the notation
  A, B, C and E before asking for a rule. The first hint fixes a
  name and the second defines the identity. Neither requires products
  in an abstract category. The triangle uses unchanged second entries.
* **At the boundary** the problem restates the test, so the first
  solution can stay closed. The empty case uses equality on inputs.
  Hint 1 asks about possible disagreement and finite choices.
  The finite proof uses the same two trips on sets. Hint 2 needs
  one name with every possible beat. Hint 3 uses a listing with
  repeats, after the all-off request ensures that a code exists.
  The background cardinality facts are quoted, with teaching still
  open. They are unnecessary for the first challenge.
* **At the logbook** the first hint uses the source of g, the
  second uses ordered pairs. The return through topology is optional.
  No topology is needed to exchange the inputs. No earlier chart is
  presumed and no continuity theorem is invoked. All three text boxes
  support manual comparison, including differently organised answers.
  No readiness or assessment is inferred.

## Check the mathematical route

All Lean names below are in `Arche.Evaluation`. The test file imports
`Arche`. A, B and C may live in independent type universes. Set means
ordinary sets admitting the required products and function sets.
The concrete presentation of the full subcategories uses the
admitted types, ordinary pairs and all functions between them.
The reader equality is pointwise after applying the indicated
component map. There is no assumption of an abstract exponential.

| Passage and draft atoms | Steps in the certificate |
| --- | --- |
| [Lamps](../atoms/cat-exponentials/cat.exponentials.lamps.yaml), [visitor](../atoms/cat-exponentials/cat.exponentials.visitor.yaml) | `rehearsal` and `guest` use false for off. `visitor` checks all six readings, then compares the second beat with each possible row. |
| [Cards](../atoms/cat-exponentials/cat.exponentials.cards.yaml), [identity](../atoms/cat-exponentials/cat.exponentials.identity.yaml) | `U` applies the selected card at the second entry. The definition of `ev` takes `U id`. `identityCard` gives its pointwise value. `K` copies a row. |
| [Two trips](../atoms/cat-exponentials/cat.exponentials.trips.yaml) and [proof](../atoms/cat-exponentials/cat.exponentials.trips.proof.yaml) | `chartTrip` checks every pair through the triangle. `familyTrip` compares cards by function extensionality, then applies it again to names. `identityTrip` specialises this to id without choosing any beat. `trips` collects the conclusions. |
| [Test](../atoms/cat-exponentials/cat.exponentials.test.yaml), [Set](../atoms/cat-exponentials/cat.exponentials.set.yaml), [proof](../atoms/cat-exponentials/cat.exponentials.set.proof.yaml), [challenge](../atoms/cat-exponentials/x.cat.exponentials.challenge.yaml) and [solution](../atoms/cat-exponentials/x.cat.exponentials.challenge.solution.yaml) | `setReader` supplies K(f) by `chartTrip`. The rival’s readings give `sameChart`. Apply K and `familyTrip`. The concrete lead-in and identity discovery use `visitor` and `identityCard` above. |
| [Silence](../atoms/cat-exponentials/cat.exponentials.silent.yaml) | `silent` checks `Silence` at any A by eliminating the missing beat for cards and charts, using the unique card at every name, then evaluating at the sole beat to derive a contradiction. |
| [Finite sets](../atoms/cat-exponentials/cat.exponentials.finite.yaml) and [proof](../atoms/cat-exponentials/cat.exponentials.finite.proof.yaml) | `finiteReader` proves `FiniteTest`. Use Mathlib’s `Pi.finite` on a constant family, then binary product finiteness twice. Restrict `setReader` to each finite source. |
| [Count claim](../atoms/cat-exponentials/cat.exponentials.count.yaml) and [witness](../atoms/cat-exponentials/cat.exponentials.count.witness.yaml) | `countPairs` uses the countable product instance. `countFailure` tests every candidate in `CountObstruction` at PUnit with the chart specified by a sequence. `noListing` obtains a dark code, uses `exists_surjective_nat`, requests the flipped diagonal and derives `clash` at the code’s index. Cases on the signal finish. No assumption that the reader already evaluates functions. |
| [Size facts](../atoms/cat-exponentials/cat.exponentials.sizes.yaml), [practice](../atoms/cat-exponentials/x.cat.exponentials.boundary.yaml) and [solution](../atoms/cat-exponentials/x.cat.exponentials.boundary.solution.yaml) | `boundary_exercise`, in [EvaluationBoundary.lean](../../lean/Arche/Lessons/Category/EvaluationBoundary.lean), assembles these three checks and `noNames`, the case of an empty name set. Only its finite part assumes B, C or the name set finite. The earlier `boundaries` assembles the same three checks for one finite B and C, and its public test expands the predicates. |
| [Log](../atoms/cat-exponentials/x.cat.exponentials.log.yaml) and [solution](../atoms/cat-exponentials/x.cat.exponentials.log.solution.yaml) | `record` swaps before applying U. `logbook` checks the value at (x,z), restores U(g) by swapping back, then applies `familyTrip`. |

The [finite replay](replays/cat.exponentials.cards.sage.json) checks the visitor,
all 16 two-lamp charts in column order and all 16 two-card assignments
in row order. It counts every family that could make each chart.
The arbitrary sets and the infinite failure are Lean results.
The import tests guard the reported axioms. The two trips, uniqueness,
logbook and empty test use `Quot.sound`. The visitor test uses `propext`
and `Classical.choice`. The size arguments report all three. No axiom
is reported for the value of the reader on a pair. This reports
formal dependencies, not minimal logical requirements.

## Neighbours and the return to function spaces

The catalogue’s [arrows](../atoms/cat-products/cat.products.arrows.yaml)
supply composition and extensionality. The [pairing comparison](pair-codes.md)
tests projection equations and can be studied separately.
[Sizes of group products](../atoms/products/grp.products.cardinality-of-products.yaml)
also encounters binary sequences. Its group hypotheses and claim about
a direct sum differ from this impossibility for every countable reader.
No curried-family target was found in the migration crosswalk or pending
citation ledger. The group exponential map has a different type.
No inherited object or pending group work changes here.

For [#260](https://github.com/emanuelelongoni/arche/issues/260) use
[the family question](../study/evaluation.html#family) from Set
or [the point-first log](../study/evaluation.html#point-first)
on returning from [#227](https://github.com/emanuelelongoni/arche/issues/227).
In the log, (A,B,C) becomes (Z,X,Y). The chart used by K must have
domain Z × X even when the record has domain X × Z. The reader takes
the function before the point. In spaces one must specify the set
of continuous maps, its topology, and the topology on the product.
Ask separately which transposes are continuous and where the evaluation
proof needs a compact neighbourhood of the point. Follow the actual
pointwise failure and compact-open argument in M064 before claiming
that return. M020 settles only the set calculation. It neither changes
the product nor supplies a topological adjunction or naturality proof.

## Located work and next questions

Peter Smith, *Introducing Category Theory*, third edition 3.4a.
See the [map](../sources/S.p164-167.cards.json) for the edition digest,
ordered occurrences and coordinates from the top of each physical page.
The occurrence on 169 gives a wider claim than the binary sequence
instance proved here. Since #506 the wider claim is proved in
[countable sets](../atoms/cat-exponentials/cat.exponentials.countable.yaml). The technique on 179–180 supplied the idea
of flipping a diagonal. The general proof is the [fixed point theorem](../atoms/cat-transpose/cat.transpose.fixed-point.yaml).
The lamp questions and logbook are Archē practice. The claims and
challenges of these pages that the [index of Chapters 1 to 26](../index/S/README.md) lists
are held by atoms. The surveys of diagrams and footnotes are not recorded as done.
Prefix each proposed successor below with `M020/<unit>/`.

| Unit and printed pages | Opening use | Further work |
| --- | --- | --- |
| S.p164-167 (146–149) | §18.1(a–b) on 164–165, §18.2 Def. 72 and remarks (i–iii) on 166, §18.3(a)(1–2) on 167. | `pos/monotone` Example (3), the abstract Def. 73, the universe warning and addition in two steps are covered since #505 and #506 ([list](smith-exponentials.md)). The triangle for evaluation in sets and the notation for the evaluation arrow are covered too, see [Chapter 18](../index/S/chapter-18.md). |
| S.p168-171 (150–153) | §18.3(b)(7) on 169 at ℕ and two signals. | `count/arbitrary-base` is covered since #505, #506 and #508 ([list](smith-exponentials.md)): the general Count example, (3–6), (8–9), both routes in §18.4 and Thm 76. |
| S.p172-175 (154–157) | No completion claimed. | `points/transpose` Thms 76–78, Def. 75 with its two conventions and all three parts of Thm 79 are covered since #505 and #507 ([list](smith-exponentials.md)). The dual notion in §18.6 is covered since #527 by [`cat.transpose.co-exponential`](../atoms/cat-transpose/cat.transpose.co-exponential.yaml). |
| S.p176-179 (158–161) | §19.5(a) on 179, set prelude and diagonal move only. | `initial/six-challenges` is covered since #508 and #509 ([list](smith-exponentials.md)): the challenge of Thm 80 with its six parts, degeneracy, names and Thms 81–83. |
| S.p180-181 (162–163) | Backlink to the diagonal in 83 on 179. | `fixed-point/interpretation` The proof and the commentary in §19.5 are covered since #509 ([list](smith-exponentials.md)). The λ-calculus remark in §19.6 is in [`cat.closed.lambda`](../atoms/cat-closed/cat.closed.lambda.yaml), with quoted theorems. |

The slice `M020/S.p164-167/pos/monotone` is covered since #506 by
[ordered sets](../atoms/cat-exponentials/cat.exponentials.ordered-sets.yaml).

## Reproduce

From the checkout root use the [study setup](../study/README.md)
and [shared TauCeti environment](two-point-action.md).
The project import includes the action and Yoneda checks.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/evaluation.test.cjs
python3 tools/source.py S.p164-167.cards
python3 tools/source.py cat.exponentials.count.witness
python3 tools/work.py coverage --edition S --passage S.p164-167 --unit S.p164-167
python3 tools/validate_atoms.py --report
mkdir -p build/dot_sage
DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/cat.exponentials.cards.sage.py
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean --stdin < ../tests/evaluation.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The [coverage record](../../commission/coverage/S.p164-167.cards.json)
indexes the three proof imports at `c5c58bdf`. The same public test also
checks solutions, the witness and the axiom sets outside that count.
All author records remain draft. Independent reconstruction of the
mathematics and certificates, an independent assembled reading and
owner acceptance are separate outstanding decisions.
