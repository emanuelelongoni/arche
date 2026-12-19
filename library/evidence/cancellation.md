# What can we cross out?

[Try the file](../study/cancellation.html) · [Try Set](../study/cancellation.html#sets)
· [Try one round trip](../study/cancellation.html#split)
· [Cluster](../clusters/cat-cancel.json) · [Source map](../sources/S.p084-087.cancel.json)
· [Lean](../../lean/Arche/Lessons/Category/Cancellation.lean) · [Import](../../tests/cancellation.lean)

## Reading the tests

Start cold with the filing rule, skip the composition reminder, or enter
from the [integer slips](../study/round-trips.html#prediction). A file is
represented by its status alone. We do not model changing its contents.
The clerks use arbitrary parallel arrows of the stated category. Restricting
their choices to actual moves is decisive.

The [arrow convention](../atoms/cat-products/cat.products.arrows.yaml)
supplies composition, the identity laws, function equality and the meaning
of an isomorphism. The filing exercise asks for the two tests before naming
them. The Set task repeats them in full. At the endpoint task, reuse just
the [terminal definition](../atoms/cat-products/cat.products.empty.yaml).
The [identity triangles](../study/opposite.html#dual) in M015 give a
separate test of existence and uniqueness. Their objects are arrows in
slice and coslice categories. Those proofs are optional. A reverse arrow
in the original category would be a different demand from taking a star
in the [opposite category](../atoms/cat-square/cat.square.opposite.yaml).

The last question changes the subject back to integers. Know how to
double an integer and subtract two entries of a pair. The reader p is
M013’s g and M015’s r. The writer s is M013’s f. The slip example uses
only functions, without the addition law in [M013](../atoms/cat-arrows/cat.arrows.slips.solution.yaml).
The [two further writers](../atoms/cat-square/cat.square.return.solution.yaml)
in M015 are optional examples, absent from this proof. There is no
assumption that a prior exercise has been attempted. Contrast the
[earlier group criterion](../atoms/cat-arrows/cat.arrows.reversible.yaml)
with the general loop proof. The group criterion asks about bijective
homomorphisms. The present argument requires only one identity equation
and concludes epicity. Neither the inherited group IDs involving
epimorphism counts nor their pending references supply a general
cancellation proof.

Each problem atom records the two hints and where their inputs enter.
Compare your own answer with the worked argument. A proof offered in
a different form receives no automatic verdict. The four notes and
open disclosures are local to the tab and disappear on reload. Keep
the tab open when visiting another question or a source file. Native
disclosures also work without scripts, when browser Find can open answers.

## Proof map

In `Arche.Cancellation`, Lean writes g followed by f as `g ≫ f`, where
the reader writes f ∘ g. The category of the order on Bool represents
D by false and S by true. An arrow is the lifted proposition that its
source is at most its target. The two-clerk tests are Mathlib’s
`Mono.right_cancellation` and `Epi.left_cancellation` in that order.
Set is modelled by `Type u`, with every function allowed and u arbitrary.
Colour labels blue and gold are false and true in a universe lift of
Bool. The singleton and empty probes also live at the chosen universe.

| Question or claim | Argument to inspect |
| --- | --- |
| [Filing laws](../atoms/cat-cancel/cat.cancel.moves.proof.yaml) | `moveLaws` takes the outer inequality by transitivity. The two unit equations and associativity use uniqueness between fixed endpoints, as supplied by the preorder representation. |
| [Two tests and failure](../atoms/cat-cancel/cat.cancel.balance.witness.yaml) | `filing` splits on the unknown start and end. Use the corresponding wait in the possible case. `noReturn` reads an arrow as the impossible inequality. An inverse would supply such an arrow, so applying balancedness to the exhibited mono and epi fails. This is also the entire [filing solution](../atoms/cat-cancel/cat.cancel.file.solution.yaml). |
| [Before](../atoms/cat-cancel/cat.cancel.injective.proof.yaml) and [after](../atoms/cat-cancel/cat.cancel.surjective.proof.yaml) | `monoSet` evaluates at every input and then constructs both singleton jobs. `epiSet` reaches a point of disagreement, then compares constant blue with the image colouring at a missed value and on all inputs. Both directions use ordinary function equality via `TypeCat.homEquiv`. The latter argument is classical, including deciding membership in the image. |
| [Return](../atoms/cat-cancel/cat.cancel.set.proof.yaml) and [empty cases](../atoms/cat-cancel/cat.cancel.edges.proof.yaml) | `balancedSet` obtains preimages from the epi test and recovers every input by the mono test. Lean extracts the function with choice. The mathematical choice is unique. This does not address splitting arbitrary surjections. `emptyCases` distinguishes the two targets and uses `noEmptyTarget` on the impossible reverse direction. [Set practice](../atoms/cat-cancel/cat.cancel.sets.solution.yaml) assembles these arguments in `setPractice`. |
| [Order](../atoms/cat-cancel/cat.cancel.statuses.proof.yaml), [empty set](../atoms/cat-cancel/cat.cancel.empty.proof.yaml), [singleton](../atoms/cat-cancel/cat.cancel.singleton.proof.yaml) | `orderEnds` presents the two waits and the two uses of sealing and excludes both reverse roles. `initialSet` and `terminalSet` construct and force the functions, then test against the empty type and the singleton respectively. They use Definition 38 literally, asking for exactly one arrow for every object. `endpointPractice` packages all three [answers](../atoms/cat-cancel/cat.cancel.ends.solution.yaml). |
| [Loop proof](../atoms/cat-cancel/cat.cancel.loop.proof.yaml) | `loop` takes arbitrary object and morphism universes. Insert the identity at B, substitute the section equation, reassociate, substitute the composite equation, then undo the first three steps. The public import checks the inferred epi test at arbitrary Z and deliberately rejects `g ≫ s`. This is a type error when Z is unrestricted. |
| [Retraction](../atoms/cat-cancel/cat.cancel.retraction.proof.yaml) and [its converse](../atoms/cat-cancel/cat.cancel.monic-splits.witness.yaml) | Both are in [their own file](../../lean/Arche/Lessons/Category/Retractions.lean), under `Arche.Lessons.Category.Retractions`. `retraction` takes `identityMonic` and `firstFactor` in turn. `monicWithoutRetraction` finds every arrow into D, then excludes an arrow back. `emptyDomain` is the separate case in Set. |
| [Practice](../atoms/cat-cancel/cat.cancel.split.solution.yaml) | `slips` translates the identity and the values on (4, 7) and 3 from `Arche.RoundTrips.slips`, applies `loop` with the reader first in the epi test and transports failure of the other identity. Returning to the file, `noReturn` rules out such a section there. |

## Source and relay

M016 under [#179](https://github.com/emanuelelongoni/arche/issues/179)
and [#170](https://github.com/emanuelelongoni/arche/issues/170).
Opening key `M016/S.p084-087/cancellation/two-statuses`. The 39 draft
records under `cat.cancel` belong to one passage map. Positions in points
from the page top and the edition SHA-256 were checked against Peter
Smith, *Introducing Category Theory*, third edition 3.4a. The table gives
physical PDF pages with printed pages in parentheses. The same toy example
appears in Chapters 8 and 9. The status names, clerks, practice and direct
loop argument are Archē’s. Reporting one argument does not discharge every
printed alternative or the survey of a passage.

Since issue #466 the claims, examples and reader questions on these pages that
the [index of Chapters 1 to 26](../index/S/README.md) lists are held by atoms. The
index names the atom and gives the status of each. The task keys below are kept
as names of places.

| Passage | Opening use and named continuation |
| --- | --- |
| S.p084-087 (66–69) | Definitions 29–31, Theorems 12–15 for Set. `M016/S.p084-087/cancellation/composite` on 87 is covered: Theorem 16 is in [`cat.cancel.monic-rules`](../atoms/cat-cancel/cat.cancel.monic-rules.yaml) and [`cat.cancel.epic-rules`](../atoms/cat-cancel/cat.cancel.epic-rules.yaml), with the direct and the dual argument, and note 5 is set in [a problem](../atoms/cat-duality/x.cat.duality.epic-rules.yaml). The special arrowheads are in [`cat.cancel.decorations`](../atoms/cat-cancel/cat.cancel.decorations.yaml). The epic half for Grp is proved since #480 in [`cat.group.epis`](../atoms/cat-group/cat.group.epis.yaml). The monic half for Grp, which is also Theorem 5, is in [`cat.cancel.monic-groups`](../atoms/cat-cancel/cat.cancel.monic-groups.yaml), the one for Pos in [`cat.cancel.monic-by-points`](../atoms/cat-cancel/cat.cancel.monic-by-points.yaml), and Theorems 12 and 14 for any category of functions in [`cat.cancel.by-underlying-function`](../atoms/cat-cancel/cat.cancel.by-underlying-function.yaml). |
| S.p088-091 (70–73) | Complete Definition 31. Theorem 18(1) supplies the result for a left inverse, with our own direct proof. First example in (2), empty exception in Theorem 19(1), section terminology in Definitions 32–33. The [monic half](../atoms/cat-cancel/cat.cancel.retraction.yaml) is drafted for #352 by the author's deduction via Theorem 16, with the [two-object witness](../atoms/cat-cancel/cat.cancel.monic-splits.witness.yaml) against its converse. The epic half is in [`cat.cancel.loop`](../atoms/cat-cancel/cat.cancel.loop.yaml) and [`cat.cancel.epic-splits`](../atoms/cat-cancel/cat.cancel.epic-splits.yaml). Theorem 17, the even integers, the two readings of Choice, Theorem 20 and the retraction of the punctured plane are covered too, see [Chapter 8](../index/S/chapter-8.md). |
| S.p092-095 (74–77) | Failure in §9.1, Definitions 34–35 and Set. `M016/S.p092-095/balance/preorder` changes the relation on a fixed pair. The inclusion of ℕ in ℤ among monoids is covered since #481 by [`cat.group.nat-int`](../atoms/cat-group/cat.group.nat-int.yaml). The general poset version, Theorems 21–24, Definition 36, the examples and the discussion of identifying isomorphic objects are covered, see [Chapter 9](../index/S/chapter-9.md). |
| S.p096-099 (78–81) | Initial and terminal functions on 99, continuing onto 100. The image factorisation and its uniqueness for sets are covered since #482 by the atoms of [smith-subobjects.md](smith-subobjects.md). Theorem 25, the comparison of factorisations and the groupoids of §9.5 are covered, see [Chapter 9](../index/S/chapter-9.md). Groups as categories in §9.5(a) are drafted in the [one-object map](../sources/S.p060-063.one-object.json) for #349. |
| S.p100-103 (82–85) | Definition 38, Set example and specialisation of (3) to our order. `M016/S.p100-103/endpoint/unique` proves Theorems 28–29. Null objects, Theorem 29, Theorem 30 and the number of ends are covered since #491 in [`cat-terminal`](../clusters/cat-terminal.json). The preorders and the other examples are in [`cat-ends-examples`](../clusters/cat-ends-examples.json), and the remarks on elements in [`cat-points`](../clusters/cat-points.json). |
| S.p104-107 (86–89) | `M016/S.p104-107/elements/separator` is covered. Definitions 41, 43 and 44 are in the [separator map](../sources/S.p104-107.separator.json). Since #493 Definitions 42 and 45 and Theorems 31–33 are in [`cat-points`](../clusters/cat-points.json). Since #491 the initial separator and the arrows to an initial object are in [`cat-terminal`](../clusters/cat-terminal.json). |

The surveys of diagrams, attributions and notes in the six blocks are not recorded
as done. No new issue, claim or completion is implied.

## Replay

Open the HTML directly or use the [preview setup](../study/README.md).
The source resolver accepts an optional `--copy "$PDF"` for an exact private
edition. No private source is needed for the public reading or tests.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/cancellation.test.cjs tests/round-trips.test.cjs tests/opposite.test.cjs
python3 tools/source.py cat.cancel.balance.witness
python3 tools/source.py S.p084-087.cancel
python3 tools/work.py coverage --edition S --unit S.p084-087
python3 tools/work.py coverage --edition S --passage S.p100-103
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/cancellation.lean
```

Writer checks use an isolated copy of the pinned dependency cache and Lean
4.37.0-rc1. Only `propext`, `Classical.choice` and `Quot.sound` are allowed
by the import guard. The direct loop theorem uses no axioms. The finite
examples are proved in Lean. No separate computational replay is claimed.
Dependency checks help detect substitutions. Independent mathematical,
source and assembled teaching readings, and owner acceptance, remain open.
