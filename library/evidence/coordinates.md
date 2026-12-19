# Can you recover the mix? · Roman I · M029 · #192

[Open the question offline](../study/coordinates.html) from a checkout.
Keep this guide closed until you have tried the tasks. It contains answers.

* **Cold entry.** Assume rational arithmetic. Record the two settings
  for the same signal, compare them, then test the third slider.
  The two hints leave the recovery calculation to you. A different
  silent setting is welcome. Test it by adding up both channel totals.
* **Known vector space laws.** Choose “I know vector addition” and
  [try the coefficient test](../study/coordinates.html#test).
  No earlier mix is needed. The extra calculation and choice step
  are separate disclosures. Read as far as the two implications for
  a natural stopping point. To revisit inclusion, open the four bags in
  the choice disclosure and return to the chain in the original tab.
* **Transfer.** Start fresh at [the infinite track](../study/coordinates.html#track).
  No choice or earlier desk setting is assumed. Try [a slip with no desk
  name](../study/coordinates.html#return), then open the hillside in a
  separate tab and close it to return to the same slip. The hill changes
  what a relation obstructs. A redundant direction can constrain a
  proposed reading. No arbitrary assignment on a redundant list is
  promised.
* Notes belong to the open page. They can be edited and cleared. There
  is no persistence after reload or grading. Compare solutions yourself.
  Native disclosures work without scripts, though browser Find can open
  answers in that mode. With scripts the contents leave the searchable
  document until requested.

## Sources and scope

Roman, *Abstract Algebra*, volume 1, *Linear Algebra* 2.2.0. Public
records include the edition fingerprint, first-page vertical position
in points, reading order and original contributions. For each of the
following keys, append the indicated demand and route to the unit under
M029. All are partial readings. Counts and exercise ownership are unchanged.

| Unit and demand | Physical / printed | Reading |
| --- | --- | --- |
| [L.p013-016/indices/family](../sources/L.p013-016.labels.json) | 15 / 2 | Chapter 0, indexed families. Values may repeat. |
| [L.p049-052/settings/subtract](../sources/L.p049-052.settings.json) | 49–50 / 37–38, 67 / 55, 71 / 59, 73 / 61 | Linear combinations, essential sameness, span, 1.57 and 1.67(1–2). The proof here compares settings directly. No claims about a full formal quotient by Roman's rewrites. Clauses 3 and 4 of 1.67 are in [a later section](#recognising-a-basis-from-either-side). |
| [M029/L.p073-076/desks/read](../sources/L.p073-076.desks.json) | 74 / 62 | 1.69(1) supplies the usual directions in the plane. The mixer, spare slider, return and rational data are Archē’s. |
| [L.p073-076/tracks/position](../sources/L.p073-076.pulses.json) | 74 / 62 | 1.69(3), with rational entries, starting at index zero. We supply the position argument in the full space of sequences. |
| [L.p073-076/existence/maximal](../sources/L.p073-076.existence.json) | 73–75 / 61–63, 447 / 447, 453 / 453 | 1.66, 1.71 and Appendix B. Keep chains nonempty. Use the strong set-family form of the principle cited in B.8. No proof of the equivalence with choice or claim of necessity for a particular calculation. |

Roman’s 1.67 uses a nonempty set of nonzero vectors. For that comparison
keep one label per distinct vector. Roman also discards terms with vector
zero. An arbitrary indexed test retains the coefficient of a zero vector
and separates two labels even if their values agree. Archē allows the empty
family in the zero space. Roman excludes it before 1.71. The general
coefficient test and the extension proof use Archē’s convention throughout.

## Reconciliation and proof map

Compared with the catalogue, crosswalk and pending targets at the local
integration through `92ab048d`, the [cluster](../clusters/coordinates.json)
keeps the existing [subset basis](../atoms/linear/grp.linear.vector-space-basis.yaml)
and [basis existence](../atoms/order/grp.order.basis-exists.yaml)
intact. The [group proof](../atoms/order/grp.order.basis-exists.proof-maximal-independent-set.yaml)
restricts the poset to sets containing the initial one and proves the
adjoining lemma. Here we start in the larger poset, use Zorn above J
and quote just one implication of the adjoining test.
The group statement includes further conclusions. No whole-record
certification of it follows. The [Zorn statement](../atoms/order/grp.order.zorn-for-set-families.yaml)
is used solely for the optional existence argument.

The integrated [M030 survey](../study/basis-extension.html#survey)
uses (1, 0), (0, 1), (1, 1) and asks about linear readings. Here the
spare desk uses (1, 0), (1, 1), (1, −1) and asks about coefficients.
[M030’s broader coordinate record](../atoms/linear-maps/lin.maps.coordinates.yaml)
also assumes laws for adding and scaling coordinates, the unit coordinates
of basis vectors and reconstruction. The test here supplies uniqueness
and existence for arbitrary families satisfying both hypotheses. Those
extra laws, the concatenation theorem and trace remain separate. The common
vector space laws are [already live](../atoms/linear-maps/lin.maps.vector-laws.yaml).

Use [the module](../../lean/Arche/Lessons/Linear/Coordinates.lean), namespace
`Arche.Coordinates`, with [the public import](../../tests/coordinates.lean).

| Draft consumer | Named steps and proof scope |
| --- | --- |
| [Mixer](../atoms/coordinates/x.lin.coords.mix.solution.yaml) | `readOld`, `channels` and `separate` force settings. `recover` checks both formulas and uniqueness, `recording` specialises the model, recording and silence. [The witness](../atoms/coordinates/lin.coords.spare.witness.yaml) uses `spareWitness` to check all three sliders, the surjection, the nontrivial relation and the actual collision. `mix` assembles them. |
| [Both directions](../atoms/coordinates/lin.coords.test.proof.yaml) | `settings` uses Mathlib’s range of `linearCombination` for span and `linearIndependent_iff` for the zero test. `subtract` pads all three supports before distributing. Reverse by comparing with the zero setting. `span_settings`, in [SpanCoordinates.lean](../../lean/Arche/Lessons/Linear/SpanCoordinates.lean), applies `settings` to the family inside its span, the form of Roman's Theorem 1.65(1–2). Index, field and space universes are independent. |
| [Both bases](../atoms/coordinates/lin.coords.desks.proof.yaml) | `pairSum` and `pairTest` label the ordered pair by true then false, put the entries back in a finitely supported family and read any competitor at both labels. `bothBases` uses the computed recoveries. |
| [Empty convention](../atoms/coordinates/lin.coords.empty.proof.yaml) | `emptyDesk` applies the same test to a subsingleton space and no indices. |
| [Choice](../atoms/coordinates/lin.coords.between.proof.yaml) | [Gather](../atoms/coordinates/lin.coords.gather.proof.yaml) uses the directed finite-subset lemma on a nonempty chain, then independence on each finite part. `between` takes chain unions, invokes `zorn_subset_nonempty`, then quotes `LinearIndepOn.id_insert` for the [adjoining step](../atoms/coordinates/lin.coords.adjoin.yaml). Maximality forces coverage of A. Span closure finishes. |
| [Infinite track](../atoms/coordinates/x.lin.coords.track.solution.yaml) | `solo` includes the absent-index case. `independent` listens for zero, `tracks` proves both implications using the proposed entries themselves, and `missed` picks an absent index against each possible representation. `track` combines the three results. |
| [Loose label](../atoms/coordinates/x.lin.coords.slip.solution.yaml) | `labelsMatter` holds the settings fixed, computes both signals and proves their inequality. |

## Recognising a basis from either side

Added for [#404](https://github.com/emanuelelongoni/arche/issues/404), outside the
study page. These atoms close the unit `RG.n1.bases-extreme` of the
[index of Roman's *Group Theory*](../index/RG/README.md), where the two facts are
stated without proof. They also cover clauses 3 and 4 of Theorem 1.67 in Roman's
*Linear Algebra*, PDF 73, which is stated for nonempty sets of nonzero vectors.

| Atoms | Scope |
| --- | --- |
| [Minimal spanning sets](../atoms/coordinates/lin.coords.minimal.yaml) | Both directions for every subset of every vector space, and the zero space. The proof leaves out one vector of a relation. |
| [Maximal independent sets](../atoms/coordinates/lin.coords.maximal.yaml) | The same scope. The proof cites the [adjoining step](../atoms/coordinates/lin.coords.adjoin.yaml). The printed proof in *Linear Algebra* shows that a basis is maximal by way of minimal spanning sets. Ours writes down the relation directly. |

One [Lean file](../../lean/Arche/Lessons/Linear/ExtremalBases.lean) certifies both proofs,
with the zero space.

## Continuation under #192

Preserve the 27 passage surveys and 50 exercise starts. Nothing here
closes an entire block or a numbered exercise. For each row below prefix
the next demand by `M029/<unit>/`. Continue adjacent proofs, examples,
diagrams, supplied answers, informal questions and all subparts under
their own keys. Check intervening claims before taking any one.

| Unit | Next demand | Retain |
| --- | --- | --- |
| L.p001-004 | edition/front | Title, imprint and series preface |
| L.p005-008 | preface/volume | Aims, reading order and assumed background |
| L.p009-012 | preface/choice | The second Zorn use, reading questions and contents |
| L.p013-016 | background/bezout | Contents, multiplicity, integer and polynomial tools beyond labels |
| L.p017-020 | matrix/operations | Entry rules and special matrices |
| L.p021-024 | matrix/determinant | Matrix identities and determinant background |
| L.p025-028 | partitions/classes | Equivalence and partitions. The two directions of Theorem 0.22 (PDF 29–30) are [matched](source-matches.md) to an existing atom |
| L.p029-032 | quotient/invariant | Quotient examples and transition to canonical forms |
| L.p033-036 | invariant/complete | Distinguish an invariant from a full classification |
| L.p037-040 | structures/carrier | End of preliminaries and start of Part I |
| L.p041-044 | operations/laws | Unary and binary operations, algebraic structures and examples |
| L.p045-048 | vectors/axioms | Fields and the vector space axioms, including zero cases |
| L.p049-052 | expressions/quotient | Roman’s formal rewrite relation, well-defined evaluation and subspaces |
| L.p053-056 | subspaces/lattice | Operations on subspaces and examples |
| L.p057-060 | sums/external | Union tests and external direct sums |
| L.p061-064 | sums/internal | Levels of disjointness, internal decompositions and uniqueness. The analogy with the integers 2, 3, 4 (PDF 62) is drafted in `ring.coprime.false-converse` (#318) |
| L.p065-068 | complements/choice | Complement construction, representation and smallest-span proof |
| L.p069-072 | minimal/redundancy | Minimal spanning sets, zero-vector conventions and 1.57 in full. The equivalence of bases with minimal spanning sets of the whole space is drafted in [minimal](../atoms/coordinates/lin.coords.minimal.yaml) (#404) |
| L.p073-076 | existence/finite | Finite invitation following 1.71, remaining clauses of 1.66 and 1.68 (1.67 is complete with #404), examples, corollary and start of dimension |
| L.p077-080 | dimension/exchange | Compare spanning and independent sets, isolate infinite cases |
| L.p081-084 | dimension/scalars | Field dependence and spaces of functions |
| L.p085-088 | matrix/kernel | Row, column and null spaces, complexification and 1.1–3 |
| L.p089-092 | adjoining/repair | 1.4–36, with all subparts and the 1.7 scope check below |
| L.p439-442 | cardinality/comparison | Appendix A, equipotence and cardinal comparisons |
| L.p443-446 | order/maximal | Partial orders, bounds and extrema |
| L.p447-450 | order/lattices | Background to B.8, lattices, isomorphisms and links to B.9 |
| L.p451-454 | order/intersections | Chains, antichains, B.1–8, B.10–11 and B.14. Recheck B.9 at its existing owner. The closure from intersections is drafted for [subspaces](../atoms/subspace-closure/lin.closure.least.yaml) (#296, [map](../sources/L.p451-454.closure.json)). Theorems B.12 and B.13, on meets and joins, are matched with [an older theorem](../atoms/foundations/grp.foundations.intersection-closed-family-is-complete-lattice.yaml) in the [source matches](source-matches.md) (#310). Union structures and the closing remarks on topologies, sigma-algebras and convex sets remain |

A next independent task is `M029/L.x1.7/adjoining/repair`.
Compare the condition on the extra vector in 1.66(1), PDF 73,
with exercise 1.7, PDF 89, printed 77. Test the case of a vector
already in the set. Preserve the printed demand and check both
directions of any repaired test. This reading quotes only the implication
from outside the span. It does not settle the exercise.

Another continuation is `M029/L.p073-076/existence/finite`, PDF 75
at the invitation after the main proof. Preserve J and work with a
finite spanning A without appealing to the maximal principle. The
mixer calculation covers two explicit pairs and does not discharge
this request. [L.xB.9](../sources/L.xB.9.json) already has an
[order comparison](order-return.md) with the other editions. Count its
start once and keep that existing solution separate from the present
chain argument.

## Reproduce the checks

Use [the study preview setup](../study/README.md) for the Playwright
dependencies. From the repository root run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/coordinates.test.cjs tests/basis-extension.test.cjs tests/order-return.test.cjs
python3 tools/source.py lin.coords.test
python3 tools/source.py lin.coords.spare.witness
python3 tools/source.py L.p073-076.existence
python3 tools/work.py coverage --edition L --passage L.p049-052
python3 tools/work.py coverage --edition L --passage L.p073-076
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/coordinates-import.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/coordinates.lean
lake env lean --stdin < ../build/coordinates-import.lean
```

Writer checks at `727e0306` used an isolated copy of the pinned cache,
Lean 4.37.0-rc1, Mathlib `6ebcce37335b` and TauCeti `1ecb9b509a56`.
The project, both TauCeti targets, the public import and the generated
catalogue check passed. The catalogue links 14 distinct declarations
in the module, including the witness and solutions. Ten proof imports
are fingerprinted in the passage reports. The dedicated test checks
the exposed types, selected proof dependencies and axioms. The printed
axioms of the combined solutions are `propext`, `Quot.sound` and
`Classical.choice`. This is a classical formalisation. The claim that
the desk calculation uses only rational arithmetic describes the
mathematical argument. The Lean checks do not establish that its
foundations are choice-free.
There was no separate finite replay.
The public import passed again at `0d56f075` and `9ba92bd3`, after the paragraph on the span
was added to the proof of the basis test. `span_settings` compiles in its
own file and is not part of that import test.

The later integration through `f2009fc2` adds unrelated imports.
The formal results above retain their actual build revision.
All five source maps resolved against the supplied copy. Fourteen
printed starting positions were checked against individual lines.
The cluster has 36 draft atoms, 10 proofs with exact targets, 34 records
with named prerequisites and six reasoned links. The graph and anchors
passed. All 210 Python tests passed. After refining the two example
locators the ten affected Python tests passed again.
The 21 affected offline browser tests passed, including
keyboard use at 320 pixels with and without scripts. The source and
coverage tests check the ownership of the ten imports. Independent
mathematical review, an independent assembled reading and owner
acceptance remain open.
