# How long is one letter? · M042 · #205

[Try the message](../study/tower-basis.html) directly in a browser.
This guide contains answers. The [cluster](../clusters/tower-basis.json)
is a draft reading of Roman IV, Theorem 1.11 with two finite bases.

## Three ways in

* **From a field.** Assume field arithmetic and finite sums. Open
  the page with “Explain the key” selected and try a candidate ordering. To see why
  zero is enough, visit [the coefficient test](../study/coordinates.html#test).
  There K names any scalar field. On returning, decide first which of
  F and K supplies weights for the row under consideration. Try each
  hint before opening the array. Compare even the zero entry. Check
  your own ordering by distributing, with each weight attached to its
  vector. The reading can end at the two counts.
* **From a basis.** With “I know bases” the explanation of coordinates
  is skipped. Use the same keys or start with [the relay](../study/tower-basis.html#relay).
  For that task 8 is the receiver’s degree. Revisit the message solution
  if the row count itself is unfamiliar. The relay solution links to
  [Roman IV 11.18–19](../study/finite-towers.html). There K(d) denotes a
  particular subfield of a fixed closure of a **finite** base.
  In the relay task K is the proposed intermediate field.
* **From finite fields.** At [the proposal](../study/tower-basis.html#return),
  open the proposal to test whether the same converse survives over ℚ.
  This reveals the earlier relay test. Read the second hint
  for the two quoted results. Assume complex arithmetic and the
  irrationality of √2. Return to the message and find the exact
  multiplication that would lack its intended meaning.

Keep the original tab open. All links to other readings in the lesson
open separately. Closing the other tab preserves the unfinished question
and all writing in the first. Use Tab and Enter on hints, solutions,
evidence and return links. Editing and clearing are local to the page.
No persistence, grading or readiness assessment is supplied. With
scripts off the same disclosures work but browser Find can open answers.

## Printed sequence and scope

The [map](../sources/F.p017-020.tower.json) uses Roman IV, *Field and
Galois Theory* 2.0.0, physical pages from one and vertical positions
in points. The opening unit is `M042/F.p017-020/tower/rows`. Keep the
step order. In the proof, group by the upper vector, prove independence,
expand twice for spanning and count pairs. We write the scalar first
in each product. The two factors commute in E.

| PDF / printed | Demand and status |
| --- | --- |
| 14 / 15 | Three clauses on extension, intermediate field and tower. Use actual inclusions. The cut ends before the continuation on proper steps. |
| 17 / 18 | Scaling and finite degree, beginning at the heading on vector spaces. |
| 18 / 19 | Basis terminology and Theorem 1.11(1–2). The map has distinct positions for the two assertions and for the three parts of the proof. The study page treats finite bases. [Part 1 for arbitrary bases](../atoms/tower-basis/fld.tower.arbitrary-bases.yaml) has its own statement and proof. |
| 24 / 25 and 30 / 31 | For the optional comparison use the divisibility direction of 1.23(3) and the simple-extension degree of 1.35(2). Neither full theorem is delivered here. |
| 204 / [211] | Chapter opener without a displayed folio. The next page shows 212. Theorem 11.2(2) leaves a count to the reader. Here the base size is q. Its expression as a prime power, the first part of 11.2 and the rest of the block remain with M047. |

The messages, contrasting receivers and particular choice of the two
quadratic fields are Archē exercises. No numbered exercise has been
consumed. The array and the note about returning to multiplication are
part of the argument, with the same prerequisites as the calculation.

## Argument and imports

Read the [source](../../lean/Arche/Lessons/TowerBasis.lean) in
`Arche.TowerBasis` and the [public check](../../tests/tower_basis.lean).
F, K and E may inhabit different universes. Algebra maps between
fields represent inclusions and `IsScalarTower` identifies the two
routes out of F. The action `b j • a i` multiplies by the image of
the lower vector in E. Both label types are finite, with no restriction
on whether the first basis vector is one in the general argument.

| Consumer | Checked steps |
| --- | --- |
| [Grid](../atoms/tower-basis/fld.tower.grid.yaml) and [Regroup](../atoms/tower-basis/fld.tower.regroup.proof.yaml) | `key_apply` identifies the basis entries. `regroup` splits a sum over pairs, uses scalar associativity and factors each row. |
| [Independence](../atoms/tower-basis/fld.tower.independent.proof.yaml) | `testZero` applies the finite zero test over K to row sums and then over F to each row. |
| [Spanning](../atoms/tower-basis/fld.tower.spanning.proof.yaml) | `fill` takes the lower coordinates of each upper coordinate. Two basis reconstruction equations recover x. `spanning` uses that family for the full span. |
| [Basis](../atoms/tower-basis/fld.tower.product.proof.yaml) | `key` uses `Basis.mk` with the two results. `product` invokes injectivity of independent families and the constructed basis coordinate equivalence for existence and uniqueness. |
| [Arbitrary bases](../atoms/tower-basis/fld.tower.arbitrary-bases.proof.yaml) | Added for [#319](https://github.com/emanuelelongoni/arche/issues/319) outside the study page. `arbitrary_bases`, in [TowerBasisArbitrary.lean](../../lean/Arche/Lessons/TowerBasisArbitrary.lean), takes any index sets and finitely supported coefficients. It regroups by rows, tests independence over K and then over F, and expands x in finitely many finite rows. |
| [Degree](../atoms/tower-basis/fld.tower.degree.proof.yaml) and [size](../atoms/tower-basis/fld.tower.count.proof.yaml) | `degrees` counts labels of `key` with `Fintype.card_prod`. `countMessages` chooses a finite basis and proves explicit finiteness by injection into the function space. Count that space via the same bijection. |
| [Message](../atoms/tower-basis/x.fld.tower.message.solution.yaml) | `message` reads rows (1,1), (1,−1), (0,1) of the displayed keys by `regroup`, then specialises `degrees` and `countMessages`. No restriction on characteristic. The size conclusions alone assume finite F. The general part uses the four preceding rows. |
| [Necessity](../atoms/tower-basis/fld.tower.obstruction.proof.yaml) and [relay](../atoms/tower-basis/x.fld.tower.relay.solution.yaml) | `obstruction` uses the actual inclusion between intermediate fields, quotes `FiniteDimensional.left` and `.right` and chooses finite step bases. Apply `degrees` and exhibit the upper degree as quotient. `relay` rejects 3 dividing 8 and applies the count twice. No existence of external extensions needs to be assumed as a theorem. The two fields are inputs. |
| [Quadratic](../atoms/tower-basis/fld.tower.quadratic.proof.yaml) | `quadratic` checks the monic annihilator, uses `minpoly.dvd` for the upper bound and `minpoly.two_le_natDegree_iff` for the lower bound. Transfer by `IntermediateField.adjoin.finrank`. |
| [Failure](../atoms/tower-basis/fld.tower.converse.witness.yaml) and [proposal](../atoms/tower-basis/x.fld.tower.proposal.solution.yaml) | `proposal` checks the complex and real square identities, excludes rationality by imaginary part and `irrational_sqrt_two`, uses `quadratic` twice, and exhibits 2 dividing 2. `nonReal` puts the second field inside the real image by minimality and compares imaginary parts at i. The witness includes both finite-dimensionality claims and the infinite base. |

### Boundaries with other work

* M029 #192 supplies [the coefficient test](../atoms/coordinates/lin.coords.test.yaml)
  for finitely supported families. Here every index set for the two
  keys is finite. We invoke this fact through the coordinate equivalence
  of a basis. No general basis existence proof is repeated. The
  [direct sum](../atoms/linear-maps/lin.maps.concatenate.yaml) uses tagged
  summands, which do not give the pairs needed here.
* M047 #210 already uses [the tower law](../atoms/finite-fields/fld.finite.quoted-tower.yaml)
  and [the size formula](../atoms/finite-fields/fld.finite.quoted-cardinality.yaml).
  This supplies proofs at their finite uses. The [existing inclusion proof](../atoms/finite-fields/fld.finite.inclusion.proof.yaml)
  invokes Mathlib for necessity and repeats a Frobenius block for
  sufficiency. It remains unchanged. Our relay only treats one proposed
  inclusion. The [eight-element example](../atoms/finite-fields/fld.finite.eight.yaml)
  also excludes capture by an entire union.
* M075 [compares automorphisms](../study/frobenius.html) on the two
  towers. M076 [changes stages](../study/cofinal-stages.html) in a
  directed diagram. The degree obstruction alone makes no assertion
  about compatible residues, cofinality or cocones. These are optional
  continuations after the M047 repair. The
  [group index calculation](../atoms/cosets/grp.cosets.index-multiplicative.yaml)
  uses cosets. Its labels cannot substitute for field coordinates.

## Continuation under #205

Keep all 15 passage surveys open. Prefix each row’s demand by
`M042/<unit>/`. The table gives a next action per survey and retains
the adjacent claims. Preserve the argument crossing a boundary in
its starting block, with a backlink from the next. Include diagrams,
examples, omitted proofs, all subparts, embedded challenges and answer
occurrences even when the heading is already known.

| Unit | Next demand | Keep in view |
| --- | --- | --- |
| F.p001-004 | edition/front | Title, edition, attribution and classification of preliminary leaves |
| F.p005-008 | preface/assumptions | Series aims, volume prerequisites and notation |
| F.p009-012 | domains/operations | Contents and opening definitions of Chapter 1 |
| F.p013-016 | fields/subfield-test | 1.1–8, characteristic and classification, continuation of tower terminology, polynomials and first root |
| F.p017-020 | tower/support | See inventory below. Arbitrary labels in 1.11(1) are [drafted](../atoms/tower-basis/fld.tower.arbitrary-bases.yaml). Read 1.11(2) for infinite degrees as cardinals. |
| F.p021-024 | composite/monomials | Completion of the compositum description, adjoins, dependence and minimal polynomials including all of 1.23 |
| F.p025-028 | separability/derivative | Multiple roots, extension classes and tower and lifting properties |
| F.p029-032 | simple/remainders | Table 1.2, polynomial representatives and their distinctness, power basis and quotient, remainder of 1.35 and 1.36–39 |
| F.p033-036 | finite/generators | Limitations of simplicity, 1.41, tower of adjoining steps and the full finite generation claims |
| F.p037-040 | algebraic/relative | Radical extensions, algebraic extensions, relative closure, beginning of closures |
| F.p041-044 | closure/construction | Closure existence and consequences, splitting fields and the start of the primitive element argument |
| F.p045-048 | primitive/steps | Complete that argument and the separability uses, then transcendental extensions |
| F.p049-052 | transcendence/generalise | 1.73, exercises 1.1–16 and the answer to 1.4 beginning on PDF 50 |
| F.p053-056 | exercises/relay | Continuation of 1.16, exercises 1.17–29 and their supplied arguments |
| F.p057-060 | exercises/composite | Continuation of 1.29, exercises 1.30–38 and all solution endings |

For the touched block F.p017-020 retain the following separate demands.

* PDF 17, printed 18. Corollary 1.9 on splitting and multiplicities,
  including the family convention and the uniqueness argument, and
  Corollary 1.10 on common roots still require treatment. The heading
  on vector spaces introduces the finite reading here.
* PDF 18, printed 19. Retain the complex and rational function
  examples, the extension convention and span notation, and the
  unrestricted count in 1.11(2). Part (1) for arbitrary labels is
  [drafted](../atoms/tower-basis/fld.tower.arbitrary-bases.proof.yaml).
  The finite proof here does not justify counting arbitrary labels by
  natural numbers. Use cardinal multiplication in the unrestricted count.
* PDF 19, printed 20. Both assertions of 1.12 need arguments. Preserve
  the prime subfield discussion, 1.13 in both characteristics and the
  binomial calculation in 1.14 through PDF 20.
* PDF 20, printed 21. Preserve 1.15 including the finite case, the
  intersection structure (1.16), meet and join conventions, Theorem
  1.17 and the monomial definition. Follow the compositum use into the
  next block.

The 38 independent starts remain `F.x1.1` through `F.x1.38` in
[the edition ledger](../../commission/starts.csv). The next bounded
exercise is `M042/F.x1.3/roots/tower`, PDF 49, printed 50.
Test a square root inside a real cubic extension. Keep the intact
question, identify which irreducibility argument each degree uses,
and check the supplied solution separately. The relay calculation
here cannot give either minimal polynomial.

A different question worth isolating is
`M042/F.p017-020/existence/divisors`. Given only a finite extension
and a divisor of its degree, must **some** intermediate field have
that degree? This changes the quantifier over the candidate. Seek
a quartic with no quadratic intermediate field and compare with
the fixed finite-field setting. Budget a separate construction
and a proof excluding every candidate, possibly via the later Galois
correspondence. No verdict on that question follows from our pair
of quadratic fields. Check live claims and the corrected successors
of 11.19 before picking up any continuation.

## Reproduce the checks

Use the [study setup](../study/README.md) for Playwright. From the
repository root run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/tower-basis.test.cjs tests/coordinates.test.cjs tests/finite-towers.test.cjs tests/cofinal-stages.test.cjs tests/frobenius.test.cjs
python3 tools/source.py F.p017-020.tower
python3 tools/source.py fld.tower.independent.proof
python3 tools/source.py fld.tower.converse.witness
python3 tools/work.py coverage --edition F --passage F.p017-020
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/tower-import.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/tower_basis.lean
lake env lean --stdin < ../build/tower-import.lean
```

Writer checks used an isolated copy of the pinned dependency cache.
Lean 4.37.0-rc1, Mathlib `6ebcce37335b`, TauCeti `1ecb9b509a56`.
The project and both TauCeti targets built with integration through
`e043838b`. The [eight scoped imports](../../commission/coverage/F.p017-020.tower.json)
record the proof and target files at `30238bc7`. All 12 distinct linked
declarations passed the generated catalogue import and the dedicated
test checked the main types and selected proof dependencies. The four
printed axiom sets are `propext`, `Classical.choice` and `Quot.sound`.
This is a classical formalisation. A direct finite coordinate calculation
does not establish any foundational claim about choice. There was no
separate finite replay. M047’s finite experiments have their own scope.

The edition fingerprint matched the supplied file. The public map
works without it. The graph and anchors passed. The catalogue reports
31 drafts, eight proofs with eight exact targets, 31 records with
named prerequisites and six reasoned links. Three practice tasks have
solutions. In the edition report one more passage is partial and three
more tasks are drafts. No exercise starts or release states changed.
The initial run passed all 222 Python tests after updating the edition
totals. After integrating through `ec9c026c`, the proposal now requires
only the degree notation and the two fields. The verdict remains linked
to its occurrence and witness. Hint 2 explains the polynomial terminology.
All 45 affected Python tests passed. The eight import fingerprints
still match. This repair did not change or rebuild the Lean proofs.
The 39 offline browser tests passed, including narrow keyboard use with
and without scripts, a wide direct entry, both cross-subject returns,
the optional continuations and file-level evidence inspection.
Independent mathematical review of the proposed revision, an independent
reading of the assembled route and owner acceptance remain open.
