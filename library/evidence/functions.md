# Can I send you just the rows?

[M096 · #260](https://github.com/emanuelelongoni/arche/issues/260) ·
[Cluster](../clusters/top-exponential.json) ·
[Build the reading](../../tools/function_reading.py) ·
[Lean](../../lean/Arche/Lessons/FunctionSpace.lean) ·
[Public import tests](../../tests/functions.lean)

The key is `M096/M096.q05/exponential-laws/ordinary-products`. The two
entrances share a question about recovering joint motion. Is knowing the
readings at fixed positions enough? And if a row is itself a point in a
space, which reader does the desired correspondence force on us?

Run `python3 tools/function_reading.py` from the repository root.
Open `build/study/functions.html` offline in the same checkout. Rebuild
after changing a passage. Keep the tab open to retain your writing.
No account, private edition or persistent storage is used. Without
scripts the answers open with Enter but browser Find may expose them.

## Which way in?

* **Neighbourhoods** (`#rectangle`). Try choosing the two open sides.
  The first hint uses inverse images. The second explicitly supplies the
  [shrinking theorem](../atoms/top-family/top.family.shrink.yaml).
  At `#transpose` take a log to a family, then take a family to a log.
  At `#audit` delete local compactness. Inspect *Shrink* in the
  [rectangle proof](../atoms/top-family/top.family.evaluate.proof.yaml).
  The continuity of f still supplies the open set and the
  [tube argument](../atoms/top-family/top.family.split.proof.yaml)
  still works on any compact K offered with the test. The step
  choosing a compact closure inside that open set has lost an input.
  Restore the hypothesis and use *Assemble the adjunction*.
* **Adjunction** (`#adjunction`). Attempt the whole family-to-log
  criterion with any topology on H. The first hint only asks to vary
  the parameter space. The second uses the product criterion at the
  pair. The [identity proof](../atoms/top-exponential/top.exponential.identity.proof.yaml)
  gives both directions. The optional rehearsal supplies the function
  notation. The shorter logbook starts at `#point-first` and uses
  equality of functions on inputs. Return to `#proposal`. At
  `#diagonal` try pointwise convergence, with the fixed and moving
  tests of [M064](family.md). The first hint asks for two kinds of
  slices and the second introduces a ratio. The
  [new witness](../atoms/top-exponential/top.exponential.pointwise.witness.yaml)
  exchanges the inputs. Return to the family test or try the
  compact-open rectangle before taking the two trips.
* **Direct** (`#together`). The Set question pairs a setting-first
  chart F with rows b before asking which checks carry over to Top.
  Its two pointwise calculations use `Evaluation.chartTrip` and
  `Evaluation.familyTrip` with Z, X and Y in the roles of A, B and C.
  A reader who can already apply both continuity results can skip
  the earlier prose. Alternatively, visit the chart (`#cards`) or
  logbook (`#point-first`), then follow *Back to my wiring* to
  `#bridge`. The first hint asks for one value. The second
  prompts evaluation followed by conversion and taking rows. In
  [the solution](../atoms/top-exponential/x.top.exponential.assembly.solution.yaml)
  a family is called a and a log is called g. The set logbook uses
  g and L for these, respectively. In the new proof L is the product
  functor and R acts on readings. The parameter appears first on the
  Set chart, second on our log. Those changes of letters and order do
  not require a previous visit.
* **New display** (`#rewire`). Try the two changes before revealing
  the solution. Hint 1 asks which value feeds which map. Hint 2 gives
  the composites and the real line hypotheses. Use *Practise with
  translations* and return to `#display`. An answer using a direct
  polynomial calculation can check the final value but leaves the
  requested two constructions and naturality to explain. Try
  *What can I tell from the rows?* and return to `#box` or
  `#proposal`. Compare other solutions by hand. No automatic judgement
  or independent transfer credit follows from seeing either problem.

The [M002 reader](../study/README.md) supplies the page style and
answer protection. The builder includes the actual
[Set rehearsal and logbook](../study/evaluation.html) from #183 and
[rectangle, two directions, sensor and translations](../study/family.html)
from #227. The underlying problems and certificates retain their IDs.
Local anchors give a way back even when scripts are off. These are
authored paths, without inferred readiness or cross-version persistence.

## Source correspondence

The printed uses have their own public records. The B maps use the
source assignment M064. The new comparison and practice are M096.
Passage maps preserve the source fingerprints and geometry.

* [Smith, third edition 3.4a](../sources/S.p164-167.cards.json),
  §18.1(b), PDF 165, printed 147, second diagram at y = 460.1,
  then §18.2, PDF 166, printed 148, Definition 72 and comment (ii)
  at y = 255.3 and 495.5. The diagram has the parameter first.
  [M020](evaluation.md) supplies both Set calculations, including the
  exchange needed to recover a family from a point-first log.
* [Bradley, Bryson and Terilla, §5.1](../sources/B.p090-093.adjunction.json),
  PDF 91, printed 92, Definition 5.1. Use D(LX, Y) and C(X, RY) as in
  equation (5.1). The line below the two hom-functors reverses the
  category letters in the prose. Both categories here are Top, so
  the distinction disappears. The calculation of both functor laws,
  the explicit two changes and the wire are Archē contributions.
* [§5.6, Lemma 5.1](../sources/B.p098-101.identity.json), PDF 101–102,
  printed 102–103. We start with the authors’ second direction. The
  [earlier map](../sources/B.p102-105.family.json) retains the
  restricted use of the forward direction, Definition 5.4 and Theorems
  5.5–6. Our new use on PDF 105, printed 106, starts at the conclusion
  after Theorem 5.6. For the finite-cover and shrinking results see
  the Tube Lemma, Definition 2.7 and Theorem 2.19, pp. 51–52.
* The scope boundary is §5.7, PDF 111, printed 112. Compare the
  product warning at y = 430.8 and mapping space at y = 491.5 before
  Theorem 5.14. In that discussion the authors distinguish the old
  Top product from the CGWH product and use k-ification. Those
  conventions are reported for comparison only. No categorical change,
  product comparison theorem or stronger homeomorphism of mapping
  spaces is proved here.

## Check the proof routes

In `Arche.FunctionSpace`, a space is a type with a topology and a
Top arrow is a bundled continuous function. Ordinary products use
the product topology. Mathlib’s default topology on continuous maps
is compact-open. We make an arbitrary topology or the topology
induced from the full product explicit when departing from it.
The hom-set formulation works directly with continuous maps. To
read it in a single category fix a common type universe. The
individual constructions also allow different universes.

| Argument | Lean route |
| --- | --- |
| [Identity test](../atoms/top-exponential/top.exponential.identity.proof.yaml) | `identityTest` chooses the identity with parameter space H. The iff quantifies over the universe of H, large enough to include this test. `feedFamily` pairs two coordinates and composes with the supplied reader for arbitrary parameter universes. No local or separation hypothesis enters. |
| [Pointwise failure](../atoms/top-exponential/top.exponential.pointwise.witness.yaml) | `pointwiseIdentity` retains continuity of the identity. A point-first reader composed with the reversed projections would contradict `MapFamily.pointwiseFails` at the origin. [The ratio](../atoms/top-family/top.family.pointwise.witness.yaml) checks both slices and the jump. |
| [Two trips](../atoms/top-exponential/top.exponential.trips.proof.yaml) | `takeRows` uses `MapFamily.split`. `readRows` uses `joinFamily`, which uses `evaluate` and `rectangle`. `correspondence` uses `Evaluation.chartTrip` at (z, x) and `Evaluation.logbook` at z then x. `inverseTrips` lists both equations. |
| [L](../atoms/top-exponential/top.exponential.left.proof.yaml) and [R](../atoms/top-exponential/top.exponential.right.proof.yaml) | `leftMap` uses projections and pairing. `leftLaws` compares pairs without conditions on X. `rightMap` composes evaluation with v then takes rows, using local compactness and separation at evaluation. `rightLaws` compares values at f then x. |
| [Two changes](../atoms/top-exponential/top.exponential.natural.proof.yaml) | `naturality` uses two applications of extensionality, at w and x. `assembly` collects both inverse equations, bijectivity, four functor laws and the naturality equation with no inhabitance requirement on any hom-set. |
| [Practice](../atoms/top-exponential/x.top.exponential.display.solution.yaml) | `oldLog`, `dial` and `display` use real addition, squaring and negation. `changedDisplay` computes the changed log and its rows, identifies the changed family by `naturality`, recovers the log by `inverseTrips` and follows the paired identities. |

At shrink we require `WeaklyLocallyCompactSpace X` (some compact
neighbourhood at each point) and `T2Space X`. The import test tries
dropping each at the rectangle and the log. It still takes rows.
This checks the invocation, without claiming either hypothesis
necessary for all continuous readers. The elementary topology
rules, Tube Lemma, shrinking result and real analysis are quoted.
Their original teaching remains outside this comparison.

## Reproduce

Follow the [study setup](../study/README.md) for Playwright. From
the root of the checkout run

```sh
python3 tools/function_reading.py
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/functions.test.cjs tests/family.test.cjs tests/evaluation.test.cjs
python3 tools/source.py top.exponential.identity.proof
python3 tools/source.py top.exponential.natural.proof
python3 tools/work.py coverage --edition B --unit B.p090-093
python3 tools/work.py coverage --edition B --unit B.p098-101
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean --stdin < ../tests/functions.lean
lake env lean --stdin < ../tests/family.lean
lake env lean --stdin < ../tests/evaluation.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The [criterion import](../../commission/coverage/B.p098-101.identity.json)
and [four specialised imports](../../commission/coverage/B.p090-093.adjunction.json)
index the five proof atoms at `20bf30fa`. The pointwise witness
and both solutions are checked by the same import tests and remain
outside that count. These reports fingerprint each proof, target,
certificate, test and Lake pins. A change to a prerequisite module
or the assembled prose requires a fresh check even if those narrow
fingerprints survive. The local run reused an isolated copy of the
pinned dependency cache. It built the project and the two TauCeti
targets and ran all three public import tests. Source resolution
matched both editions by digest. The public tests guard the
printed axiom sets against changes from
`propext`, `Classical.choice` and `Quot.sound`. The proofs use the
pinned project including TauCeti. No finite replay is offered for
arbitrary spaces or the real examples. The earlier finite rehearsal
retains its own [limited replay](evaluation.md). All records remain
draft. Structural checks, import checks, independent mathematical
and reading reviews, and owner acceptance are separate gates.

## Continuing assignment

The five inquiries remain visible. Prefix the following keys with
`M096/`. No group migration entry supplies the missing adjunction.

| Unit and next demand | What remains |
| --- | --- |
| `M096.q01/bijection/two-labels` | Contrast naturality with a pointwise choice of bijections by changing one two-label identification and testing an explicit square. Our two changes supply the positive comparison only. |
| `M096.q02/tensor-hom/actions` | Choose sides for a bimodule, type the balancing law and recover the two actions on Hom. Drafted in [Currying for a bimodule](../atoms/tensor-hom/mod.tensor.hom.yaml) with its sides. An independent reading and naturality remain. |
| `M096.q03/triangles/evaluation` | For adjoint functors in general this is drafted in [the solution of B.x5.1](../atoms/cat-adjoint/x.cat.adjoint.two-definitions.solution.yaml) (#370): unit and counit, both triangles and the bijection rebuilt from them. Compute the unit and the counit for the product and the function set, where the counit is evaluation, and check both triangles on elements. |
| `M096.q04/representation/element` | Recover the universal element at an identity and prove the converse in the general representability problem. |
| `M096.q05/exponential-laws/ordinary-products` | Opening comparison authored here. Independent reconstruction, assembled reading and owner acceptance remain open. For a further comparison keep `M096.q05/exponential-laws/change-of-category` separate and coordinate the product and k-ification work with M064 B.p110-113. |

The next independent demand is `M096/M096.q01/bijection/two-labels`.
For M064 the identity-family step of Lemma 5.1 is now available.
At `M064/B.p102-105/uniqueness/identity` start with Lemma 5.2 and
compare the two topologies via the identity, then prove uniqueness.
The [chapter handoff](family.md) keeps the other surveys and tasks.
