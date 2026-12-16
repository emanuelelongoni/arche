# Where does an orbit enter the count?

Open [the question](../study/orbit-counting.html) offline, make an attempt
and choose either proof. Each has a separate evidence disclosure and a way
back to the same attempt. Both paths assume finite sums, a left action and
finite orbit–stabiliser. No knowledge of linear algebra is needed.

## Inspect this checkout

The source page makes no build claim. With the [pinned dependencies](two-point-action.md)
installed, run the following at the repository root and open the HTML path
printed on the last line.

```sh
LEAN_NUM_THREADS=2 python3 tools/validate_atoms.py --study orbit-counting
```

This checks the catalogue, runs the project build, then replays
[the import test](../../tests/orbit_counting.lean) against `Arche`. A successful
run writes a dated local copy to `build/study/`. Its short digest covers the page,
reader assets, registered proof list, direct atom inputs, import test, Lean
sources and pins. The links still point into the checkout. After an edit, run
again. A previous snapshot speaks only for its recorded inputs and time.
A failed or interrupted build produces no new positive verdict.

## Follow the argument

The [statement](../atoms/actions/grp.actions.orbit-counting.yaml) and proofs
come from `lessons/groups/actions/10-orbit-counting.md` at the
[archived revision](../migration/revision.json). The study prose is an
original retelling. See the [Lean source](../../lean/Arche/Lessons/Actions/OrbitCounting.lean)
in namespace `Arche.OrbitCounting`. The two terminal declarations have the
same type. They allow independent universes and an empty set of points.
The number of orbits is the cardinality of the quotient by the orbit relation.
The average and reciprocal weights are rational.

| Source and scope | Steps to inspect |
| --- | --- |
| [Fixing pairs](../atoms/actions/grp.actions.fixing-pairs-count.proof-sort-the-pairs.yaml), lines 114–124 and 175–188 | `rows` and `columns` sort the same subtype of pairs. `columnSize` applies Mathlib's finite orbit–stabiliser equation at a point. `fixingPairs` retains both counts and the reciprocal sum. |
| [A](../atoms/actions/grp.actions.orbit-counting.proof-count-pairs-two-ways.yaml), lines 189–202 | `orbitWeight` uses that every point of an orbit has that orbit. `totalWeight` uses the partition via `selfEquivSigmaOrbits'`. `countFirst` uses the first and third parts of `fixingPairs` and divides. |
| [B](../atoms/actions/grp.actions.orbit-counting.proof-reduce-to-one-orbit.yaml), lines 203–218 | `splitRow` pairs fixed points with fixed points in the restricted actions. `splitRows` exchanges the sums. `oneOrbitTotal` counts rows and columns on a nonempty transitive piece, using `orbit_eq_univ` and `columnSize`. `splitFirst` supplies both hypotheses on each orbit and divides. |

The auxiliary calculation on one orbit explicitly needs `Nonempty X` as
well as `IsPretransitive G X`. The main result assumes neither.
The import test checks the displayed types, requires the named direct
dependencies in the elaborated proofs and allows only `propext`,
`Classical.choice` and `Quot.sound` as axioms. Independent reading of the
arguments and of the assembled lesson remains pending, as does owner
acceptance. All three proofs remain drafts.

The [historical run](computational-runs.json) lists the statement and lemma
under `orbit_counting.py`. Those source-unit labels provide no new calculation
for either proof. The claim here covers the finite formula at lines 125–133.
The infinite-action commentary, Proof C and the comparison starting at line
219 have separate obligations. Follow [the trace return](orbit-trace.md) for #245.
Independent review of `b99ce25b` found that a coordinated change could swap
proofs or remove a hypothesis without detection. It also found that direct
entry to B assumed the grid had been explained. This revision binds the
evidence to the import test and introduces the grid on entry to B.
The next M006 task is independent reading of those changes.

## Check another proof map

For a page named `example-route.html`, register its proof IDs in reading order
in `library/evidence/routes/example-route.json`. Follow the
[orbit-counting witness](routes/orbit-counting.json). Each proof names
its target and lists its steps in order. The first entry of each step is
the fully qualified declaration, followed by any local hypotheses. The last
step supplies the certificate for that proof.

Each evidence list uses `<ol data-proof="…">`. Link the draft and its target
first, the direct prerequisites next and the Lean file last. In the list,
put the step IDs and any local inputs in `code` elements in reading order.
Give the final step its fully qualified declaration name. The catalogue
validator compares those displayed values and destinations to the live
records and the registered witness. It checks structure only.

Supply a matching `tests/example_route.lean` that imports `Arche`, checks
types, dependencies and allowed axioms and prints each endpoint’s axiom
report. In the [orbit-counting test](../../tests/orbit_counting.lean),
`proofWitness` assigns each proof ID to the declarations actually imported.
It reads the extra class and proposition arguments from each declaration’s
type outside the shared finite-action context. Lean compares the resulting
map with the registered one and emits a single `Proof evidence` line carrying
that JSON. The snapshot command also requires this line and checks it against
the witness it used to validate the page.

To inspect a candidate page without a build, pass its path to `--study`,
keeping the same filename. The [negative tests](../../tests/test_study_evidence.py)
alter only temporary copies. They swap the two certificates or drop the
local nonemptiness condition, first in the page and then in matching drafts
and page together. Lean independently rejects the same-typed
substitution and the incomplete type in the import test. The negative
fixtures never enter the library.

```sh
python3 tools/validate_atoms.py --study library/study/orbit-counting.html
python3 -m pytest -q tests/test_study_evidence.py
LEAN_NUM_THREADS=2 ARCHE_REBUILD=1 NODE_PATH="$PWD/build/study/node_modules" node --test tests/orbit-counting.test.cjs
```

Use the [study preview setup](../study/README.md) for the browser command.
The optional rebuild runs the same local build and opens its report.
