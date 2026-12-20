# Where does an orbit enter the count?

The HTML reading described in this note has been retired. It remains in git history.

Open the question offline, make an attempt
and choose either proof. Each has a separate evidence disclosure and a way
back to the same attempt. Both paths assume finite sums, a left action and
finite orbit–stabiliser. No knowledge of linear algebra is needed.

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

## Registered proof map

The [orbit-counting witness](routes/orbit-counting.json) names each proof,
its target and its steps. The [import test](../../tests/orbit_counting.lean)
compares it with the declarations actually imported.

