# What survives the average?

**M083 · #245 · Spoilers.** Try [four counters](../study/orbit-trace.html)
first. From the [grid](../study/orbit-counting.html) the optional trace link
opens a new tab. Closing it returns to the original attempt. Either page
works offline without the other. The basis detour opens at the direct sum.
Notes live only in the open page. No readiness assessment or credit is implied.

## Replay from the repository root

Use the [pinned Lake environment](two-point-action.md) and
[local browser setup](../study/README.md).

```sh
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test tests/orbit-counting.test.cjs tests/orbit-trace.test.cjs
mkdir -p build/dot_sage
DOT_SAGE=build/dot_sage timeout 90 sage -python library/evidence/replays/grp.actions.orbit-trace.sage.py
LEAN_NUM_THREADS=2 python3 tools/validate_atoms.py --study orbit-trace
```

The last command checks the two registered proof lists, builds the project
including TauCeti's action and Yoneda imports, and runs
[the import test](../../tests/orbit_trace.lean) against `Arche`. Open the
dated HTML path printed on success. Its digest covers the registered
proofs and their direct inputs, the page and reader assets, the Lean
sources and pins and the import test. Follow links into the same checkout.
The date says nothing about a later revision, unregistered links or an
independent judgement. Rerun after changing these inputs.

[Candidate-page regressions](../../tests/test_orbit_trace.py) exchange
the proof and drop each local assumption. Lean checks the imported
types, named dependencies, equality of the [witness](routes/orbit-trace.json)
and the two displayed proof maps via the catalogue validator, and an
axiom allowlist of propext, Classical.choice and Quot.sound. It rejects
an equal-typed replacement and the missing nonzero order hypothesis.
The rank check also traverses local OrbitTrace dependencies looking for
the elementary counts, the diagonal shortcut and the named Mathlib counts.
This is a guard against accidental reuse. It cannot certify the meaning
of every step or exclude every possible disguised proof.

## What to read in Lean

The [source](../../lean/Arche/Lessons/Actions/OrbitTrace.lean) uses namespace
`Arche.OrbitTrace`. Group, point, field and vector space universes are
independent. The group is written multiplicatively. Matrices act on
columns, with the rightmost move first. Linear actions use a multiplicative
map into endomorphisms. The group laws give inverses. We use the standard
coordinate basis of functions on a finite set and identify an orbit with
its class in `MulAction.orbitRel.Quotient`. Empty X is allowed.

| Passage | Declaration and scope |
| --- | --- |
| Follow a column | `move` pulls back by the inverse, `moveBasis` follows a point forward. `moveOne` and `moveMul` check both laws on that basis by [agreement](../atoms/linear-maps/lin.maps.agreement.proof.yaml). `perm` packages them. `inverseMoves` checks both products. |
| Read a row | `column`, `mark`, `traceInBasis`, `row` compute the trace of one move over any field. `traceAverage` and `rows` require a nonzero order scalar. We quote linearity and the basis formula for trace from Mathlib. |
| [Read a column of the table](../atoms/actions/grp.actions.stabiliser-fraction.proof.yaml) | `diagonal` evaluates the average on a point vector at its own coordinate. This gives the stabiliser fraction before any use of orbit–stabiliser. [The diagonal proof](../atoms/actions/grp.actions.orbit-counting.proof-diagonal.yaml) ends at `byColumns`, using precisely `OrbitCounting.columnSize` and `totalWeight` from [the earlier route](orbit-counting.md), over ℚ. |
| [Projection](../atoms/linear/grp.linear.fixed-space-trace.proof.yaml) | `absorb` reindexes by left multiplication, `onFixed` cancels the group order and `project` proves the range and idempotence clauses. No finite-dimensionality yet. `splitSpace` proves the sum and zero intersection. `adaptedTrace` retains the supplied fixed-space basis, chooses a kernel basis and applies [concatenation](../atoms/linear-maps/lin.maps.concatenate.proof.yaml) from #193. Its conclusion identifies both lists in the resulting basis. For a general representation `fixedSpaceTrace` chooses a fixed-space basis and includes the average trace identity for any finite-dimensional representation over a field with nonzero group order. |
| [Orbit sums](../atoms/linear/grp.linear.orbit-sum-basis.proof.yaml) | `constantOnOrbits` proves both directions. `indicator`, `asSum` and `readCoordinate` give the disjoint-support calculation. `orbitBasis` constructs the basis and counts it. No finite-group assumption or division here. |
| [Proof C](../atoms/actions/grp.actions.orbit-counting.proof-trace-of-the-averaging-operator.yaml) | `byRank` supplies the basis from `orbitBasis` directly to `adaptedTrace` and compares its result with `rows`. `byProjection` specialises to ℚ. Its exact type is also the type of `byColumns`. |
| Four counters | `counterAction` uses the two moves of [the switch](two-point-action.md), swapping indices 0 and 1. `counterRows` checks the marks. `fourCounters` computes the count via the trace and the entire output vector. `counterFreedom` realises every choice of three numbers. `counterDimension` uses the three orbits from `fourCounters` and `orbitBasis` over any field. `counterRank` uses `project` when division works. `counterTrace` independently reads (4 + 2)/2 via `rows`, `sumSwitch` and `counterRows`. `changeField` checks the order scalar at 2, the actual ranks and traces at 3 and 5, the collision at 3 and uniqueness at 5. |
| [Three-proof comparison](../atoms/actions/grp.actions.orbit-counting.proof-trace-of-the-averaging-operator.comparison.yaml) | `modular` works in the prime field. `countBound` and `uniqueSmall` distinguish small orbit counts. `recover` bounds both integer totals. `trivialCollision` gives p orbits on p points with zero residue. `swapModuloFive` uses the free two-state switch and its two row counts to recover one orbit. |
| [Transfer](../atoms/linear/x.grp.linear.sign-line.solution.yaml) | `signRep` checks multiplication. `signLine` rules out a natural count for the negative trace, applies the general trace formula and solves the fixed equation both ways. |

[Finite replay](replays/grp.actions.orbit-trace.sage.json) records the
[script](replays/grp.actions.orbit-trace.sage.py), checksum, command and
output. It checks just the specified matrices. In characteristic three
the projected rank is three but its trace is zero. In characteristic
two we check the fixed subspace and stop before dividing.

## Provenance and next work

Original Archē study, column proof, practice and field generalisations.
The inherited [action blueprint](../migration/source/blueprint/grp.actions.yaml)
and archived `lessons/groups/actions/10-orbit-counting.md` at the
[migration revision](../migration/revision.json) supply the target
(lines 125–133), A and B (189–218), C and its comparison (219–246).
The comparison keeps the original three proofs. The new column
calculation is a version of A. The linear return uses the first clause
of [permutation matrices](../atoms/linear/grp.linear.permutation-matrices-and-inversions.yaml)
as motivation. It makes no claim about inversions or faithfulness of
the original action. The complex [permutation character](../atoms/extensions/grp.extensions.permutation-character.yaml)
and [fixed-space dimension](../atoms/extensions/grp.extensions.fixed-space-dimension.yaml)
have additional conclusions about characters. Neither is used to
establish orbit counting. No claim here covers their remaining parts,
the infinite-action aside or a fresh proof of trace invariance.

Baseline ca3c72a9 retains 891 action IDs in 75 batches and 954 linear
IDs in 80. The nine new records are deltas. Inspect them and the
source batches with the following commands.

```sh
python3 tools/work.py coverage --cluster actions --unit G.actions.030
python3 tools/work.py coverage --cluster linear --unit G.linear.032
```

* G.actions.030 revisits the orbit definition, finite count, statement,
  three arguments and comparison. The orbit equation and proof,
  representatives, coset bijection and index still need their own
  disposition. Dependencies touch G.actions.001, .025, .031 and .037.
  G.linear.024, .032 and .044 supply the group, permutation matrices
  and basis convention. No complete batch is claimed.
* M083.q01 has the comparison and the new table return. M083.q02 still
  needs the construction and basis independence of trace. M083.q03
  covers prime-field obstructions here, leaving scalar extension.
  M083.q04 retains characters and orthogonality. M083.q05 has the
  fixed-space formula under the stated assumptions. M083.q06 retains
  equivariance as naturality after the two-point example.
* Next independent mathematics unit is M083/M083.q02/trace/coordinate-change.
  Derive invariance under conjugation from rectangular trace cyclicity,
  including the zero-dimensional case. Reconcile
  `grp.extensions.elementary-trace-identities` before authoring.
  The assembled journey remains with #264. Local snapshots of #167
  and #169 had no changes to the orbit-counting or permutation-character
  records. Neither branch nor its acceptance is part of this return.

Review of b0103128 identified two correspondence gaps. The permutation
proof had chosen another basis of the fixed subspace. The field exercise
had cast the orbit count without computing the two traces in their own
fields. The revised proofs above address both points. The import test
checks the labelled basis clauses, the separate rank and trace inputs,
the actual field-valued conclusions and the two earlier negative cases.
A fresh independent reading is still needed.

All records remain draft. The implementation and checks are writer work.
Independent mathematical and teaching readings of the exact proposed
revision and owner acceptance remain open.
