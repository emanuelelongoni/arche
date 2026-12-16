# Why does an orbit count once?

M092 · [#264](https://github.com/emanuelelongoni/arche/issues/264) ·
[Study instructions](../study/README.md) · [Browser journeys](../../tests/orbit-return.test.cjs)

## Try two starts

Build with `python3 tools/orbit_reading.py` and open
`build/study/orbit-return.html` in the same checkout.

1. Choose the fixing table. Leave an idea about the two kinds of column.
   Ask for a hint and open A or B. You can finish here. For another route,
   try the projection, open C and follow the link just before putting the
   lists together. Try the basis problem. Return to the exact line and
   finish the proof. Go back to your table attempt.
2. Open afresh with `#projection`. Try applying the average twice.
   Explain how a point can contribute to a trace. Compare the proofs.
   Ask for A and C’s certificates together. Which one uses orbit–stabiliser?
   Practise on the sign line. Return to the comparison and then to your
   first argument. Try the field question without opening the matrix.
3. Build with `python3 tools/orbit_reading.py --without-example` and open
   `build/study/orbit-return-short.html`. The swap matrix and the links
   to it are absent. The field problem supplies its own action. For a route
   wholly independent of linear algebra use the [original grid](../study/orbit-counting.html).

Both starts reproduce the same [finite theorem](../atoms/actions/grp.actions.orbit-counting.yaml).
The [builder](../../tools/orbit_reading.py) inserts marked passages into
[the reading](../study/orbit-return.template.html). It takes the original
proof lists, including their links and local assumptions, from the two
registered pages. The dated checks below belong to those pages. The
assembly shows no build verdict of its own.

Navigation retains writing in this tab only. Return links take you to the
earlier attempt with help closed, except for the explicit return inside
Proof C. A direct jump back past that step closes it on the next visit.
Reloading loses the writing. There is no storage, assessment or update to
the saved orbit–stabiliser question. Reusing the four counters in three
places supplies no evidence of independent transfer. Turning off JavaScript
leaves ordinary page links and native disclosures. Browser Find may then
open answers.

## Proofs, dependencies and limits

The table entry uses a finite left action and finite sums. The projection
entry also uses the orbit partition, rational coordinates and subspaces,
including a basis for a finite-dimensional kernel. The opening defines
a projection by P² = P and asks whether the average has this property.
Proof C derives the image and idempotence from the action laws. Either
set of prerequisites is a reader choice. Readiness is unassessed.

| Passage | Required at this step | What to inspect |
| --- | --- | --- |
| [Fixing table and proofs A and B](orbit-counting.md) | The first hint sorts marks by moves and points. The second groups columns by orbit. Apply orbit–stabiliser to one point in A and inside a transitive orbit in B. | In [OrbitCounting](../../lean/Arche/Lessons/Actions/OrbitCounting.lean), A uses `rows`, `columns`, `columnSize`, `fixingPairs`, `orbitWeight`, `totalWeight`, `countFirst`. B uses `splitRow`, `splitRows`, `oneOrbitTotal`, `splitFirst`. Only the single strip must be nonempty and transitive. |
| [Projection C](orbit-trace.md) | The first hint needs the point basis. The second needs the left action law. Check equality on the basis, trace linearity for the first reading, reindexing by left multiplication, division by the group order and the orbit partition to read off independent coefficients. Compare traces using basis independence. | In [OrbitTrace](../../lean/Arche/Lessons/Actions/OrbitTrace.lean), see `moveBasis`, `column`, `mark`, `row`, `rows`, `project`, `orbitBasis`, `splitSpace`, `adaptedTrace`, `byRank` and `byProjection`. The last argument specialises to ℚ. No nonempty set hypothesis or stabiliser calculation enters. |
| [Two lists](basis-extension.md) | Use the sum to span and the intersection to split a zero relation. In C use U fixed and W the kernel. | [Concatenation](../atoms/linear-maps/lin.maps.concatenate.proof.yaml) gives `Arche.BasisExtension.concatenate` for two supplied bases over any field. `adaptedTrace` keeps those orbit sums in its first block. The independent [source entry](../sources/L.p105-108.direct.json) is Archē’s route for Roman I 2.2.0, Theorem 2.33, PDF 108, printed 96. Roman’s finite family of maps has separate scope. |
| [Which step changes?](../atoms/actions/grp.actions.orbit-counting.proof-diagonal.yaml) | Fix x. Read the marks down that column as the diagonal entry of the average. Orbit–stabiliser changes a stabiliser fraction to a reciprocal. Interpret both A and C to see where their work differs. | `OrbitTrace.diagonal` evaluates the entry. `byColumns` uses `OrbitCounting.columnSize` and `totalWeight`. It restates A in coordinates. C reads the same trace in a basis adapted to the projection. Inspect both original proof maps under the comparison. |
| Four counters and swap matrix | Read a 1 by its destination. On the table count each fixed position. For the matrix use rational coordinates and the rightmost move first. | A, B, C, D are indices 0 to 3 of `counterAction`. Apply `column` to each. `counterRows` gives the marks and both row counts. `fourCounters` and `counterFreedom` give the average and realise every choice. |
| Change of field | Use prime residues, the permutation diagonal and the orbit-sum basis. Distinguish a nonzero denominator from uniqueness on the given interval. | `counterDimension`, `counterRank`, `counterTrace`, `changeField`. At 2 division fails. At 3 it succeeds, yet rank 3 gives trace 0. Both 0 and 3 fit the residue and bound alone. A point rules out 0. At 5 the bound suffices. For the two general bounds see `modular`, `uniqueSmall`, `recover`. |
| [Sign line](../atoms/linear/x.grp.linear.sign-line.yaml) | Apply the group laws, read a one-dimensional trace, then use the general projection formula over ℚ and test a fixed vector directly. | [Solution](../atoms/linear/x.grp.linear.sign-line.solution.yaml) via `signRep`, `fixedSpaceTrace` and `signLine`. The negative trace defeats the proposed count. The mean still measures the fixed dimension. |

## Source boundary and next work

Original Archē assembly, key `M092/M092.q01/orbit-counting/table-to-projection`.
The [archived revision](../migration/revision.json) of
`lessons/groups/actions/10-orbit-counting.md` supplies the fixing-pairs lemma
(lines 114–124 and 175–188), theorem (125–133), A and B (189–218) and C
with its comparison (219–246). The crosswalk retains the theorem and
arguments, with a separate comparison under C. The live diagonal argument
and sign problem come from #245. This reading reuses #193’s two-list
proof. The older records, ledgers and proof registrations are unchanged.
No new theorem, proof, source batch or accepted atom is claimed.
#261 owns revision evidence. The assembly adds passage markers only to
the two orbit pages. For the basis detour it reads the adjacent named
steps “Tag and span” and “Split a relation” directly from the reviewed
lesson. Missing or ambiguous steps stop assembly. The lesson retains
its exact bytes at 3ff5bfaa and the [merge rehearsal](../../commission/rehearsal.md)
keeps its original fingerprints. #120, #167–169 and the outstanding M083
work on basis independence and scalar extension remain separate.

* M092.q01 has this shared object, the fixing table read via a projection.
  Keep the table, matrix and point basis conventions aligned on revision.
* M092.q02 compares the column restatement with the extension to general
  linear actions. The sign line tests the limit of the counting explanation.
  Further comparisons remain open.
* Next take `M092/M092.q03/average-over-the-group/fixed-space`. Reconcile
  [averaging](../atoms/techniques/tech.average-over-the-group.yaml) and
  [taking traces](../atoms/techniques/tech.take-the-trace.yaml) at the
  [complex fixed-space consumer](../atoms/extensions/grp.extensions.fixed-space-dimension.yaml).
  Check exactly which character hypotheses and conclusions survive and
  compare the actual steps with the sign exercise before adding any proof.
  The sign exercise here uses the existing solution.

## Reproduce the checks

Use the [browser setup](../study/README.md) and [pinned Lake environment](two-point-action.md).
Run the build jobs serially, including the project’s TauCeti imports.

```sh
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 tools/work.py rehearse
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/*.test.cjs
LEAN_NUM_THREADS=2 python3 tools/validate_atoms.py --study orbit-counting
LEAN_NUM_THREADS=2 python3 tools/validate_atoms.py --study orbit-trace
(cd lean && LEAN_NUM_THREADS=2 lake env lean ../tests/basis_extension.lean)
```

The writer reran the validators, anchor check, rehearsal and both
[revision reports](conjugators.md) after integrating da26b6df.
All five registered proof maps matched the catalogue. The rehearsal
retained 58 drafts and 14 recorded imports. One regression catches
a jump over the basis detour that
previously left the projection solution open on a fresh visit.

Review of the first assembly found a missing return label when starting
at `#basis` and an unexplained table when starting at `#fields`. The
revised reading names the basis attempt and introduces both rows and
columns in the field question. Tests check all eight direct entries and
the route from the projection without opening its proof.

The matched reading of a1044ad4 found a further assumption on both
ways into Proof C. The opening spoke as if the reader had already
studied the averaging projection. The new question introduces P locally
and leaves the comparison with the fixed vectors to the reader. The
offline browser suite passed 93 tests, including eleven
[return journeys](../../tests/orbit-return.test.cjs) at 320 pixels.
These cover both direct entry and switching from the table before
opening any proof. Independent re-reading of this change remains open.

See the [count import](../../tests/orbit_counting.lean), [trace import](../../tests/orbit_trace.lean)
and [basis import](../../tests/basis_extension.lean) for exact types,
named steps and axiom checks. The [Sage replay](replays/grp.actions.orbit-trace.sage.json)
covers only the four counters and sign line. See [the trace guide](orbit-trace.md)
for its command. This writer used the existing certificates. Fresh pinned
build and import checks on the assembled revision belong to integration.
Independent mathematical and teaching readings of the actual revision
and owner acceptance remain open. All referenced atoms remain drafts.
