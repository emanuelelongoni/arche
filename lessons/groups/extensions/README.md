# grp.extensions: Extensions, transfer and the reach of the theory

Status: in progress

## Route

1. `01-extension-problem`: extensions of N by Q, equivalence, the outer action, and the extension problem.
2. `02-split-extensions`: split extensions, sections, complements and retractions.
3. `03-factor-sets`: factor sets and H^2 for an abelian kernel.
4. `04-central-extensions`: central extensions, the commutator pairing, and the groups of order p^3.
5. `05-derivations-and-schur-zassenhaus`: complements up to conjugacy, H^1, and Schur–Zassenhaus for an abelian kernel by averaging.
6. `06-transfer`: the transfer homomorphism.
7. `07-schur-centre-finite-index`: centre of finite index gives a finite derived subgroup.
8. `08-burnside-normal-complement`: Burnside's normal p-complement theorem.
9. `09-all-sylow-cyclic`: groups all of whose Sylow subgroups are cyclic.
10. `10-representations-and-maschke`: linear representations, Maschke's theorem and Schur's lemma.
11. `11-characters`: characters, orthogonality, and what Burnside's p^a q^b theorem needs.
12. `12-mixed-sheet`: mixed sheet on the whole cluster.


The route is written in `plan.yaml`. No blueprint for this cluster existed in the repository when the session started (17:42 UTC, 4 December 2026), so a planning agent wrote the route from the cluster's scope and anchors in `lessons/blueprint/clusters.yaml`. If a blueprint appears later it is followed for lessons not yet started; ids already pushed are kept.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01 extension-problem | 17 | 14 (two rounds) | 0 | none |
| 02 split-extensions | 13 | 16 (two rounds) | 0 | none |
| 03 factor-sets | 15 | 15 (two rounds) | 0 | none |
| 04 central-extensions | 15 | 11 (two rounds) | 0 | none |
| 05 derivations-and-schur-zassenhaus | 15 | 12 (two rounds) | 0 | none |
| 06 transfer | 17 | 11 (two rounds) | 0 | none |
| 07 schur-centre-finite-index | 16 | 7 (two rounds) | 0 | none |
| 08 burnside-normal-complement | 16 | 13 (two rounds) | 0 | none |

## Departures from the blueprint

- No blueprint existed; the route in `plan.yaml` stands in for it.

## Decisions

- The session's prompt asked for a stronger model on hard-lesson writers and on every attacker. Its allowance ran out at about 18:20 UTC, so from then on every writer, attacker and fixer runs on the session's own model. An attack is still by a fresh agent given only the lesson file, but of the same model as the writer, which is a weaker check than the one planned.
- The orchestrating session reported that no blueprint will arrive for this cluster, so `plan.yaml` is the route.
- The cluster was given no must-cover list, so `coverage.yaml` is an empty mapping.
- Second run (5 December 2026): no lesson had been pushed in the first run, so the route starts again from lesson 01. Every writer, attacker and fixer runs on the one model named for the run; there is no stronger writer for lessons marked `hard`. Two lessons are kept in the loop at once.
- Each step is gated on its own lesson: the session gates the committed tree plus that lesson's files, so that a lesson in flight beside it cannot block a commit. A lesson that fails is committed under `drafts/`.

## Written from 9 December 2026, not yet attacked

These lessons were written by a writer only, on the owner's instruction that attack and fix are done separately. Each passes the gate; none has been attacked, and no unit of them claims the `attacked` mark. `coverage.yaml` is not updated for them, since the must-cover list is not in the repository.

| Lesson | Exercises | Attack |
|---|---:|---|
| `10-representations-and-maschke.md` | 19 | not yet attacked |
| `11-characters.md` | 18 | not yet attacked |
| `12-mixed-sheet.md` | 23 | not yet attacked |
