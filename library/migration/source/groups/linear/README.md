# grp.linear: Matrix groups over fields

Status: in progress

The cluster follows `lessons/blueprint/grp.linear.yaml`, except where noted under "Departures". Five lessons were started from an earlier plan, `plan.yaml` in this directory, before the blueprint arrived; its `conventions:` block still fixes the notation of every lesson.

## Default route

Numbers are file numbers. The blueprint's sixteen lessons become eighteen: its `general-linear-groups` is split into lessons 1 and 2, and its `orthogonal-groups` into lessons 13 and 15 (see "Departures").

1. `01-gl-and-sl`: GL_n and SL_n, the triangular and diagonal subgroups, and the first normal subgroups.
2. `02-order-of-gl`: how many matrices are invertible; counting subspaces; Aut(C_p^n) = GL_n(F_p).
3. `03-centres-and-projective-groups`: centres of GL_n and SL_n, and the projective groups.
4. `04-transvections`: transvections generate SL_n and are conjugate.
5. `05-unitriangular-and-heisenberg`: the unitriangular group, the Heisenberg group, p-subgroups.
6. `06-projective-line`: GL_2 on the projective line; Mobius maps; sharp 3-transitivity.
7. `07-projective-space`: GL_n on projective space; 2-transitivity and primitivity.
8. `08-borel-and-bruhat`: the Borel subgroup, the Bruhat decomposition and the BN-pair of GL_n.
9. `09-iwasawa`: Iwasawa's criterion for simplicity.
10. `10-psl-simple`: PSL_n(F) is simple, apart from the two small exceptions.
11. `11-exceptional-isomorphisms`: the small coincidences among linear and alternating groups.
12. `12-conjugacy-in-gl2`: conjugacy classes of GL_2(F_q) and SL_2(F_q).
13. `13-plane-isometries`: isometries of the plane, O_2 and the Euclidean group E_2.
14. `14-affine-groups`: the affine group AGL_n(F); sharply 2-transitive groups.
15. `15-orthogonal-groups`: O_n in dimensions two and three; Euler's rotation theorem.
16. `16-finite-subgroups-of-so3`: the finite rotation groups of space.
17. `17-quaternions-and-su2`: the quaternions, SU_2 and its map onto SO_3.
18. `18-mixed-sheet`: exercises across the cluster.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01 gl-and-sl | 16 | 37 (two rounds) | 0 | none |
| 02 order-of-gl | 19 | 24 (two rounds) | 0 | none |
| 03 centres-and-projective-groups | 16 | 35 (two rounds) | 0 | none |
| 04 transvections | 17 | 27 (two rounds) | 0 | none |
| 05 unitriangular-and-heisenberg | 16 | 31 (two rounds) | 0 | none |
| 13 plane-isometries | 16 | 34 (two rounds) | 0 | none |

## Departures from the blueprint

- No blueprint file for this cluster was available on 4 December 2026 at the start of work. A planning agent wrote `plan.yaml` from the cluster's scope and anchors in `lessons/blueprint/clusters.yaml`. Planned but unwritten units of this cluster are cited by id in backticks, since the gate does not read `plan.yaml` (request recorded in `proposals.yaml`).
- The prompt asked for lessons marked `hard` to be written, and for every attack to be run, by a stronger model. That model's allowance ran out at 18:15 UTC and did not return before the end of the session, so all writers and attackers ran on the session's own model. Attacks are still made by fresh agents given only the lesson file.
- The blueprint arrived at 18:25 UTC, after five lessons had been started from `plan.yaml`. Those five keep their slugs and ids: `gl-and-sl` and `order-of-gl` together cover the blueprint's `general-linear-groups`; `iwasawa-and-simplicity` covers the blueprint's `iwasawa` and `psl-simple` in one lesson; `small-coincidences` covers `exceptional-isomorphisms`; `plane-isometries` covers the dimension-two half of `orthogonal-groups`, whose lesson here then treats O_n and dimension three. Writers still at work were told to use the blueprint's id wherever the blueprint plans the same unit. Every other lesson follows its blueprint entry.
- Second run (5 December 2026). The first run's other lessons were lost, so lessons 2 to 12 and 14 to 18 follow the blueprint, with the blueprint's slugs and ids, numbered around the two pushed lessons, whose file names are kept. `13-plane-isometries` is fixed at 13, so the blueprint's `unitriangular-and-heisenberg` moves forward to lesson 5, after transvections, and `affine-groups` comes after the plane isometries as their generalisation. Lesson 2 owns the blueprint units of `general-linear-groups` that lesson 1 does not define; lesson 15 owns all the units of `orthogonal-groups` and cites lesson 13 for the plane. `plan.yaml` is kept only for its `conventions:` block and for the ids the two pushed lessons cite.
- Second run: all subagents, writers and attackers alike, run on one model, as the prompt for this run directs. At the start the two pushed lessons were attacked alongside the writing of lesson 2, so three lessons were in the loop for that first step.

## Written from 9 December 2026, not yet attacked

These lessons were written by a writer only, on the owner's instruction that attack and fix are done separately. Each passes the gate; none has been attacked, and no unit of them claims the `attacked` mark. `coverage.yaml` is not updated for them, since the must-cover list is not in the repository.

| Lesson | Exercises | Attack |
|---|---:|---|
| `07-projective-space.md` | 19 | not yet attacked |
| `08-borel-and-bruhat.md` | 21 | not yet attacked |
| `09-iwasawa.md` | 19 | not yet attacked |
| `10-psl-simple.md` | 20 | not yet attacked |
| `11-exceptional-isomorphisms.md` | 16 | not yet attacked |
