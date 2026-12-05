# Group actions (grp.actions)

Status: in progress

## Default route

1. `01-actions.md`: group actions as maps and as homomorphisms to a symmetric group; kernels, faithful actions, fixed points.
2. `02-orbit-stabiliser.md`: orbits, stabilisers and the orbit–stabiliser theorem (the exemplar).
3. `03-transitive-and-regular.md`: transitive, free and regular actions, and the orbit equation.
4. `04-actions-on-cosets.md`: the action on cosets, equivariant maps, and every transitive action as a coset action.
5. `05-n-factorial.md`: the n! theorem and subgroups of smallest prime index.
6. `06-class-equation.md`: the conjugation action, conjugacy classes and the class equation.
7. `07-subgroups-and-subsets.md`: acting on subgroups and on subsets; normalisers and the number of conjugates.
8. `08-fixed-point-congruence.md`: the fixed-point congruence for p-groups.
9. `09-cauchy.md`: Cauchy's theorem by several proofs.
10. `10-orbit-counting.md`: counting orbits (the Cauchy–Frobenius lemma).
11. `11-classes-and-subgroups.md`: conjugacy classes against subgroups; commuting pairs, classes that split or fuse, groups with few classes.
12. `12-colourings.md`: counting colourings: necklaces, bracelets, solids and the cycle index.
13. `13-platonic-solids.md`: the rotation groups of the Platonic solids.
14. `14-mixed-sheet.md`: the mixed sheet.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01 actions | 15 | 18 (three rounds) | 0 | none |
| 02 orbit-stabiliser | 16 | 27 | 0 | none |
| 03 transitive-and-regular | 17 | 13 | 0 | none |
| 04 actions-on-cosets | 19 | 21 (two rounds) | 0 | none |
| 05 n-factorial | 18 | 15 (two rounds) | 0 | none |
| 06 class-equation | 16 | 10 | 0 | none |
| 07 subgroups-and-subsets | 16 | 23 (two rounds) | 0 | none |
| 08 fixed-point-congruence | 16 | 20 (two rounds) | 0 | none |
| 09 cauchy | 23 | 18 (two rounds) | 0 | none |
| 10 orbit-counting | 16 | 21 (two rounds) | 0 | none |
| 11 classes-and-subgroups | 20 | 12 (round 1; round 2 under way) | 0 | none |
| 12 colourings | 16 | 16 (round 1; round 2 under way) | 0 | none |

## Departures and decisions

- The cluster's blueprint `lessons/blueprint/grp.actions.yaml` was not in the checkout when work started (17:41 UTC, 4 December 2026). Following the session brief, the route was planned inside the cluster, in `plan.yaml`, from the cluster's scope and anchors in `lessons/blueprint/clusters.yaml`. If the blueprint appears, it will be used for lessons not yet started, every pushed id will be kept, and the differences will be noted here.
- Because `plan.yaml` is not read by the gate, lessons cite only anchor ids, units already written and registry techniques. References to non-anchor units of lessons written later are made in words.
- Second run (5 December 2026). The blueprint `lessons/blueprint/grp.actions.yaml` is now in the checkout and is followed for the lessons not yet written. The lessons written in the first run keep their file names and ids, so the route differs from the blueprint's as follows:
  - Blueprint `kinds-of-action` is `03-transitive-and-regular.md`.
  - Blueprint `coset-action` is split: the action on cosets goes into `04-actions-on-cosets.md`, the n! theorem and its consequences were already written in `05-n-factorial.md`.
  - Blueprint `equivariant-maps` is merged into `04-actions-on-cosets.md`, which also owns `grp.actions.transitive-subgroup-factorisation` (planned by the blueprint in `subgroups-and-subsets`, which was written without it).
  - Blueprint `smallest-prime-index` was written as the second half of `05-n-factorial.md`.
  - Blueprint `class-equation` was written as `06-class-equation.md` without its statements on commuting pairs, few classes and the finiteness of groups with k classes; these go into the new lesson `11-classes-and-subgroups.md`, with the material on classes of a subgroup against classes of the whole group.
  - The other blueprint lessons (`cauchy`, `orbit-counting`, `colourings`, `platonic-solids`, `mixed-sheet`) are written as planned, numbered 09, 10, 12, 13 and 14.
  - Lessons written in the first run use ids that differ in places from the blueprint's (for example `grp.actions.false-all-orbits-same-size` for the blueprint's `grp.actions.false-orbits-have-equal-size`); the pushed ids are kept.
- Second run: the lessons not attacked in the first run (05, 07, 08) are attacked, fixed and attacked again; 01, whose round-2 changes were not re-examined, gets a further round on those units.
