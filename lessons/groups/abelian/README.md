# Abelian groups (grp.abelian)

Status: in progress

The lessons of the `grp.abelian` cluster: finite abelian groups first, then free and finitely generated abelian groups, then divisible groups. Every lesson is `draft`; nothing here has been read by a mathematician.

## Default route

1. `01-exponent.md`: the exponent of a group and elements of largest order.
2. `02-generators.md`: generating sets of abelian groups and how many generators a subgroup needs.
3. `03-converse-of-lagrange.md`: Cauchy's theorem for abelian groups, the converse of Lagrange, and CLT groups.
4. `04-primary-decomposition.md`: the primary decomposition of a finite abelian group.
5. `05-p-groups.md`: finite abelian p-groups, splitting off a cyclic factor.
6. `06-finite-structure.md`: the structure theorem for finite abelian groups, uniqueness and the isomorphism test.
7. `07-invariant-factors.md`: invariant factors, and counting the abelian groups of a given order.
8. `08-characters.md`: characters, duality, and subgroups against quotients.
9. `09-free-abelian.md`: free abelian groups, bases, rank and subgroups.
10. `10-smith-normal-form.md`: Smith normal form, torsion, and finitely generated abelian groups.
11. `11-divisible.md`: divisible groups, Q, Q/Z, the Prüfer groups and their structure.
12. `12-not-sums-of-cyclics.md`: a first look at abelian groups that are not direct sums of cyclic groups.
13. `13-mixed-sheet.md`: mixed sheet.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01-exponent | 15 | 16 | 0 | none |

State of each lesson: 01 attacked twice and fixed twice (done).

## Departures from the blueprint

- **No blueprint.** `lessons/blueprint/grp.abelian.yaml` was not on the branch when this session started (17:43 UTC, 4 December 2026), so the cluster follows its own route, `plan.yaml`, written by a planning subagent from the cluster's scope and anchors in `clusters.yaml`. The orchestrating session confirmed at 18:23 UTC that no blueprint will come for this cluster, so `plan.yaml` is the route.
- **References.** The gate does not read `plan.yaml`, so lessons cite by id only anchors, registry techniques and units already written; units planned but not yet written are named in prose.
- **Models.** The session prompt asked for every attacker, and the writers of lessons marked `hard`, to run on a stronger model. That model's usage limit was reached at about 18:15 UTC and resets after this session's deadline, so from then on attackers and hard-lesson writers ran on the session's own model, each as a fresh subagent that saw only the lesson file. Lessons whose attackers ran on the session's own model are listed in the status table.
