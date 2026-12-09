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
| 02-generators | 16 | 19 | 0 | none |
| 03-converse-of-lagrange | 15 | 21 | 0 | none |
| 04-primary-decomposition | 15 | 17 | 0 | none |
| 05-p-groups | 17 | 16 | 0 | none |
| 06-finite-structure | 15 | 22 | 0 | none |
| 07-invariant-factors | 17 | 13 | 0 | none |
| 08-characters | 17 | 23 | 0 | none |
| 09-free-abelian | 17 | 23 | 0 | none |

State of each lesson: 01, 02, 03 and 04 attacked twice and fixed twice (done; the second rounds of 02 and 03 ran in the second run). 05 written, attacked twice and fixed twice (done). 06 written, attacked twice and fixed twice (done). 07 written, attacked twice and fixed twice (done). 08 written, attacked twice and fixed twice (done). 09 written, attacked twice and fixed twice (done). 10 written and under attack; 11 being written.

## Second run (from 5 December 2026)

- Every subagent of the second run (writers, attackers, fixers) runs on the one model named for the run.
- `coverage.yaml` maps each item of the cluster's private must-cover list to the units that cover it; it is updated with every lesson.
- The scripts `checks/p_groups.py` and `checks/invariant_factors.py` were pushed in the first run without their lessons, which were lost. The writers of 05 and 07 rewrite them to match the new lessons.

## Departures from the blueprint

- **No blueprint.** `lessons/blueprint/grp.abelian.yaml` was not on the branch when this session started (17:43 UTC, 4 December 2026), so the cluster follows its own route, `plan.yaml`, written by a planning subagent from the cluster's scope and anchors in `clusters.yaml`. The orchestrating session confirmed at 18:23 UTC that no blueprint will come for this cluster, so `plan.yaml` is the route.
- **References.** The gate does not read `plan.yaml`, so lessons cite by id only anchors, registry techniques and units already written; units planned but not yet written are named in prose.
- **Models.** The session prompt asked for every attacker, and the writers of lessons marked `hard`, to run on a stronger model. That model's usage limit was reached at about 18:15 UTC and resets after this session's deadline, so from then on attackers and hard-lesson writers ran on the session's own model, each as a fresh subagent that saw only the lesson file. Lessons whose attackers ran on the session's own model are listed in the status table.
- **Lesson 07.** The planned ids `grp.abelian.eg-order-16` and `grp.abelian.eg-order-540` are kept but carry different content (which classes of order 16 are unit groups; conversions for order 540), because listing all groups of orders 16 and 540 is set as exercises and an example before them would give the answers away. Proof B of the invariant factors goes through a new lemma, `grp.abelian.lift-cosets-mod-exponent-element`, rather than the prime-by-prime route of `x.grp.abelian.p-groups.14`.
- **Lesson 06.** Uniqueness of the type of a p-group became its own theorem, `grp.abelian.type-of-p-group-unique`, so that it could carry two proofs; `grp.abelian.finite-structure` is proved from it one prime at a time.

## Written from 9 December 2026, not yet attacked

These lessons were written by a writer only, on the owner's instruction that attack and fix are done separately. Each passes the gate; none has been attacked, and no unit of them claims the `attacked` mark. `coverage.yaml` is not updated for them, since the must-cover list is not in the repository.

| Lesson | Exercises | Attack |
|---|---:|---|
| `11-divisible.md` | 19 | not yet attacked |
| `12-not-sums-of-cyclics.md` | 18 | not yet attacked |
| `13-mixed-sheet.md` | 21 | not yet attacked |
