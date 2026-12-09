# Nilpotent groups, the Frattini and Fitting subgroups

Status: in progress

Cluster `grp.nilpotent`.

## Default route

1. `01-central-series.md`: the upper and lower central series, central series in general, and why the two series have the same length.
2. `02-nilpotent-groups.md`: nilpotent groups and their class; subgroups, quotients and products; normal subgroups meet the centre; nilpotent implies solvable.
3. `03-p-groups-nilpotent.md`: finite p-groups are nilpotent, the unitriangular groups, and bounds on the class.
4. `04-commutator-calculus.md`: the Hall-Witt identity, the three subgroups lemma and the commutator relations between series terms.
5. `05-normaliser-condition.md`: normalisers grow, every subgroup is subnormal, maximal subgroups are normal.
6. `06-finite-characterisation.md`: the equivalent descriptions of a finite nilpotent group.
7. `07-class-two.md`: groups of class two, their identities and the commutator pairing.
8. `08-stability-groups.md`: automorphisms that stabilise a series.
9. `09-frattini-subgroup.md`: the Frattini subgroup and non-generators.
10. `10-frattini-nilpotent.md`: Frattini's theorem, and nilpotency modulo the Frattini subgroup.
11. `11-fitting-subgroup.md`: Fitting's theorem and the Fitting subgroup.
12. `12-fitting-self-centralising.md`: in a solvable group the Fitting subgroup contains its centraliser.
13. `13-infinite-nilpotent.md`: infinite nilpotent groups in outline.
14. `14-mixed-sheet.md`: the mixed sheet.

Lessons 05 to 14 are planned and are written in the second run; this list is updated as they are.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01 central-series | 17 | 27 (two rounds) | 0 | none |
| 02 nilpotent-groups | 16 | 22 (two rounds) | 0 | none |
| 03 p-groups-nilpotent | 16 | 24 (two rounds) | 0 | none |
| 04 commutator-calculus | 18 | 19 (two rounds) | 0 | none |
| 05 normaliser-condition | 17 | 22 (two rounds) | 0 | none |
| 06 finite-characterisation | 19 | 24 (two rounds) | 0 | none |
| 07 class-two | 17 | 17 (round 1; round 2 pending) | 0 | none |
| 08 stability-groups | 15 | 18 (round 1; round 2 pending) | 0 | none |

## Decisions

- 4 December 2026: the blueprint `lessons/blueprint/grp.nilpotent.yaml` arrived, partly written, a few minutes after work started. A route of our own was begun and then dropped before any lesson was written from it; the lessons follow the blueprint.
- Several technique ids in the blueprint are not in the registry. Four are taken as the registry's existing moves: `tech.induct-on-order` as `tech.induct-on-the-order`; `tech.smallest-witness-search` and `tech.compute-in-a-small-group` as `tech.search-the-small-groups-first`; `tech.embed-in-a-known-group` as `tech.realise-inside-a-concrete-group`. The other seven are proposed in `proposals.yaml`.
- There is no must-cover list for this cluster; `coverage.yaml` is an empty mapping.
- 4 December 2026, about 18:20 UTC: the stronger model named for hard writers and for every attacker hit its usage limit, which resets after this session's deadline. From then on, hard lessons were written and every attack was run on the session's own model, each attacker still a fresh subagent given only the lesson file. Lesson Check records name the attacks as they were run.
- 5 December 2026, second run: every subagent (writers, attackers, fixers) runs on the one model named for the run. Two lessons are kept in the loop at once: the attacks of lessons 01 to 04, which were written but not attacked in the first run, run alongside the new lessons 05 onward in route order. The check scripts `checks/normaliser_condition.py` and `checks/finite_characterisation.py` were pushed in the first run without their lessons; the writers of lessons 05 and 06 complete them.

## Written from 9 December 2026, not yet attacked

These lessons were written by a writer only, on the owner's instruction that attack and fix are done separately. Each passes the gate; none has been attacked, and no unit of them claims the `attacked` mark. Their writers' departures from the plan are recorded in each lesson's Check record. `coverage.yaml` is not updated for them, since the must-cover list is not in the repository.

| Lesson | Exercises | Attack |
|---|---:|---|
| `09-frattini-subgroup.md` | 17 | not yet attacked |
