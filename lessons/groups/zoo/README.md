# The standard groups, one by one (grp.zoo)

Status: in progress

## Default route

1. `01-cyclic-groups-and-integers.md`: The cyclic groups C_n and the integers
2. `02-klein-four-and-elementary-abelian.md`: The Klein four-group and the elementary abelian groups
3. `03-symmetric-group-s3.md`: The symmetric group S_3
4. `04-dihedral-groups.md`: The dihedral groups D_n (hard)
5. `05-dihedral-subgroups-and-centre.md`: Inside the dihedral groups: centre, classes and every subgroup (hard)
6. `06-dihedral-group-of-order-8.md`: The dihedral group of order 8
7. `07-quaternion-group.md`: The quaternion group Q_8
8. `08-dicyclic-groups.md`: The dicyclic groups and the generalised quaternion groups (hard)
9. `09-alternating-group-a4.md`: The alternating group A_4
10. `10-symmetric-group-s4.md`: The symmetric group S_4
11. `11-a5-and-s5.md`: The groups A_5 and S_5 (hard)
12. `12-small-nonabelian-semidirect-products.md`: Three small semidirect products: orders 21, 20 and p^3
13. `13-matrix-groups-over-small-fields.md`: SL_2(F_3), GL_2(F_3) and the simple group of order 168 (hard)
14. `14-rationals-and-pruefer-groups.md`: The rationals, Q/Z, the Pruefer groups and the circle (hard)
15. `15-units-mod-n-and-infinite-dihedral.md`: Units modulo n, the infinite dihedral group and the isometries of the plane
16. `16-counterexamples-and-mixed-sheet.md`: A catalogue of counterexamples, and a mixed sheet

## Status

Objections are counted over all attack rounds. "Open" counts objections neither fixed nor answered.

| Lesson | Exercises | Objections raised | Open | Disputed units |
|---|---|---|---|---|
| 01 cyclic-groups-and-integers | 16 | 18 (one round) | 0 | 0 |
| 02 klein-four-and-elementary-abelian | 16 | 17 (two rounds) | 0 | 0 |
| 03 symmetric-group-s3 | 15 | 12 (one round) | 0 | 0 |
| 04 dihedral-groups | 16 | 22 (two rounds) | 0 | 0 |
| 05 dihedral-subgroups-and-centre | 16 | 23 (two rounds) | 0 | 0 |
| 06 dihedral-group-of-order-8 | 14 | 0 (not attacked) | 0 | 0 |
| 07 quaternion-group | 14 | 11 (one round) | 0 | 0 |
| 08 dicyclic-groups | 16 | 0 (not attacked) | 0 | 0 |
| 09 alternating-group-a4 | 16 | 0 (not attacked) | 0 | 0 |
| 10 symmetric-group-s4 | 15 | 0 (not attacked) | 0 | 0 |
| 11 a5-and-s5 | 16 | 22 (two rounds) | 0 | 0 |
| 12 small-nonabelian-semidirect-products | not yet written | – | – | – |
| 13 matrix-groups-over-small-fields | not yet written | – | – | – |
| 14 rationals-and-pruefer-groups | 18 | 11 (one round) | 0 | 0 |
| 15 units-mod-n-and-infinite-dihedral | not yet written | – | – | – |
| 16 counterexamples-and-mixed-sheet | not yet written | – | – | – |


## Departures from the blueprint

- No blueprint `lessons/blueprint/grp.zoo.yaml` existed when this cluster was started. The route follows this cluster's own plan, `plan.yaml`, written from the scope and anchors in `lessons/blueprint/clusters.yaml`.
- First run (4 December 2026): the brief asked for lessons marked `hard` to be written, and every lesson to be attacked, by a stronger model than the session's own. Its usage limit was reached at about 18:15 UTC. Writers already running on it (lessons 04, 05, 08, 14) stopped partway, and their files were finished by writers on the session's own model. From then on every writer, fixer and attacker ran on the session's own model.
- Second run (5 December 2026): every subagent (writer, attacker, fixer) runs on the one model named for the run. Attackers are separate subagents that see only the lesson file. Lessons not attacked in the first run (04, 05, 06, 08, 09, 10) get two rounds: round 1 on the whole lesson, round 2 on the units changed in round 1 and every unit that had an `error` or `gap`.
- Lesson 11 (A_5 and S_5): the count of 156 subgroups of S_5, its maximal subgroups and Sylow 2-subgroups are data-sheet rows asserted by the script, not proved; two assumes planned for it (`grp.permutations.a5-simple`, `grp.permutations.normal-subgroups-of-sn`) are connections instead, since no proof uses them; five proofs and two false statements were added; the icosahedron proof acts on the five triples of perpendicular edge axes.

## Coverage

`coverage.yaml` maps each item of the cluster's must-cover list to the units that cover it.
