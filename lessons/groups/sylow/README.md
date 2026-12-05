# The Sylow theorems and their uses (grp.sylow)

Status: in progress

No blueprint for this cluster (`lessons/blueprint/grp.sylow.yaml`) was present when this session started, so the session planned its own route, recorded in [`plan.yaml`](plan.yaml). Every anchor id of `grp.sylow` in `lessons/blueprint/clusters.yaml` is owned by exactly one lesson of that plan.

## Default route

1. `01-sylow-subgroups.md`: Sylow subgroups as maximal p-subgroups, and what follows from maximality alone.
2. `02-existence.md`: a subgroup of the full p-power order exists, by three proofs with different ideas.
3. `03-conjugacy-and-counting.md`: the Sylow subgroups are conjugate, their number is 1 mod p and equals the index of a normaliser; every p-subgroup lies in one.
4. `04-normalisers-and-inheritance.md`: normalisers of Sylow subgroups, the Frattini argument, Sylow subgroups of subgroups, quotients and products.
5. `05-sylow-in-concrete-groups.md`: Sylow subgroups of symmetric, alternating, dihedral and linear groups.
6. `06-order-pq.md`: the groups of order pq, with presentations.
7. `07-forcing-a-normal-sylow.md`: arithmetic on n_p alone, and the index of the smallest prime.
8. `08-counting-elements.md`: counting elements of prime order; orders p^2 q, pqr, 12 and 30.
9. `09-no-simple-below-60.md`: no non-abelian simple group has order below 60.
10. `10-order-60-and-168.md`: a simple group of order 60 is A_5; a first look at order 168.
11. `11-mixed-sheet.md`: the mixed sheet.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01-sylow-subgroups | 19 | 16 (two rounds) | 0 | 0 |
| 02-existence | 20 | 10 (two rounds) | 0 | 0 |
| 03-conjugacy-and-counting | 19 | 17 (two rounds) | 0 | 0 |
| 04-normalisers-and-inheritance | 20 | 12 (two rounds) | 0 | 0 |
| 05-sylow-in-concrete-groups | 19 | 19 (two rounds) | 0 | 0 |
| 06-order-pq | 17 | 11 (two rounds) | 0 | 0 |
| 07-forcing-a-normal-sylow | 16 | 18 (two rounds) | 0 | 0 |
| 08-counting-elements | 18 | 16 (two rounds) | 0 | 0 |
| 09-no-simple-below-60 | 18 | 17 (round 1; round 2 pending) | 0 | 0 |
| 10-order-60-and-168 | 18 | 0 (not yet attacked) | 0 | 0 |

## Departures from a blueprint

- The route was planned here, not by the orchestrating session (see above).
- In the first run, lessons referred to sibling lessons not yet written in words, not by id, because the gate then resolved only written units, anchors and blueprint ids. From the second run the cluster's own `plan.yaml` ids also resolve, so new lessons cite planned ids.

## Coverage

[`coverage.yaml`](coverage.yaml) maps each item of the private must-cover list given to this cluster to the unit ids that cover it (`[]` for an item not yet covered). It is updated in the same commit as every lesson.

## Decisions in the second run (5 December 2026)

- Order of work: two lessons in the loop at once. First the attack, fix and second attack of 03 and 07, which the first run pushed unattacked; then the second round on 06 (its seven changed units); then the unwritten lessons in route order: 02, 04, 05, 08, 09, 10, 11.
- Every attacker is given only the lesson file and writes its objections to a scratch file; the fixer records each objection and its answer in the lesson's Check record. Every lesson gets a second round on its changed units and its `error` and `gap` units, followed by a fixer that records that round.
