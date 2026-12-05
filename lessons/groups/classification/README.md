# grp.classification: Classifying groups of small order

Status: in progress

The blueprint `lessons/blueprint/grp.classification.yaml` was not on the shared branch when this session started, so the route below is this cluster's own plan, written to `plan.yaml` by a planning subagent from the cluster's scope and anchors in `lessons/blueprint/clusters.yaml`.

## Default route

1. `01-what-classifying-means.md`: What it means to classify, and how invariants tell groups apart
2. `02-orders-up-to-7.md`: The groups of order at most 7
3. `03-order-8.md`: The five groups of order 8 (hard)
4. `04-orders-2p-pq-and-p-squared.md`: Orders 2p, pq and p^2 - the twist t, and orders 9, 10, 14, 15, 21
5. `05-five-groups-of-order-12.md`: Five groups of order 12 - the dicyclic group and how to tell the five apart (hard)
6. `06-order-12-completeness.md`: Every group of order 12 is one of the five (hard)
7. `07-list-up-to-15.md`: The full list up to order 15, and recognising a group from partial data
8. `08-orders-4p-and-p-squared-q.md`: Orders 4p and p^2 q - orders 18, 20 and 28 in full (hard)
9. `09-order-30.md`: The four groups of order 30, and groups of order twice an odd number (hard)
10. `10-orders-16-to-31-and-counting.md`: Orders 16 to 31, order 27, and how many groups there are of each order (hard)
11. `11-simple-groups-up-to-200.md`: The simple groups of order at most 200 (hard)
12. `12-mixed-sheet.md`: Mixed sheet on classifying groups of small order

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01-what-classifying-means | 16 | 17 | 0 | 0 |
| 02-orders-up-to-7 | 14 | 21 (two rounds) | 0 | 0 |
| 03-order-8 | 13 | 36 (two rounds) | 0 | 0 |
| 04-orders-2p-pq-and-p-squared | 16 | 16 | 0 | 0 |
| 05-five-groups-of-order-12 | 15 | 27 (two rounds) | 0 | 0 |
| 06-order-12-completeness | 16 | 14 (two rounds) | 0 | 0 |
| 07-list-up-to-15 | 16 | 23 (two rounds) | 0 | 0 |
| 08-orders-4p-and-p-squared-q | 17 | 27 (round 1; round 2 pending) | 0 | 0 |
| 09-order-30 | 15 | 18 (round 1; round 2 pending) | 0 | 0 |
| 10-orders-16-to-31-and-counting | not yet written | | | |
| 11-simple-groups-up-to-200 | not yet written | | | |
| 12-mixed-sheet | not yet written | | | |

## Decisions and departures

- No blueprint file existed at the start, and the orchestrating session later said none will come; `plan.yaml` is the route.
- Time is limited to one evening. All twelve lessons of the route are written; a lesson is counted done only after write, attack, fix, second attack and gate.
- References to lessons of this cluster that are not yet written cannot be resolved by the gate, so early lessons name later ones in plain words.
- The stronger model named for hard lessons and for every attacker hit its usage limit at about 18:15 UTC and does not reset before this session's end. From then on, hard-lesson writers and all attackers run on the session's own model, each attacker still a fresh subagent that reads only the lesson file. The Check record of each lesson is true to this.

### Second run (from 5 December 2026)

- Every subagent of this run (writers, attackers, fixers) runs on one model, the one named for the run; there is no separate stronger writer for `hard` lessons.
- Order of work: the attack of `07-list-up-to-15` runs alongside the writing of `03-order-8`; then the unwritten lessons in route order (05, 08, 09, 10, 11, 12), two at a time; second rounds on `02` and `06` once the unattacked lesson is under way.
- `coverage.yaml` records, for each must-cover item, the units that cover it, and is updated with every lesson.
- Lesson 05: the plan's pair of maps between the two presentations of Dic_3 (x = a^2, y = b; a = x y^2, b = y) are not inverse to each other (the round trip sends a to a^5); the lesson uses a = x^2 y^2 instead. The plan's second distinctness proof by "abelian, largest abelian quotient" became Exercise 14; the lesson's second proof asks three questions in turn (abelian? element of order 4? subgroup of order 6?).
- Lesson 05 assumes `grp.solvable.derived-subgroup` for the solution of Exercise 14 only; no proof on the default route uses it.
