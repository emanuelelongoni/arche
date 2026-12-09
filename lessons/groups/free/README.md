# Free groups and presentations (grp.free)

Status: in progress

The cluster session for `grp.free` writes these lessons. Its plan is `lessons/blueprint/grp.free.yaml`.

## Default route

1. `01-words-and-relations.md`: Words, relations and how to specify a group that nobody handed you
2. `02-finitely-generated-groups.md`: Finitely generated groups, and a finitely generated group with a subgroup that is not
3. `03-reduced-words.md`: Reduced words and why the reduced form is unique (hard)
4. `04-free-group.md`: The free group on a set and its universal property
5. `05-cyclic-reduction.md`: Computing in a free group: cyclic reduction, conjugacy, roots and commuting elements (hard)
6. `06-rank.md`: Rank, bases and counting homomorphisms out of a free group
7. `07-presentations.md`: Presentations, relators and consequences
8. `08-von-dyck.md`: Von Dyck's theorem and proving that a presentation gives a named group
9. `09-presentations-of-standard-groups.md`: Presentations of the symmetric, polyhedral, dicyclic and other standard groups (hard)
10. `10-tietze.md`: Tietze transformations and telling presentations apart
11. `11-free-products.md`: The free product, its normal form and its universal property (hard)
12. `12-ping-pong.md`: The ping-pong lemma and free subgroups of matrix groups (hard)
13. `13-nielsen-schreier.md`: Subgroups of free groups are free: trees and Schreier transversals (hard)
14. `14-schreier-index-formula.md`: The index formula, coset graphs and finitely generated subgroups of free groups (hard)
15. `15-coset-enumeration.md`: Coset enumeration, residual finiteness and the word problem
16. `16-mixed-sheet.md`: Mixed sheet on free groups and presentations (hard)

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01-words-and-relations | 19 | 25 | 0 | 0 |
| 02-finitely-generated-groups | 16 | 22 | 0 | 0 |
| 03-reduced-words | 17 | 22 | 0 | 0 |
| 04-free-group | 17 | 18 | 0 | 0 |
| 05-cyclic-reduction | 18 | 17 | 0 | 0 |
| 06-rank | 16 | 20 | 0 | 0 |
| 07-presentations | 16 | 20 | 0 | 0 |
| 08-von-dyck | 16 | 26 | 0 | 0 |
| 09-presentations-of-standard-groups | not written | | | |
| 10-tietze | not written | | | |
| 11-free-products | not written | | | |
| 12-ping-pong | not written | | | |
| 13-nielsen-schreier | not written | | | |
| 14-schreier-index-formula | not written | | | |
| 15-coset-enumeration | not written | | | |
| 16-mixed-sheet | not written | | | |

## Departures from the blueprint and decisions

- The blueprint was not on the branch when the session started, and a planning agent began a plan of its own. The blueprint arrived before any lesson was written, so the route above is the blueprint's and the session's own plan was dropped.
- The brief asked for the stronger model on lessons marked `hard: true` and for every attack. That model's allowance was exhausted for the whole working window, so writers, attackers and fixers all ran on the session's own model. Every attacker was a fresh agent given only the lesson file.
- Second run (5 December 2026): no lesson had been pushed in the first run, so the route starts again at lesson 01. Every writer, attacker and fixer is a fresh subagent on the one model named for the run; each attacker is given only the lesson file. Lessons go through the loop two at a time.
- `coverage.yaml` maps each item of the session's private must-cover list to the units that cover it, and is updated with every lesson.

## Written from 9 December 2026, not yet attacked

These lessons were written by a writer only, on the owner's instruction that attack and fix are done separately. Each passes the gate; none has been attacked, and no unit of them claims the `attacked` mark. `coverage.yaml` is not updated for them, since the must-cover list is not in the repository.

| Lesson | Exercises | Attack |
|---|---:|---|
| `09-presentations-of-standard-groups.md` | 18 | not yet attacked |
| `10-tietze.md` | 17 | not yet attacked |
| `11-free-products.md` | 18 | not yet attacked |
| `12-ping-pong.md` | 18 | not yet attacked |
| `13-nielsen-schreier.md` | 20 | not yet attacked |
| `14-schreier-index-formula.md` | 22 | not yet attacked |
