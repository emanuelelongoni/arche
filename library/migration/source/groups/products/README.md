# Direct and semidirect products (grp.products)

Status: in progress

Test lessons for the cluster `grp.products`, written by one cluster session from the blueprint `lessons/blueprint/grp.products.yaml`. Nothing here has been read by a mathematician; every lesson is `draft`, and each unit says how it was checked.

## Default route

1. `01-direct-product.md`: The external direct product.
2. `02-internal-direct-product.md`: Recognising a direct product inside a group.
3. `03-crt.md`: The Chinese remainder theorem for cyclic groups.
4. `04-homs-and-automorphisms-of-products.md`: Homomorphisms of products, automorphisms and cancellation (hard).
5. `05-goursat.md`: Subgroups of a direct product, subdirect products and Goursat's lemma (hard).
6. `06-infinite-products-and-direct-sums.md`: Products and direct sums of infinitely many groups.
7. `07-semidirect-product.md`: The external semidirect product.
8. `08-internal-semidirect-product.md`: Recognising a semidirect product inside a group.
9. `09-complements-and-splitting.md`: Complements, sections and split extensions.
10. `10-semidirect-families.md`: Families built as semidirect products: dihedral, affine, symmetric, Euclidean.
11. `11-holomorph.md`: The holomorph.
12. `12-semidirect-isomorphism-criterion.md`: When two semidirect products are isomorphic (hard).
13. `13-order-pq-and-metacyclic.md`: Building groups of a given order: pq, 2p, 12 and cyclic-by-cyclic groups.
14. `14-central-products.md`: Central products.
15. `15-wreath-product.md`: The wreath product (hard).
16. `16-mixed-sheet.md`: Mixed sheet: products of every kind.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01 direct-product | 18 | 38 (two rounds) | 0 | none |
| 02 internal-direct-product | 20 | 21 (two rounds) | 0 | none |
| 03 crt | 20 | 22 (two rounds) | 0 | none |
| 04 homs-and-automorphisms-of-products | 21 | 22 (two rounds) | 0 | none |
| 05 goursat | 20 | 25 (two rounds) | 0 | none |
| 06 infinite-products-and-direct-sums | 20 | 19 (two rounds) | 0 | none |
| 07 semidirect-product | 20 | 15 (two rounds) | 0 | none |
| 08 internal-semidirect-product | 21 | 27 (two rounds) | 0 | none |
| 09 complements-and-splitting | 20 | not yet attacked | | |
| 10 semidirect-families | not written | | | |
| 11 holomorph | not written | | | |
| 12 semidirect-isomorphism-criterion | not written | | | |
| 13 order-pq-and-metacyclic | not written | | | |
| 14 central-products | not written | | | |
| 15 wreath-product | not written | | | |
| 16 mixed-sheet | not written | | | |

## Departures from the blueprint

- The blueprint was not in this session's checkout when it started. A route of the session's own was drafted and then discarded unused when the blueprint arrived, before any lesson was written; every lesson follows the blueprint.

- First run: lesson 13 (`order-pq-and-metacyclic`) was started early, alongside lessons 01 to 04, because it carries many of the cluster's must-cover items. Only lessons 01 and 02 were pushed before the run was cut off; the rest was lost and is rewritten in the second run.
- First run: the session was told to give hard lessons and every attack to a stronger model. That model's allowance ran out at 18:15 UTC, before any lesson was finished, and does not return before the session ends. Every writer, attacker and fixer of this cluster therefore ran on the session's own model. An attacker is still a fresh agent that sees only the lesson file.

## Second run (from 5 December 2026)

- Every subagent (writers, attackers, fixers, second attackers) runs on Opus. An attacker is a fresh agent given only the lesson file; a second attacker is given the lesson and the list of changed and `error`/`gap` units.
- Order of work: lessons 01 and 02, pushed unattacked in the first run, are attacked, fixed and attacked again first; new lessons follow in route order, two lessons in the loop at a time.
- A lesson that does not yet pass the gate is committed under `drafts/` with its script, and moved back when it passes.
- `coverage.yaml` maps each item of the session's private must-cover list to the units that cover it, by number and id only.

## Written from 9 December 2026, not yet attacked

These lessons were written by a writer only, on the owner's instruction that attack and fix are done separately. Each passes the gate; none has been attacked, and no unit of them claims the `attacked` mark. `coverage.yaml` is not updated for them, since the must-cover list is not in the repository.

| Lesson | Exercises | Attack |
|---|---:|---|
| `10-semidirect-families.md` | 21 | not yet attacked |
| `11-holomorph.md` | 20 | not yet attacked |
| `12-semidirect-isomorphism-criterion.md` | 20 | not yet attacked |
