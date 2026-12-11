# Homomorphisms and the isomorphism theorems (grp.homs)

Status: in progress

The cluster blueprint `lessons/blueprint/grp.homs.yaml` was not on the orchestrating branch when this session began (17:58 UTC). Following the cluster brief, a planning subagent wrote this cluster's own route to `plan.yaml` from the scope and anchors in `lessons/blueprint/clusters.yaml`. The lessons follow `plan.yaml`. If the blueprint appears, lessons not yet started will follow it, every id already pushed is kept, and the differences are listed below.

## Default route

1. `lesson.grp.homs.homomorphisms`: homomorphisms, kernel and image, kinds of homomorphism.
2. `lesson.grp.homs.isomorphisms`: isomorphism, invariants, groups up to isomorphism.
3. `lesson.grp.homs.maps-from-cyclic`: homomorphisms out of cyclic groups; maps fixed by generators.
4. `lesson.grp.homs.kernels-and-projections`: kernels are exactly the normal subgroups; images and preimages.
5. `lesson.grp.homs.first-isomorphism`: the universal property of the quotient and the first isomorphism theorem.
6. `lesson.grp.homs.second-isomorphism`: the second (diamond) isomorphism theorem.
7. `lesson.grp.homs.correspondence`: the correspondence theorem and the third isomorphism theorem.
8. `lesson.grp.homs.butterfly`: Zassenhaus's butterfly lemma.
9. `lesson.grp.homs.automorphisms`: automorphism groups, inner automorphisms, G/Z(G) and Inn(G).
10. `lesson.grp.homs.aut-of-cyclic`: Aut of a cyclic group and the structure of (Z/n)*.
11. `lesson.grp.homs.characteristic-subgroups`: characteristic and fully invariant subgroups; the N/C theorem.
12. `lesson.grp.homs.simple-groups`: simple groups, maximal normal subgroups, short exact sequences.
13. `lesson.grp.homs.mixed-sheet`: the mixed sheet.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|

## Departures from the blueprint

- No cluster blueprint was available; the route is `plan.yaml`, written in this session.

## Decisions
- 18:16 UTC: the stronger model named for hard lessons and for every attacker reached its usage limit (resets after this session's working window). From then on, attackers and the writers of hard lessons run on the session's own model. Each Check record says which attack rounds were made; no lesson claims an attack by the stronger model.

## Second run (5 December 2026)

- The cluster blueprint `lessons/blueprint/grp.homs.yaml` is still absent; the route stays `plan.yaml`, and every id pushed in the first run is kept.
- Every subagent (writers, attackers, fixers, checkers) runs on the one model named for this run. Two lessons are in the loop at a time: first the attacks of 05, 06 and 09, which the first run wrote but did not attack, alongside the unwritten lessons 07, 08, 10, 11, 12 and 13 in route order.
- The scripts `checks/aut_of_cyclic.py` and `checks/characteristic_subgroups.py` survive from the first run without their lessons (which were not pushed); the writers of lessons 10 and 11 reuse or replace them.
- The `attack` records of lessons 01 to 04 gained a `note` saying what each of their two rounds examined, as the second-run rules ask; the records themselves are unchanged.
- Lesson 05 held a proof of another cluster's statement (`grp.foundations.cyclic-classification.proof-kernel-of-the-power-map`). The second-run rules allow units only in this cluster's namespace, so the fixer of lesson 05 moves that argument into a unit with a `grp.homs` id, and the proof itself stays offered in `proposals.yaml` under `cross_cluster_proofs`.
