# Finite p-groups (grp.pgroups)

Status: in progress

Test lessons of the cluster `grp.pgroups`, written to the blueprint `lessons/blueprint/grp.pgroups.yaml`. Each lesson passes through a writer, an attacker that sees only the lesson's text, a fixer and a second attacker before it is committed. Nothing here has been read by a mathematician.

## Default route

1. `01-centre.md` (`lesson.grp.pgroups.centre`): The centre of a p-group is not trivial.
2. `02-order-p-squared.md` (`lesson.grp.pgroups.order-p-squared`): Groups of order p^2 are abelian.
3. `03-normal-meets-centre.md` (`lesson.grp.pgroups.normal-meets-centre`): Normal subgroups meet the centre.
4. `04-subgroups-of-every-order.md` (`lesson.grp.pgroups.subgroups-of-every-order`): Subgroups, and normal subgroups, of every order.
5. `05-normalisers-grow.md` (`lesson.grp.pgroups.normalisers-grow`): Normalisers grow, and maximal subgroups are normal of index p.
6. `06-elementary-abelian.md` (`lesson.grp.pgroups.elementary-abelian`): Elementary abelian groups are vector spaces.
7. `07-frattini-and-burnside-basis.md` (`lesson.grp.pgroups.frattini-and-burnside-basis`): The Frattini subgroup of a p-group and the Burnside basis theorem.
8. `08-counting-subgroups.md` (`lesson.grp.pgroups.counting-subgroups`): Counting subgroups modulo p.
9. `09-class-two-and-order-p-cubed.md` (`lesson.grp.pgroups.class-two-and-order-p-cubed`): Commutators in class two and the shape of a non-abelian group of order p^3.
10. `10-order-p-cubed.md` (`lesson.grp.pgroups.order-p-cubed`): The groups of order p^3.
11. `11-cyclic-maximal-subgroup.md` (`lesson.grp.pgroups.cyclic-maximal-subgroup`): p-groups with a cyclic subgroup of index p.
12. `12-unique-subgroup-of-order-p.md` (`lesson.grp.pgroups.unique-subgroup-of-order-p`): p-groups with a unique subgroup of order p.
13. `13-extraspecial.md` (`lesson.grp.pgroups.extraspecial`): Extraspecial groups.
14. `14-automorphisms.md` (`lesson.grp.pgroups.automorphisms`): Automorphisms of p-groups.
15. `15-order-16-outline.md` (`lesson.grp.pgroups.order-16-outline`): Order 16 in outline: the fourteen groups.
16. `16-mixed-sheet.md` (`lesson.grp.pgroups.mixed-sheet`): Mixed sheet on p-groups.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01 centre | 17 | 14 (two rounds) | 0 | 0 |
| 02 order-p-squared | 17 | 16 (two rounds) | 0 | 0 |
| 03 normal-meets-centre | 18 | 14 (two rounds) | 0 | 0 |
| 04 subgroups-of-every-order | 17 | 15 (two rounds) | 0 | 0 |
| 05 normalisers-grow | 17 | 14 (two rounds) | 0 | 0 |
| 06 elementary-abelian | 19 | 15 (two rounds) | 0 | 0 |
| 07 frattini-and-burnside-basis | 16 | 15 (two rounds) | 0 | 0 |
| 08 counting-subgroups | 18 | 15 (two rounds) | 0 | 0 |
| 09 class-two-and-order-p-cubed | 17 | 14 (two rounds) | 0 | 0 |
| 10 order-p-cubed | 18 | 11 (round 1) | 0 | 0 |
| 11 cyclic-maximal-subgroup | not written | | | |
| 12 unique-subgroup-of-order-p | not written | | | |
| 13 extraspecial | not written | | | |
| 14 automorphisms | not written | | | |
| 15 order-16-outline | not written | | | |
| 16 mixed-sheet | not written | | | |

## Departures from the blueprint

- The blueprint arrived after a planning subagent had drafted a route of its own; that draft was discarded unpushed, and the blueprint's route and ids are followed.
- The session was told to run attackers, and writers of lessons marked `hard`, on a stronger model. That model's allowance ran out at 18:15 UTC, before the first attack finished, and does not reset until after the session's end. From then on, attackers and hard writers ran on the session's own model, each a fresh subagent that saw only the lesson file (attackers) or the brief (writers).

- Second run (from 5 December 2026): every subagent (writers, attackers, fixers) runs on one model, and two lessons are kept in the loop at a time. Lesson 03 had not been attacked in the first run and is attacked first; lessons 01, 02 and 04 get a second round on their changed units and on the units that had an `error` or `gap` objection.
- Lesson 05: the blueprint's id `grp.pgroups.normalisers-grow.proof-fixed-cosets` was already defined, as a cross-cluster proof, in `lessons/groups/actions/08-fixed-point-congruence.md`. Lesson 05 cites that unit and gives its own full proof by the same idea under `grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets`. The blueprint's technique ids `tech.quotient-by-a-central-subgroup` (not in the registry) and `tech.restrict-an-action-to-a-subgroup` (spelled `tech.restrict-the-action-to-a-subgroup`) are replaced by registry ids. Added: a second proof of `grp.pgroups.subgroups-subnormal`, a proof of `grp.pgroups.homomorphism-onto-c-p`, three false statements and three examples.
- Lesson 06: adds binary linear codes and the Hamming codes (the code as the kernel of the syndrome homomorphism), a third proof of the subgroup count, a second proof of the complements theorem and a false statement on the Prüfer group. The blueprint's theme on minimal normal subgroups of p-groups is already a theorem of lesson 03, so Exercise 14 proves instead that an abelian minimal normal subgroup of any finite group is elementary abelian. The blueprint's `tech.linearise-over-f-p` is not in the registry; `tech.do-linear-algebra-over-fp` is used.
- Lesson 07: commutators follow the library's convention $[x,y] = xyx^{-1}y^{-1}$, so the identity writing a commutator as a product of squares is stated in that form. Added second proofs of the maximal-subgroup count (two), of the criterion for being cyclic and of the theorem on Frattini subgroups of subgroups and quotients; false statements for finite groups that are not p-groups ($C_6$, $S_3$) and for $C_{p^\infty}$; three examples. Two exercise themes are parts of the basis theorem, and Exercises 13 and 16 replace them. Technique ids of the blueprint not in the registry are replaced (see `proposals.yaml`).
- Lesson 08: adds the lemma `grp.pgroups.maximal-subgroups-containing-a-subgroup` and a proof of `grp.pgroups.counting-normal-subgroups` (the blueprint gave none); the blueprint's theme on non-normal subgroups is already Exercise 15 of lesson 05, so Exercise 4 counts all subgroups modulo p instead. The Frobenius congruence and the congruence 1 + p modulo p^2 for groups of odd order are mentioned without a general proof; Exercise 16 proves one case and shows a case failing for p = 2. One witness in Exercise 10 (a group of order 32) is stated as found by computer and asserted by the script.
- Lesson 09: identities are in the library's convention $[x,y] = xyx^{-1}y^{-1}$ (they read the same in the other convention when $G' \le Z(G)$). The blueprint's witness for `grp.pgroups.false-commutator-multiplicative` ($S_3$ with $x$ a 3-cycle) is a counterexample only in the other convention, so the witness is in $D_8$ ($x = y = s$, $z = r$), valid in both conventions. The theorem on a central quotient of order $p^2$ is stated for any group; added three proofs, an example on the cubing maps of the groups of order 27, and two false statements (witnesses $C_3 \wr C_3$ and the Heisenberg group over $\mathbb{Z}/9$). Exercise themes already set in lessons 01 to 03 are replaced by new exercises.
- Lesson 10: the five groups of order $p^3$ are defined once in `grp.pgroups.order-p-cubed-models`; two recognition theorems (Heisenberg type and $C_{p^2} \rtimes C_p$ type) carry the classification for odd $p$. The main theorem's two proofs are complementary (all $p$; $p = 2$ separately), as the lesson says. The invariants table adds subgroups of order $p^2$ and the order of the centre. Added a false statement on $\Omega$ beyond order $p^3$ (witness $C_3 \wr C_3$). The Sylow exercise theme is Exercise 7, which cites the Sylow cluster.

## Written from 9 December 2026, not yet attacked

These lessons were written by a writer only, on the owner's instruction that attack and fix are done separately. Each passes the gate; none has been attacked, and no unit of them claims the `attacked` mark. `coverage.yaml` is not updated for them, since the must-cover list is not in the repository.

| Lesson | Exercises | Attack |
|---|---:|---|
| `11-cyclic-maximal-subgroup.md` | 21 | not yet attacked |
| `12-unique-subgroup-of-order-p.md` | 17 | not yet attacked |
| `13-extraspecial.md` | 17 | not yet attacked |
| `14-automorphisms.md` | 17 | not yet attacked |
