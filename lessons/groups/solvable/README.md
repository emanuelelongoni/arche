# Commutators and solvable groups (grp.solvable)

Status: in progress

## Source of the route

When this session started, the blueprint `lessons/blueprint/grp.solvable.yaml` was not in the checkout, so the cluster follows its own route, `plan.yaml` in this directory, written from the cluster's scope and anchors in `lessons/blueprint/clusters.yaml`. At 18:23 UTC the orchestrating session reported that no blueprint will be written for this cluster, so `plan.yaml` is the route.

## Default route

1. `01-commutators.md`: commutators, their identities, commutator subgroups $[H,K]$, and the power rules when $[x,y]$ is central.
2. `02-derived-subgroup.md`: the derived subgroup as the smallest normal subgroup with abelian quotient; the abelianisation.
3. `03-derived-series.md`: the derived series and the equivalent definitions of a solvable group.
4. `04-closure-properties.md`: subgroups, quotients and extensions of solvable groups.
5. `05-orders-and-symmetric-groups.md`: which finite groups are solvable; special orders; $S_n$ for $n \ge 5$; Burnside and the odd order theorem as statements.
6. `06-minimal-normal-and-maximal-subgroups.md`: minimal normal subgroups are elementary abelian; maximal subgroups have prime-power index.
7. `07-schur-zassenhaus.md`: a normal Hall subgroup has a complement (hard).
8. `08-hall-theorems.md`: Hall subgroups, Hall's theorems, Sylow systems in outline (hard).
9. `09-supersolvable-groups.md`: supersolvable groups (hard).
10. `10-mixed-sheet.md`: a mixed sheet on the whole cluster.

What the route reduces or leaves out is listed under `cut:` in `plan.yaml`.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| 01-commutators | 16 | 13 (two rounds) | 0 | 0 |
| 02-derived-subgroup | 15 | 13 (two rounds) | 0 | 0 |
| 03-derived-series | 15 | 14 (two rounds) | 0 | 0 |
| 04-closure-properties | 15 | 16 (two rounds) | 0 | 0 |
| 05-orders-and-symmetric-groups | 18 | 10 (round 1; round 2 pending) | 0 | 0 |
| 06-minimal-normal-and-maximal-subgroups | 18 | not yet attacked | – | 0 |

## Departures from the blueprint

None: no blueprint exists for this cluster. Departures from `plan.yaml` are listed here.

## Decisions

- Commutator convention: $[a,b] = aba^{-1}b^{-1}$ throughout the cluster.
- Models. The prompt asked for attackers and for writers of `hard` lessons on a stronger model. At 18:19 UTC the first attacker on that model was refused for a usage limit that resets at 23:00 UTC, after this session's working window closes. So every attacker and every writer, hard lessons included, runs on the session's own model. An attacker is still always a fresh agent that sees only the lesson file.
- Second run (5 December 2026). Every subagent (writers, attackers, fixers) runs on Opus, the one model named for this run; no other advisor or reviewer is used. Two new lessons are in the loop at a time, in route order (05 and 06 first). Lessons 01–04 were attacked once in the first run; each now gets a second round on the units changed in round 1 and the units that had an `error` or `gap`, run alongside the new lessons. Attackers write their objections to a working file outside the repository; the fixer copies every objection and its answer into the lesson's Check record.
- `coverage.yaml` maps the must-cover items to unit ids and is updated with every lesson; `proposals.yaml` collects what writers report for other clusters.
