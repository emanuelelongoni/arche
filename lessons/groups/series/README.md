# Series, chain conditions and decompositions (grp.series)

Status: in progress

The lessons of the cluster `grp.series` of Archē's test lessons on group theory. No blueprint file for this cluster was available when the session started, so the route below follows the cluster session's own plan, [`plan.yaml`](plan.yaml), written from the scope and anchors in `lessons/blueprint/clusters.yaml`.

## Default route

1. `01-subnormal-series.md`: subnormal subgroups, normal and subnormal series, refinements.
2. `02-composition-series.md`: composition series and composition factors; every finite group has one.
3. `03-schreier-jordan-holder.md`: the Schreier refinement theorem and the Jordan–Hölder theorem, by more than one proof.
4. `04-minimal-normal-subgroups.md`: minimal normal subgroups and characteristically simple groups.
5. `05-chief-series.md`: chief series and chief factors.
6. `06-chain-conditions.md`: the chain conditions, groups with composition series, groups with operators in outline.
7. `07-indecomposable-groups.md`: indecomposable groups and the existence of a decomposition.
8. `08-fitting-lemma.md`: normal endomorphisms and Fitting's lemma.
9. `09-krull-remak-schmidt.md`: the Krull–Remak–Schmidt theorem and cancellation.
10. `10-mixed-sheet.md`: mixed sheet.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| (filled in as lessons are finished) | | | | |

## Departures from the blueprint

- No blueprint for `grp.series` was available when the session started, so lessons 01–08 were planned and written from the cluster session's own route, [`plan.yaml`](plan.yaml). The orchestrator's blueprint `lessons/blueprint/grp.series.yaml` (14 lessons) arrived at about 18:25 UTC, when lessons 01–08 were written or being written. Every id already written is kept. Lessons started after that follow the blueprint: `09-krull-remak-schmidt` follows the blueprint's entry of that slug, and the mixed sheet will follow the blueprint's mixed sheet.
- How the blueprint's fourteen lessons map onto this route: the blueprint's `subnormal-subgroups` and `series-and-refinements` are both in `01-subnormal-series`; `composition-series` is `02`; `schreier-refinement` and `jordan-holder` are both in `03-schreier-jordan-holder`; `composition-factors-in-practice` is partly in `02` (cyclic groups, small groups, counting composition series); `groups-with-operators` is the outline section of `06-chain-conditions`; `minimal-normal-subgroups`, `chief-series`, `chain-conditions`, `indecomposable-groups`, `fitting-lemma`, `krull-remak-schmidt` and `mixed-sheet` are `04` to `10`. Statement ids that the blueprint plans under other names (for example `grp.series.maximal-normal-subgroup`, `grp.series.socle`, `grp.series.chief-jordan-holder`) are not all written under those ids; the README's status table and `proposals.yaml` record which blueprint lessons have no lesson of their own yet. If time remains, `composition-factors-in-practice` and `groups-with-operators` will be written as lessons of their own, placed before the mixed sheet.
- The session was told to run attackers, and writers of hard lessons, on a stronger model. That model's allowance ran out at about 18:15 UTC and does not return before the session ends, so from then on every writer, attacker and fixer ran on the session's own model. The attacks are therefore by a model of the same family as the writers, which makes them weaker evidence than planned.
