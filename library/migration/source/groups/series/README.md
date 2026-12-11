# Series, chain conditions and decompositions (grp.series)

Status: in progress

The lessons of the cluster `grp.series` of Archē's test lessons on group theory. No blueprint file for this cluster was available when the session started, so the route below follows the cluster session's own plan, [`plan.yaml`](plan.yaml), written from the scope and anchors in `lessons/blueprint/clusters.yaml`.

## Default route

The route of the second run follows the blueprint `lessons/blueprint/grp.series.yaml` for every lesson not written in the first run.

1. `01-subnormal-series.md`: subnormal subgroups, their defect and the normal closure series; series, refinements and equivalence (blueprint: `subnormal-subgroups`, and the definitions of `series-and-refinements`).
2. `02-series-and-refinements.md`: factors, the order formula, induced series on subgroups and quotients, splicing, classes of groups closed under extensions.
3. `03-composition-series.md`: composition series, maximal normal subgroups, existence for finite groups, cyclic and abelian groups.
4. `04-schreier-refinement.md`: the Schreier refinement theorem.
5. `05-jordan-holder.md`: the Jordan–Hölder theorem, by more than one proof.
6. `06-composition-factors-in-practice.md`: composition factors of the standard groups, and what they do not determine.
7. `07-groups-with-operators.md`: groups with operators, in outline.
8. `08-minimal-normal-subgroups.md`: minimal normal subgroups, characteristically simple groups and the socle.
9. `09-chief-series.md`: chief series and chief factors.
10. `10-chain-conditions.md`: the ascending and descending chain conditions.
11. `11-indecomposable-groups.md`: indecomposable groups and the existence of direct decompositions.
12. `12-fitting-lemma.md`: normal endomorphisms and Fitting's lemma.
13. `13-krull-remak-schmidt.md`: the Krull–Remak–Schmidt theorem and cancellation.
14. `14-mixed-sheet.md`: mixed sheet.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| `01-subnormal-series.md` | 15 | 15 | 0 | none |
| `02-series-and-refinements.md` | 16 | 24 | 0 | none |
| `03-composition-series.md` | 17 | 21 | 0 | none |
| `04-schreier-refinement.md` | 16 | 26 | 0 | none |
| `05-jordan-holder.md` | 17 | 22 | 0 | none |
| `06-composition-factors-in-practice.md` | 15 | 21 | 0 | none |
| `07-groups-with-operators.md` | 17 | 25 | 0 | none |

## Departures from the blueprint

- **Second run (5 December 2026).** Only lesson 01 of the first run was pushed; lessons 02–10 of the first run's own plan were lost. The second run follows the blueprint for every lesson not yet written, numbered 02–14 above, and [`plan.yaml`](plan.yaml) is kept only as the record of the first run's plan: its ids for lessons 02–10 were never written as units. Lesson 01 defines series, subnormal and normal series, factors and length inside the unit `grp.series.subnormal-subgroup`, and refinement and equivalence in `grp.series.refinement`; the blueprint's `grp.series.subnormal-series` is therefore not a unit of its own, and later lessons cite `grp.series.subnormal-subgroup`. Lesson 01 counts the length of a series with repeated terms; later lessons say "number of non-trivial factors" where the blueprint's convention is meant. Lesson 01's `grp.series.subnormal-coprime-index-normal` is the blueprint's `grp.series.subnormal-coprime-is-normal`.

- No blueprint for `grp.series` was available when the session started, so lessons 01–08 were planned and written from the cluster session's own route, [`plan.yaml`](plan.yaml). The orchestrator's blueprint `lessons/blueprint/grp.series.yaml` (14 lessons) arrived at about 18:25 UTC, when lessons 01–08 were written or being written. Every id already written is kept. Lessons started after that follow the blueprint: `09-krull-remak-schmidt` follows the blueprint's entry of that slug, and the mixed sheet will follow the blueprint's mixed sheet.
- How the blueprint's fourteen lessons map onto this route: the blueprint's `subnormal-subgroups` and `series-and-refinements` are both in `01-subnormal-series`; `composition-series` is `02`; `schreier-refinement` and `jordan-holder` are both in `03-schreier-jordan-holder`; `composition-factors-in-practice` is partly in `02` (cyclic groups, small groups, counting composition series); `groups-with-operators` is the outline section of `06-chain-conditions`; `minimal-normal-subgroups`, `chief-series`, `chain-conditions`, `indecomposable-groups`, `fitting-lemma`, `krull-remak-schmidt` and `mixed-sheet` are `04` to `10`. Statement ids that the blueprint plans under other names (for example `grp.series.maximal-normal-subgroup`, `grp.series.socle`, `grp.series.chief-jordan-holder`) are not all written under those ids; the README's status table and `proposals.yaml` record which blueprint lessons have no lesson of their own yet. If time remains, `composition-factors-in-practice` and `groups-with-operators` will be written as lessons of their own, placed before the mixed sheet.
- The session was told to run attackers, and writers of hard lessons, on a stronger model. That model's allowance ran out at about 18:15 UTC and does not return before the session ends, so from then on every writer, attacker and fixer ran on the session's own model. The attacks are therefore by a model of the same family as the writers, which makes them weaker evidence than planned.

## Written from 9 December 2026, not yet attacked

These lessons were written by a writer only, on the owner's instruction that attack and fix are done separately. Each passes the gate; none has been attacked, and no unit of them claims the `attacked` mark. `coverage.yaml` is not updated for them, since the must-cover list is not in the repository.

| Lesson | Exercises | Attack |
|---|---:|---|
| `08-minimal-normal-subgroups.md` | 19 | not yet attacked |
| `09-chief-series.md` | 18 | not yet attacked |
| `10-chain-conditions.md` | 16 | not yet attacked |
| `11-indecomposable-groups.md` | 17 | not yet attacked |
| `12-fitting-lemma.md` | 16 | not yet attacked |
| `13-krull-remak-schmidt.md` | 19 | not yet attacked |
| `14-mixed-sheet.md` | 23 | not yet attacked |
