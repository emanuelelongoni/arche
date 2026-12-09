# Test lessons

Prototype lessons, written to test an approach, not to be studied yet. On 4 December 2026 the owner stopped the research loop and ruled that the next step is to design and test new approaches directly, starting with many test lessons written in depth. The first subject is group theory.

**Nothing here has been read by a mathematician.** Every lesson is `draft`. Each unit says how it was checked: by a second agent that re-derived it, by a script that asserts its concrete claims, or not at all. Units on which the checker and the writer did not agree are marked disputed and kept.

## What is here

| Path | What it is |
|---|---|
| [`FORMAT.md`](FORMAT.md) | The format of a lesson: units, ids, sections, exercises, and what may be claimed about checking. Every choice in it is assumed, not ruled. |
| [`blueprint/clusters.yaml`](blueprint/clusters.yaml) | The clusters of the group theory library, with their scope and principal statements. |
| `blueprint/<cluster>.yaml`, or `groups/<cluster>/plan.yaml` for seven clusters | The plan of each cluster: its lessons in the order of the default route. |
| [`techniques/registry.yaml`](techniques/registry.yaml) | Every technique, with the move in one line and where it is used. |
| `groups/<cluster>/` | The lessons of one cluster, with their check scripts. |
| [`briefs/cluster-session.md`](briefs/cluster-session.md) | The brief each writing session was started with. |

The exemplar that the other lessons were modelled on is [`groups/actions/02-orbit-stabiliser.md`](groups/actions/02-orbit-stabiliser.md).

## How to check

```sh
python3 tools/check_lessons.py --run-checks    # structure, references, mathematics rendering, check scripts
python3 tools/check_lessons.py --report        # counts per cluster
```

## How the lessons were made

One session per cluster wrote the lessons. Each lesson was meant to pass through a writer, an attacker that saw only the finished text, a fixer and a second attacker; the state below says how many got that far. An orchestrating session wrote the format, the plan and the exemplar, and merged the clusters; it was also to reconcile the techniques the clusters proposed and the connections between clusters, which has not been done yet. A purchased textbook was used only as a list of the mathematics to be covered; no text from it is in this repository, and the lessons follow the structure of the subject, not of the book.

## State of the library

The first writing run, on 4 December 2026, was cut short at 18:33 UTC with work in flight; what it had pushed is merged. A second run started on 5 December 2026 with one session per cluster and four technique sessions; its work is merged here as it arrives, and the figures below are regenerated from the lessons at each merge.

| Cluster | Lessons written | Lessons planned | Attacked at least once | Attacked twice |
|---|---:|---:|---:|---:|
| [`foundations`](groups/foundations/) | 15 | 16 | 11 | 10 |
| [`cosets`](groups/cosets/) | 13 | 16 | 12 | 12 |
| [`homomorphisms`](groups/homomorphisms/) | 12 | 13 | 12 | 12 |
| [`products`](groups/products/) | 12 | 16 | 9 | 8 |
| [`permutations`](groups/permutations/) | 10 | 16 | 8 | 8 |
| [`actions`](groups/actions/) | 12 | 14 | 12 | 12 |
| [`pgroups`](groups/pgroups/) | 14 | 16 | 10 | 9 |
| [`sylow`](groups/sylow/) | 10 | 11 | 10 | 10 |
| [`abelian`](groups/abelian/) | 13 | 13 | 10 | 9 |
| [`series`](groups/series/) | 14 | 14 | 7 | 7 |
| [`solvable`](groups/solvable/) | 10 | 10 | 10 | 10 |
| [`nilpotent`](groups/nilpotent/) | 9 | 14 | 8 | 6 |
| [`free`](groups/free/) | 14 | 16 | 8 | 8 |
| [`classification`](groups/classification/) | 11 | 12 | 10 | 10 |
| [`linear`](groups/linear/) | 12 | 16 | 7 | 6 |
| [`extensions`](groups/extensions/) | 12 | 12 | 9 | 8 |
| [`zoo`](groups/zoo/) | 14 | 16 | 14 | 9 |
| [`order`](groups/order/) | 13 | 13 | 12 | 11 |

In all, **220 of the 254 planned lessons**. Between them they hold 9,960 units, among them 3,897 exercises with full solutions, 1,261 false statements with witnesses and 2,049 proofs, and 220 check scripts. 22 technique lessons are written, 18 of them attacked.

How far the lessons were checked:

- 179 of the 220 cluster lessons have had at least one attack by an agent that saw only the finished lesson; 165 of them record a second round. Objections recorded as open: 0. Each lesson's front matter (`checks.attack`) gives its count, and its Check record says what each round examined.
- The twelve lessons listed in the previous snapshot have now been attacked. Five lessons written later have not yet been attacked: `classification/10`, `cosets/13`, `foundations/12`, `order/12`, `permutations/09`. Their Check records say so, and none of their units claims the `attacked` mark.
- 36 lessons were written on 9 December 2026 by writers alone and have not been attacked; the owner runs their attack and fix rounds separately. Their front matter says "not yet attacked", none of their units carries the `attacked` mark, and each has a file under its cluster's `notes/` in which the writer lists the units it was least sure of, its departures from the plan and its overlaps with other clusters. Each cluster's README lists its lessons from this run.
- Units marked disputed: 1, Exercise 11 of the technique lesson `define-on-generators-and-check-relations`, found by the GAP check of 9 December 2026 ([`audit/cas/REPORT.md`](audit/cas/REPORT.md)). One sentence of its solution is false; the answer stands.

