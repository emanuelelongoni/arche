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
| [`foundations`](groups/foundations/) | 10 | 16 | 9 | 9 |
| [`cosets`](groups/cosets/) | 11 | 16 | 11 | 10 |
| [`homomorphisms`](groups/homomorphisms/) | 11 | 13 | 10 | 10 |
| [`products`](groups/products/) | 7 | 16 | 7 | 6 |
| [`permutations`](groups/permutations/) | 8 | 16 | 6 | 4 |
| [`actions`](groups/actions/) | 12 | 14 | 12 | 10 |
| [`pgroups`](groups/pgroups/) | 9 | 16 | 8 | 8 |
| [`sylow`](groups/sylow/) | 8 | 11 | 8 | 8 |
| [`abelian`](groups/abelian/) | 9 | 13 | 9 | 9 |
| [`series`](groups/series/) | 7 | 14 | 5 | 5 |
| [`solvable`](groups/solvable/) | 10 | 10 | 10 | 9 |
| [`nilpotent`](groups/nilpotent/) | 6 | 14 | 6 | 6 |
| [`free`](groups/free/) | 7 | 16 | 6 | 6 |
| [`classification`](groups/classification/) | 9 | 12 | 9 | 9 |
| [`linear`](groups/linear/) | 6 | 16 | 5 | 5 |
| [`extensions`](groups/extensions/) | 7 | 12 | 7 | 7 |
| [`zoo`](groups/zoo/) | 13 | 16 | 12 | 8 |
| [`order`](groups/order/) | 11 | 13 | 9 | 9 |

In all, **161 of the 254 planned lessons**. Between them they hold 7,205 units, among them 2,802 exercises with full solutions, 933 false statements with witnesses and 1,461 proofs, and 161 check scripts. 18 technique lessons are written, 15 of them attacked.

How far the lessons were checked:

- 149 of the 161 cluster lessons have had at least one attack by an agent that saw only the finished lesson; 138 of them record a second round. Objections recorded as open: 0. Each lesson's front matter (`checks.attack`) gives its count, and its Check record says what each round examined.
- 12 lessons have not been attacked; their Check records say so, and none of their units claims the `attacked` mark. They are `foundations/09`, `homomorphisms/11`, `permutations/06`, `permutations/07`, `pgroups/09`, `series/06`, `series/07`, `free/07`, `linear/05`, `zoo/10`, `order/10`, `order/11`.
- Units marked disputed: 0.

