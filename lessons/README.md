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
| [`foundations`](groups/foundations/) | 6 | 16 | 6 | 6 |
| [`cosets`](groups/cosets/) | 8 | 16 | 8 | 7 |
| [`homomorphisms`](groups/homomorphisms/) | 8 | 13 | 8 | 7 |
| [`products`](groups/products/) | 4 | 16 | 3 | 3 |
| [`permutations`](groups/permutations/) | 7 | 16 | 3 | 2 |
| [`actions`](groups/actions/) | 9 | 14 | 8 | 8 |
| [`pgroups`](groups/pgroups/) | 6 | 16 | 6 | 5 |
| [`sylow`](groups/sylow/) | 6 | 11 | 6 | 6 |
| [`abelian`](groups/abelian/) | 6 | 13 | 6 | 6 |
| [`series`](groups/series/) | 4 | 14 | 3 | 3 |
| [`solvable`](groups/solvable/) | 8 | 10 | 7 | 7 |
| [`nilpotent`](groups/nilpotent/) | 5 | 14 | 3 | 3 |
| [`free`](groups/free/) | 4 | 16 | 2 | 2 |
| [`classification`](groups/classification/) | 7 | 12 | 7 | 7 |
| [`linear`](groups/linear/) | 4 | 16 | 4 | 4 |
| [`extensions`](groups/extensions/) | 4 | 12 | 3 | 3 |
| [`zoo`](groups/zoo/) | 12 | 16 | 8 | 4 |
| [`order`](groups/order/) | 7 | 13 | 6 | 6 |

In all, **115 of the 254 planned lessons**. Between them they hold 5,077 units, among them 1,966 exercises with full solutions, 663 false statements with witnesses and 1,025 proofs, and 119 check scripts. 9 technique lessons are written, 7 of them attacked.

How far the lessons were checked:

- 97 of the 115 cluster lessons have had at least one attack by an agent that saw only the finished lesson; 89 of them record a second round. Objections recorded as open: 0. Each lesson's front matter (`checks.attack`) gives its count, and its Check record says what each round examined.
- 18 lessons have not been attacked; their Check records say so, and none of their units claims the `attacked` mark. They are `products/04`, `permutations/03`, `permutations/04`, `permutations/06`, `permutations/07`, `actions/09`, `series/04`, `solvable/08`, `nilpotent/03`, `nilpotent/04`, `free/03`, `free/04`, `extensions/04`, `zoo/06`, `zoo/08`, `zoo/09`, `zoo/10`, `order/07`.
- Units marked disputed: 0.

