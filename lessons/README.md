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
| [`foundations`](groups/foundations/) | 8 | 16 | 8 | 7 |
| [`cosets`](groups/cosets/) | 10 | 16 | 9 | 9 |
| [`homomorphisms`](groups/homomorphisms/) | 10 | 13 | 9 | 8 |
| [`products`](groups/products/) | 6 | 16 | 5 | 4 |
| [`permutations`](groups/permutations/) | 7 | 16 | 4 | 3 |
| [`actions`](groups/actions/) | 10 | 14 | 10 | 10 |
| [`pgroups`](groups/pgroups/) | 8 | 16 | 7 | 6 |
| [`sylow`](groups/sylow/) | 8 | 11 | 6 | 6 |
| [`abelian`](groups/abelian/) | 8 | 13 | 7 | 7 |
| [`series`](groups/series/) | 5 | 14 | 5 | 4 |
| [`solvable`](groups/solvable/) | 8 | 10 | 8 | 8 |
| [`nilpotent`](groups/nilpotent/) | 6 | 14 | 4 | 4 |
| [`free`](groups/free/) | 5 | 16 | 5 | 5 |
| [`classification`](groups/classification/) | 9 | 12 | 7 | 7 |
| [`linear`](groups/linear/) | 5 | 16 | 4 | 4 |
| [`extensions`](groups/extensions/) | 6 | 12 | 5 | 4 |
| [`zoo`](groups/zoo/) | 13 | 16 | 10 | 6 |
| [`order`](groups/order/) | 9 | 13 | 8 | 8 |

In all, **141 of the 254 planned lessons**. Between them they hold 6,252 units, among them 2,434 exercises with full solutions, 812 false statements with witnesses and 1,271 proofs, and 142 check scripts. 14 technique lessons are written, 9 of them attacked.

How far the lessons were checked:

- 121 of the 141 cluster lessons have had at least one attack by an agent that saw only the finished lesson; 110 of them record a second round. Objections recorded as open: 0. Each lesson's front matter (`checks.attack`) gives its count, and its Check record says what each round examined.
- 20 lessons have not been attacked; their Check records say so, and none of their units claims the `attacked` mark. They are `cosets/10`, `homomorphisms/10`, `products/06`, `permutations/04`, `permutations/06`, `permutations/07`, `pgroups/08`, `sylow/05`, `sylow/08`, `abelian/08`, `nilpotent/04`, `nilpotent/06`, `classification/08`, `classification/09`, `linear/04`, `extensions/05`, `zoo/09`, `zoo/10`, `zoo/12`, `order/09`.
- Units marked disputed: 0.

