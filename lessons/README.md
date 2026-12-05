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
| [`foundations`](groups/foundations/) | 4 | 16 | 2 | 1 |
| [`cosets`](groups/cosets/) | 7 | 16 | 4 | 3 |
| [`homomorphisms`](groups/homomorphisms/) | 7 | 13 | 4 | 4 |
| [`products`](groups/products/) | 2 | 16 | 0 | 0 |
| [`permutations`](groups/permutations/) | 6 | 16 | 0 | 0 |
| [`actions`](groups/actions/) | 7 | 14 | 4 | 4 |
| [`pgroups`](groups/pgroups/) | 4 | 16 | 3 | 0 |
| [`sylow`](groups/sylow/) | 4 | 11 | 2 | 1 |
| [`abelian`](groups/abelian/) | 4 | 13 | 4 | 2 |
| [`series`](groups/series/) | 1 | 14 | 1 | 1 |
| [`solvable`](groups/solvable/) | 4 | 10 | 4 | 0 |
| [`nilpotent`](groups/nilpotent/) | 4 | 14 | 0 | 0 |
| [`free`](groups/free/) | 0 | 16 | 0 | 0 |
| [`classification`](groups/classification/) | 5 | 12 | 4 | 2 |
| [`linear`](groups/linear/) | 2 | 16 | 0 | 0 |
| [`extensions`](groups/extensions/) | 0 | 12 | 0 | 0 |
| [`zoo`](groups/zoo/) | 11 | 16 | 5 | 1 |
| [`order`](groups/order/) | 4 | 13 | 4 | 0 |

In all, **76 of the 254 planned lessons**. Between them they hold 3,314 units, among them 1,276 exercises with full solutions, 420 false statements with witnesses and 680 proofs, and 82 check scripts. 1 technique lesson is written, 0 of them attacked.

How far the lessons were checked:

- 41 of the 76 cluster lessons have had at least one attack by an agent that saw only the finished lesson; 19 of them record a second round. Objections recorded as open: 0. Each lesson's front matter (`checks.attack`) gives its count, and its Check record says what each round examined.
- 35 lessons have not been attacked; their Check records say so, and none of their units claims the `attacked` mark. They are `foundations/01`, `foundations/02`, `cosets/01`, `cosets/06`, `cosets/07`, `homomorphisms/05`, `homomorphisms/06`, `homomorphisms/09`, `products/01`, `products/02`, `permutations/01`, `permutations/02`, `permutations/03`, `permutations/04`, `permutations/06`, `permutations/07`, `actions/05`, `actions/07`, `actions/08`, `pgroups/03`, `sylow/03`, `sylow/07`, `nilpotent/01`, `nilpotent/02`, `nilpotent/03`, `nilpotent/04`, `classification/07`, `linear/01`, `linear/13`, `zoo/04`, `zoo/05`, `zoo/06`, `zoo/08`, `zoo/09`, `zoo/10`.
- Units marked disputed: 0.

