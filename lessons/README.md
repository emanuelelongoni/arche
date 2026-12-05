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

As of 5 December 2026. The writing sessions ran on 4 December 2026 from about 17:45 to 18:33 UTC, when the run was cut short and every session stopped in the middle of its work. What they had pushed by then is merged here; nothing was written after that.

| Cluster | Lessons written | Lessons planned |
|---|---:|---:|
| [`foundations`](groups/foundations/) | 4 | 16 |
| [`cosets`](groups/cosets/) | 7 | 16 |
| [`homomorphisms`](groups/homomorphisms/) | 7 | 13 |
| [`products`](groups/products/) | 2 | 16 |
| [`permutations`](groups/permutations/) | 6 | 16 |
| [`actions`](groups/actions/) | 7 | 14 |
| [`pgroups`](groups/pgroups/) | 4 | 16 |
| [`sylow`](groups/sylow/) | 4 | 11 |
| [`abelian`](groups/abelian/) | 4 | 13 |
| [`series`](groups/series/) | 1 | 14 |
| [`solvable`](groups/solvable/) | 4 | 10 |
| [`nilpotent`](groups/nilpotent/) | 4 | 14 |
| [`free`](groups/free/) | 0 | 16 |
| [`classification`](groups/classification/) | 5 | 12 |
| [`linear`](groups/linear/) | 2 | 16 |
| [`extensions`](groups/extensions/) | 0 | 12 |
| [`zoo`](groups/zoo/) | 11 | 16 |
| [`order`](groups/order/) | 4 | 13 |

In all, **76 of the 254 planned lessons**. Between them they hold 3,314 units, among them 1,276 exercises with full solutions and 420 false statements with witnesses, and 82 check scripts, all of which pass. One technique lesson is written, [`techniques/define-on-generators-and-check-relations.md`](techniques/define-on-generators-and-check-relations.md); the other technique sessions had pushed none when they stopped.

How far the lessons were checked:

- 41 of the 76 lessons have had at least one attack by an agent that saw only the finished lesson, and the front matter of every one records no objection left open; 19 of them record a second round. Each lesson's front matter (`checks.attack`) gives its count, and its Check record says what each round examined.
- 35 lessons have not been attacked; their Check records say so, and none of their units claims the `attacked` mark. Some of them carry an attack date with zero objections because the format asks for the field. They are `foundations/01`, `foundations/02`, `cosets/01`, `cosets/06`, `cosets/07`, `homomorphisms/05`, `homomorphisms/06`, `homomorphisms/09`, `products/01`, `products/02`, `permutations/01`, `permutations/02`, `permutations/03`, `permutations/04`, `permutations/06`, `permutations/07`, `actions/05`, `actions/07`, `actions/08`, `pgroups/03`, `sylow/03`, `sylow/07`, `nilpotent/01`, `nilpotent/02`, `nilpotent/03`, `nilpotent/04`, `classification/07`, `linear/01`, `linear/13`, `zoo/04`, `zoo/05`, `zoo/06`, `zoo/08`, `zoo/09`, `zoo/10`.
- No unit is marked disputed.

What is missing or unfinished:

- Two clusters have no lessons (`free`, `extensions`), and three have one or two (`series`, `products`, `linear`).
- The plans for `homomorphisms`, `sylow`, `abelian`, `solvable`, `classification`, `extensions` and `zoo` are the sessions' own `plan.yaml` files in each cluster directory, not files under `blueprint/`.
- The clusters proposed 39 techniques in their `proposals.yaml` files. They are not yet reconciled with [`techniques/registry.yaml`](techniques/registry.yaml), which still holds the first 130, and the lessons that use them tag them under their proposed ids.
- Lessons cite statements of later lessons that are planned but not written; the gate accepts any id that a plan names. One such id, `grp.cosets.normal-lattice-modular`, was cited before any plan named it, and has been added to the plan of the cosets lesson on working with normal subgroups.
- Coverage of the mathematics the plan set out to cover has not been mapped item by item: the sessions stopped before writing their ledgers.
