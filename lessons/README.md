# Test lessons

Prototype lessons, written to test an approach, not to be studied yet. On 4 December 2026 the owner stopped the research loop and ruled that the next step is to design and test new approaches directly, starting with many test lessons written in depth. The first subject is group theory.

**Nothing here has been read by a mathematician.** Every lesson is `draft`. Each unit says how it was checked: by a second agent that re-derived it, by a script that asserts its concrete claims, or not at all. Units on which the checker and the writer did not agree are marked disputed and kept.

## What is here

| Path | What it is |
|---|---|
| [`FORMAT.md`](FORMAT.md) | The format of a lesson: units, ids, sections, exercises, and what may be claimed about checking. Every choice in it is assumed, not ruled. |
| [`blueprint/clusters.yaml`](blueprint/clusters.yaml) | The clusters of the group theory library, with their scope and principal statements. |
| `blueprint/<cluster>.yaml` | The plan of each cluster: its lessons in the order of the default route. |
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

One session per cluster wrote the lessons, each lesson passing through a writer, an attacker that saw only the finished text, a fixer and a second attacker. An orchestrating session wrote the format, the plan and the exemplar, merged the clusters, and reconciled techniques and cross-cluster connections. A purchased textbook was used only as a list of the mathematics to be covered; no text from it is in this repository, and the lessons follow the structure of the subject, not of the book.

## State of the library

Filled in by the orchestrating session when the clusters are merged.
