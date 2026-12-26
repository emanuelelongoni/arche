# Levels that tell something of their own

Written by Opus 5.6, 25 December 2026. On that day the owner compared seven trial pages and chose **a different form for each level**. One whole treatise is now written that way, from the page of its subject down to its inquiries. Nothing on the site or in the plan of levels has been changed.

## The finding

The owner noticed that a level above a reading is, today, a choice of lower levels: an inquiry lists readings, a treatise lists inquiries, a subject lists treatises. The plan of levels gives each unit a question and an order. It gives it nothing to say.

The test tried here: **a level earns a page when it has something to say that none of its parts can say.** The parts then stand beside the paragraph in which each of them is needed, and no longer in a list that the page consists of. A unit that has nothing of its own to say keeps its list, and that is a finding about the unit.

## The form of each level

- **An inquiry carries one thing through.** One object, concrete enough to begin at once, is asked every question of the inquiry, and one can move it. A line below the title says what has been given up since the inquiry before.
- **A treatise makes one argument**, about what changes from one inquiry to the next.
- **A subject tells its history**, with all its parts in view near the top, and meets its neighbours at the end, each in a few lines: what they share, and where the likeness stops.
- **"Around it" closes every page.** Mathematics is a graph, so a neighbour may lie in any subject.

## The first treatise

| Page | What carries it | What it says that no part says |
|---|---|---|
| [Groups](pages/groups.md) | its history | What a group acts on has changed, and parts of the subject began with the changes. |
| [The same number over every point](pages/uniform-fibres.md) | an argument in five stages | The five inquiries know less and less about one action. |
| [Uniform fibres](pages/fibres.md) | a painted cube | One object can be asked all eight questions. |
| [Coset actions](pages/coset-actions.md) | three cups and a ball | What one sees is a coset, and what one forgets is the core. |
| [Counting orbits](pages/orbit-counting.md) | a pane of glass and a table of marks | One table answers for paintings, for corners, and for the symmetries themselves. |
| [The index](pages/index.md) | chairs round a table | How much room a number leaves. |
| [Fixed points](pages/fixed-points.md) | a ring of beads | What a remainder needs in order to prove that something exists. |

[tried/](tried/) keeps the four trial pages that were not chosen: an inquiry as an argument and as a history, the treatise as a history, the subject through its neighbours.

## The form of the files

`pages/<unit>.md`. The front matter holds `level`, `unit`, `title`, `question` and, for an inquiry, `stage`. In the text:

- `@ id id` puts those parts in the margin of the section that follows.
- `` `id` `` links an inquiry, treatise, subject or arc of the plan.
- `[^name]` is a source, set in the margin.
- `## 1845 | Heading` opens an event, `## Fields | Heading` a neighbour.
- `::cube`, `::ladder`, `::cups`, `::marks`, `::chairs` and `::ring` stand for figures.

`histories/<unit>.yaml` holds dated events with their sources: `id`, `year`, optional `until`, `date`, `where`, then `who`, `what`, `source` (`cite`, `url`, `at`, and `kind`, which is `original` or `study`), the parts they bear on, and `sure`. An event is entered only when somebody has read the source it names. A map of mathematics in time can use the same files.

`mathematics/<unit>.yaml` lists what a page states in its own words and no atom holds, each with its certificate, as `mathematics.yaml` does for a reading.

## What was checked, and what was not

- **Lean.** The 34 entries under `mathematics/` have certificates in `lean/Arche/Developments/Levels/`, written by Opus 5.6 subagents and built again by the writer. General theorems that the pages retell (Cauchy's theorem, the number of orbits, Wilson's theorem and so on) belong to atoms and are not listed there. Not certified: that the choice on the ball in "Uniform fibres" cannot be smooth, which is the theorem that a sphere cannot be combed, and what "Around it" says of other subjects.
- **Three critical readings** by fresh Opus 5.6 agents told to refute the texts found 18, 12 and 3 faults. All are corrected.
- **Two readings by simulated beginners.** The second called the page on the index forced, and it was written anew. It has not been read by a beginner since.
- **Sources.** Lagrange, Galois, Cauchy, Cayley, Jordan and Burnside were read in the originals named. Abbati, Euler and Weber are taken from R. L. Roth, Frobenius (1887) from Burnside's footnote. The papers of Sylow, of Miller, of Lang and Tate, and Neumann's of 1979, were not opened.
- **No independent review** has taken place.

## Five more treatises, each one scene

Later the same day the owner asked for illustration and motion above level 1, with a design of its own for each topic. [library/treatises](../../../library/treatises/README.md) holds the treatises made so, with the rule that came out of them. Its form for a treatise replaces the one above: one scene for the whole page, and one argument with its proofs beside it.

## What comes next

1. The pages go on the site, in the frame that the garden thread designs.
2. Then other treatises, those first whose readings are written.

What this asks of whoever designs a new unit: one line, "what this unit says that its parts do not". If the line cannot be written, the choice of parts deserves another look.
