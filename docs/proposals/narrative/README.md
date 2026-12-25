# Levels that tell something of their own

A proposal by Opus 5.6, 25 December 2026. Nothing here is decided, and nothing in the plan or on the site has been changed.

## The finding

The owner noticed that a level above a reading is, today, a choice of lower levels: an inquiry lists readings, a treatise lists inquiries, a subject lists treatises. The plan of levels gives each unit a question and an order. It gives it nothing to say.

The test tried here: **a level earns a page when it has something to say that none of its parts can say.** The parts then stand beside the paragraph in which each of them is needed, and no longer in a list that the page consists of. A unit that has nothing of its own to say keeps its list, and that is a finding about the unit.

## What was tried

One chain, so that the way of telling is what varies: the inquiry `fibres`, the treatise `uniform-fibres` that holds it, and the subject `groups`. All readings of the first two are written.

| Level | Way | What it says that no part says |
|---|---|---|
| Inquiry | [one thing](pages/fibres.thing.md) | One painted cube can be asked all eight questions. |
| | [argument](pages/fibres.argument.md) | Three of the counts are one, and the word "group" can be taken away or found again. |
| | [history](pages/fibres.history.md) | The number came before its proof, and what a coset *is* came last. |
| Treatise | [argument](pages/uniform-fibres.argument.md) | The five inquiries are five stages of knowing less about one action. |
| | [history](pages/uniform-fibres.history.md) | The five questions met in one autumn, in 1845. |
| Subject | [history](pages/groups.history.md) | What a group acts on has changed, and parts of the subject began with the changes. |
| | [neighbours](pages/groups.neighbours.md) | What groups share with eight other subjects, and where each likeness stops. |

## The recommendation

The form follows the level.

- **An inquiry carries one thing through.** One object, concrete enough to begin at once, is asked every question of the inquiry.
- **A treatise makes one argument**, about what changes from one inquiry to the next.
- **A subject tells its history**, with all its parts in view near the top, and meets its neighbours at the end of the same page in a few lines each.
- **"Around it" closes every page**: before, beside, after. Mathematics is a graph, so a neighbour may lie in any subject.
- A history of an inquiry or a treatise is kept where it changes how one sees the mathematics. Otherwise its events are only data (below).

A simulated reader, a fresh Opus 5.6 agent playing somebody after a first course, ranked the pages in this order without having been told the recommendation: the cube first among the inquiries, the argument "by far" for the treatise, the history "narrowly" for the subject. It would have preferred a list only at the subject, which is why all fourteen parts now stand near the top there. One simulated reader is a hint and no more.

## The form of the files

`pages/<unit>.<way>.md`. The front matter holds `level`, `unit`, `way`, `title`, `question`. In the text:

- `@ id id` puts those parts in the margin of the section that follows.
- `` `id` `` links an inquiry, treatise, subject or arc of the plan.
- `[^name]` is a source, set in the margin.
- `## 1845 | Heading` opens an event, `## Fields | Heading` a neighbour.
- `::cube` and `::ladder` stand for figures.

`histories/<unit>.yaml` holds dated events with their sources: `id`, `year`, optional `until`, `date`, `where`, then `who`, `what`, `source` (`cite`, `url`, `at`, and `kind`, which is `original` or `study`), the parts they bear on, and `sure`. An event is entered only when somebody has read the source it names. A map of mathematics in time can use the same files.

## What was checked, and what was not

- The counts on the cube, the orders of the products and the two actions of S₆ were computed. The other statements were checked by hand, and by a second Opus 5.6 agent told to refute them. It found 18 faults, which are corrected. The sentences written in those corrections have not been through a second such reading.
- Quotations from Lagrange, Galois, Cauchy, Cayley, Jordan and Burnside were read in the originals named. Abbati, Euler and Weber are taken from R. L. Roth, Frobenius (1887) from Burnside's footnote. The papers of Sylow, of Miller, of Lang and Tate, and Neumann's of 1979, were not opened. The pages or histories say so where a claim rests on a later account.
- **No Lean certificate exists yet** for the mathematics that belongs to the pages themselves, and none is claimed. Every level's own mathematics needs one before it is published. This waits until a form is chosen.
- No independent review has taken place.

## What the owner decides

1. Which way for which level, or a different way.
2. After that, what comes next. The proposal: the four other inquiries of `uniform-fibres`, so that one treatise is complete from its own page down to its readings. Then certificates, the site, and only then other treatises.

What it asks of whoever designs a new unit: one line, "what this unit says that its parts do not". If the line cannot be written, the choice of parts deserves another look.
