# The treatises

Written by Opus 5.6, 25 December 2026. The owner saw the second round of these pages and called it "world class", asked for Lean behind everything that is stated, and welcomed the variety. The first five are the third round; `planes`, `bells`, `squares`, `lens`, `game`, `roots`, `horizon` and `grids` followed the same night, and `halves` and `zero` the day after. Their address is `/treatise/<name>`. Nothing here goes online before an independent review (the owner, 25 December 2026).

An arc, which crosses subjects, has its own folder too, [`library/arcs`](../arcs/README.md). A subject, the level above, has its own folder, [`library/subjects`](../subjects/) ([groups](../subjects/groups.md), [linear](../subjects/linear.md), [analysis](../subjects/analysis.md)): it tells a history beside one scene, with one object that stays the same throughout, so its front matter has `tree` in place of `treatise`, and `::treatises` lists its parts.

| Text | Subject | The one scene | What the treatise says that no part says |
|---|---|---|---|
| [loops](loops.md) | topology | a picture on two nails, and a cord one draws | A puzzle, a covering and a subgroup are one thing seen three times. |
| [table](table.md) | groups | Burnside's table of marks of the cube | Five subjects are one table, covered up more and more. |
| [waves](waves.md) | analysis | a string to pluck, a curve to draw | One question, "how much of this wave is in it?", answers four problems. |
| [primes](primes.md) | numbers | a flight from 30 to ten million, then the zeros | Order and disorder in the primes are two sides of one formula. |
| [film](film.md) | dynamics | a cat that is scrambled and comes back | A rule can forget everything and still return. |
| [planes](planes.md) | linear algebra | three planes in three printing inks, lamps, stamps | A table of numbers is the same thing under several games, and each game has its own invariants. |
| [bells](bells.md) | groups | seven bells that ring | Whether every order can be rung once is decided by a parity on cosets. |
| [squares](squares.md) | numbers | a rectangle that is cut into squares | One act answers six questions, because each cut can be undone in whole numbers. |
| [lens](lens.md) | analysis | a lens over a curve one can move | The slope is what one sees from near, and halving leads from there back to the whole. |
| [game](game.md) | logic | rows of points, and a page that plays against the reader | What can be defended for n rounds, no sentence of depth n can see. |
| [roots](roots.md) | fields | five points that change places, the braid they spin, and clocks | What a root forgets after there and back, five points still remember. |
| [horizon](horizon.md) | geometry | a tiled floor in a picture frame that one can pull at a corner and walk on | If the line at infinity is a line like any other, two lines always meet and three curves are one. |
| [grids](grids.md) | rings | grids of numbers, discs that cover them or leave holes | Ideals are missing numbers, and discs show that there are only two kinds of them. |
| [halves](halves.md) | topology | a small planet, a ring and a double ring, to turn and to raise mountains on | Peaks, angles, countries and winds count the same number, because a triangle has one half to share out. |
| [cubes](cubes.md) | combinatorics | a corner full of cubes, to press on, and the walks, tables and trees that count them | One counts too much, with signs, and lets the wrong ones destroy each other in pairs. |
| [undo](undo.md) | category theory | a painted board, and what is best above and below it | "Some" and "every", rounding, concepts, hulls, words and powers are best answers to steps that cannot be undone. |
| [zero](zero.md) | rings | a printed square that can be read although one has rubbed out parts of it | Clocks, complex numbers, remainders, curves, two squares and a code that mends itself are one act: to say of a thing that it is zero. |

## What we propose as the rule for a treatise

1. **One scene for the whole page.** The text runs beside it and moves it. The subject chooses the medium: a thing to hang, a table, a sound, a flight, a film.
2. **One argument with its proofs.** To stand higher is to see farther, and not to say less.
3. **Lean certifies that every statement is true.** It does not certify the reasons, so a short proof from Mathlib or TauCeti is enough. The sign after a sentence opens a note with what exactly was checked.
4. **Only what the reader can have.** A step uses what the foot of the page names, what the page explains, or a reading it links to. Any other piece of mathematics stands in a note that begins "On trust", until it is proved here. What nature does cannot be proved. It stands in a note that begins "Observed" and links to an experiment.
5. **The picture follows the sentence.** Where a sentence speaks of something, the scene shows it while the sentence is read, and says on the picture itself what one can do there.
6. **The text speaks of its matter and never of itself** (the owner, 27 December 2026, for all levels). No "this page shows", no list of prerequisites, no notice on AI under every page, no "checked by Lean" under a paragraph. The small sign after a claim stays, and its note opens when it is pressed.
7. **Each section grows out of the one before** (the owner, the same day). A new case or a new setting comes with the reason why one goes there.

## The files

`<name>.md`. The front matter holds `title`, `question`, `subject`, `treatise` (its id in the plan of levels) and `needs`, what a reader must know. No page shows `needs`: it is there for what recommends pages. So a definition that the text relies on stands in the text. In the text:

- `## ` opens a section, and `@ ` below it is its question.
- `{key}` stands after a claim that Lean has checked. `certificates/<name>.json` has under this mark the theorems, what they say and what they leave out. The proofs are in `lean/Arche/Developments/Treatises/`, and those of GPT-6.3 Astra in `lean/Arche/Lessons/Astra/`.
- `{T:…}` is a note on trust with an entry `T1`, `T2`, … in the certificates, in the order of the text. `{T0:…}` is one without.
- `{O:…}` is an observation about the world. It must link to an account of the experiment, and it says what was seen, and not more. It is not on trust, is not counted as such, and needs no entry, because no proof is missing. A physical theory that is only told needs no mark.
- `[…](R:id)` links a reading.
- `[[#name]]` is a place that the scene follows, and `[[name|Label]]` a button of the scene.
- `::inquiries` lists the inquiries of the plan.

The scenes are in `web/scenes/`, plain JavaScript on a canvas, one file for each name. A new one also needs a line in `web/scenes/index.js` and its colours in `web/app/treatise/treatise.css`. `web/lib/treatises.ts` turns the text into the page.

## What was checked, and what was not

This is about the first five. The state of the others is in the pull request that brings them.

- **Lean.** Every marked claim has a theorem, written by Opus 5.6 subagents and read against the text by the writer. The reasons added after the last reading are not certified.
- **Not certified**, and marked as told: that a net round two points is known by two numbers, and so the last sentence on the puzzle with a square net; Littlewood's theorem that π(x) passes li(x); the product for L(χ) at 1; Gibbs' overshoot at a jump inside the string. Green's theorem, the exact law of the string and all history are not certified either. That π(x) stays below li(x) at each x up to ten million was computed, and Lean has it only at ten million.
- **A critical reading** by a fresh Opus 5.6 agent found one false sentence, one invalid inference and 23 missing steps. All are mended, but nobody has read the mended sentences again.
- **A simulated beginner** read the pages on a screen. The pictures now follow the sentences where it was lost.
- **The scenes** were tried in Chromium at 1280 and 390 pixels. Nobody has heard the sound.
- **No independent review** has taken place.

### `cubes` and `undo`, 28 December 2026

- **Lean.** No claim has a certificate yet. The entries in `certificates/` say what is to be proved.
- **Two readings** by fresh Opus 5.6 subagents found about seventy points, twenty-four of them sentences that were false or claimed too much. All are mended. A third subagent read the mended sentences and found eight more, which are mended too but not read again.
- **The scenes' own code** was used to test the counting: MacMahon's product, the determinants and the exchange on small rooms, the trees of a small net, the closure of the animals.
- **On trust**: the circle in a large hexagon (Cohn, Larsen, Propp).
- **No independent review** has taken place.
