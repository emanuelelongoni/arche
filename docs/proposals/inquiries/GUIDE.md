# How to write an inquiry

For the writer of the next one. The models are [One is left over](../../../library/inquiries/fixed-points/text.md) and [Again and again](../../../library/inquiries/contraction/text.md). The owner said of them, on 27 December 2026: "Now, *this* is world-class." Read both to the end before you begin, once as a reader on the built page, with the pieces, and once as text. Search the other inquiries for your main example before you write, not only before the pull request.

## What it is

A reading gives an answer. An inquiry is one question that the reader holds until they can answer it. In length and substance it stands between a treatise and a reading.

1. **One question, asked four times.** A reader can begin to answer it on the first page and cannot finish there. Each new answer is written beside the earlier ones. If the honest answer at the end is the one given at the beginning, the question is wrong.
2. **About seven chapters, 8,000 to 11,000 words**, a formula counted as one. Eight chapters are fine when the thread needs them, more words are not. Each is a sitting and has its own question, which the one before has made necessary. Test: could two of them change places? Then the thread is missing.
3. **It begins with something in the hand** that needs no knowledge: thirteen points to join, a key on a calculator. No definition before the reader misses it.
4. **The reader tries before nearly every proof**, about thirty tasks. The hints go up in steps, and none gives the whole away. A proof with several turns is cut into several tasks, so that nobody has to find all of it at once. "Ours" is a complete proof, not a sketch. Keep a failed attempt when it teaches: the pairing that says nothing, the step that runs away.
5. **The same idea comes back in subjects that seem to have nothing to do with each other**, and each return adds something. A second example of the same thing is not a return.
6. **About seven pieces to work with**, each where it *is* the mathematics. The reader acts, and the text under it answers what they did. Nothing plays by itself. Leave out a piece that only decorates.
7. **One chapter on where the idea ends**: what fails, what stays silent, what is slow. Give the counterexamples.
8. **At the end four problems** in which the reader has to choose the set, the step or the table, then what is still open in mathematics, then our answer to the question.
9. **It is understood without the readings.** A reading is linked where a reader may want more, with the reason to open it. Many designs name readings that are not written yet. Link only what exists, two or three neighbours if there is nothing nearer, and none for the sake of the number.

It goes beyond the design. The design in `docs/proposals/levels/designs/<name>.yaml` gives the question, a first answer and the readings. Look for the surprising relatives yourself, and take the most beautiful proof, not the usual one. Aim for at least one thing that a mathematician has not seen told this way.

## The words

- Simple, exact English in short sentences. Say what is true, under which conditions. It must also be a pleasure to read: one voice, a movement from each thing to the next, no row of settings one after another.
- **A page does not speak about itself** (the owner, 27 December 2026): no "this inquiry", "in the next chapter", "you will be asked again". Show it. `check.mjs` finds most of these.
- **No visible prerequisites.** They go into `needs:` in the head, which is not shown, and as a list into `library/requires/inquiry/<inquiry>.yaml` ([how](../../../library/requires/README.md)).
- Nothing about AI, Lean or certificates on the page.
- Do not explain what the reader plainly knows, and do not say how signs are read aloud.
- No dashes (— –), no "Proof A", no closing maxim at the end of every section, no praise of the reader, no rhetorical drum roll.
- What the library proves gets a link to the entry, `[words](A:id.of.the.entry)`, and no mark. Search first: most well-known theorems are there. Compare its statement with your sentence, and see that its proof has a certificate.
- `*On trust:*` marks a theorem whose proof is missing in the text and in the library. A text with this mark is held back until the proof is written (the owner, 28 December 2026), so tell the thread that collects them. Never use it in the main line of the argument. Better: find a proof that fits.
- A theorem whose proof is out of reach may be told as history, if no argument leans on it (the owner, 28 December 2026): who proved it and when, with a link to the source in the text, and no mark.
- News of research ("nobody knows", "a preprint of November 2026 claims") says who and when, with the source in `notes.md`, and has no mark. What was counted or calculated is called a calculation, and `check.mjs` repeats it if it can.
- Read each sentence about chance once as an exact statement: given what, and on average over whom? "You wait unusually long" and "you write down how long you wait" are two different experiments, and no script notices it. For "typically" give the median, by a simulation, and not the leading term of a formula. Before you write that nobody can do something for any known number, group or map, go through the examples in your own pieces.
- A piece must not open on the pair or the case that is the answer of the task beside it. Open the page once as a beginner and look at what each piece gives away. A formula directly before a closing quotation mark or a question mark can break across the line at 390 pixels: put a word after it.
- With many buttons in a grid, put the line that answers above them. Below, it is off the screen of a phone. Write the sentences that a piece can say in `math.js`: `check.mjs` cannot import `pieces.js`, because `draw.js` needs a page.
- Let a script bring each piece to its goal, and not only to its failures. `use.mjs` presses everything once and does not know the goal, so it is content with a piece that nobody can finish.
- `use.mjs` reports a thin horizontal or vertical line as one that cannot be used, because its box has no height. Readers miss it too. Lay an invisible strip of some width over the line, and let that be the thing to press. A piece that draws its whole picture anew at each press loses the keyboard focus. Give it back: `keep` in `library/inquiries/homology/pieces.js` shows how.
- A style for `span` inside a grid also reaches the spans that a formula is made of. Write `> span`.
- A ball or a solid that is drawn flat can seem to contain points that lie outside. Such a piece must say the distances in words. Points on a curve in space cover one another when the picture is turned too far, so give the turn limits.
- History only with a source that you have opened: a page or an abstract that you have read, not the summary of a search engine. An encyclopedia will do for a name and a year. For a cause, a motive, a first, or what is still open, open the paper itself or a survey. What is "still open" can be out of date within months: search for papers of the last year, and look again before the text goes online. On the page of a preprint read the comments too: a withdrawn paper keeps its abstract, which still says that the problem is solved. What you could not open is marked "search" in `notes.md` and stays out of the text if the sentence can do without it. Words such as "first" and "because of" are usually wrong. Be fair to the people you name.

## The files

One folder for each inquiry, `library/inquiries/<name>/`, named after its design. Nobody else writes in it, and you write nowhere else. If something in `workshop/` stands in your way, say so in your pull request and help yourself inside your folder.

| File | What it holds |
|---|---|
| `text.md` | the head and the chapters |
| `pieces.js` | `export const pieces = { name(box) { … } }`, one function for each `:::piece name`, two spaces before the name |
| `math.js` | the mathematics of the pieces, as plain functions without a page |
| `check.mjs` | tests `math.js` and, by numbers, every number and claim in the text that a computer can test |
| `style.css` | the style of your pieces only |
| `notes.md` | sources, which theorem has an atom, what was checked and what was not (see below) |

The head and the blocks:

```
title: Again and again
question: When does repeating a step lead to a solution?
design: contraction
needs: derivative, integral, limits of sequences
colour: #b32d17
form: chapters

# Press it again
@ Where does a walk go?

Text with $x^2$, *stress*, **a word that matters**, [a link](R:id-of-a-reading), [another one](A:id.of.an.entry).

:::piece bench
:::

:::try name
The task.
+++ A hint
+++ Another hint
+++ Ours
The complete answer.
:::

:::answer 0
A first answer, however rough. **The question?**
:::

:::law The name of the theorem
The statement.
:::

:::read R:id-of-a-reading | Its title
Why one might open it here.
:::

:::found
What the reader has in hand at the end of a chapter.
:::
```

`:::answer 0` to `3` stand near the beginning, twice on the way, and at the end. After the last one comes `:::ours` with our answer. `## ` begins a section. A task's name is the key under which the reader's words are kept, so never rename one that has been shown to somebody.

**Colour.** One dark colour for each inquiry, readable as text on white (contrast at least 4.5), not yet taken by another. In your pieces use `var(--you)` for what the reader moves, `var(--ink)`, `var(--quiet)`, and `var(--gold)` for what is found.

**What the format does not have.** A sign for code: write a program in bold. Tables in Markdown: use an `array` in a formula. A long formula with `\qquad` between two parts breaks badly on a phone: put the parts under each other in `aligned`, in one column. An `aligned` formula with a sum in it still scrolls there: tell a long calculation in a sentence with short formulas.

**Pieces.** On the site a piece stands in a shadow tree, so that its class names cannot meet those of the site. `document.activeElement` and `document.querySelector` do not see into it: use `focused(box)` from `../draw.js`, and look inside `box`. No function that `math.js` exports may be called `then`, or the module never finishes loading. Look at the edge of a pattern that should go on for ever: copies may be missing there. A piece is drawn once before it is on the page. So give colours by classes or `var(…)`, and do not read computed styles or sizes in the first drawing. Import from `../draw.js`: `S` (an SVG element), `picture`, `line` (the sentence that answers), `buttons`, `choice`, `slider`, `press` (something drawn that can be pressed, with the keyboard too), `grip` (a point that can be pulled, or moved with the arrow keys), `num`, `inline`, `el`, `store`, `calm`, `glide`. Every piece works with the keyboard and with a finger, at 390 pixels as well, and respects reduced motion. Its height does not change while one uses it, or the text under it jumps: keep room for the longest line, and measure the height in your script. The line that answers stands directly under what was pressed, not below a grid that grows. On a phone a piece with sliders under a tall picture keeps the picture in sight with `position: sticky`. `buttons`, `choice` and `slider` set the formulas in their labels themselves, so give them the plain text with its `$`, not what `inline()` returns. A class name of yours may exist in `workshop/base.css` already: look there, or begin yours with the name of the piece. A line that can be pressed needs a wide transparent one under it, for a finger and for `use.mjs`. A piece in which the reader finds an order must not begin in that order. Never name a class after a block (`found`, `law`, `read`), or it takes over the padding of the block. A style for `span` inside a button also hits the formulas in it. Small text in a drawing shrinks with the drawing on a phone: 15 units in a picture 700 wide come out at 7 pixels, so give it a larger size there.

The text may speak of a piece ("the piece finds no four of a kind"), because the reader has it in the hand. The best pieces are the proof itself: then `check.mjs` can test the theorem on the piece's own code.

## The way to work

1. Read the design and its readings, the neighbouring treatises in `library/treatises/`, and the inquiries in `library/inquiries/`. Do not tell again what they tell. Neither the same puzzle nor the same example should open two doors: look through the tasks of the finished inquiries (`grep -A3 ":::try"`).
2. Write down the seven questions and the four answers that a good reader would give, before any prose. Ask of each chapter what it adds to the answer.
3. Write the text whole, then the pieces, then read it again as somebody who does not know the answer. Work every task yourself without looking at "Ours".
4. Read each sentence as a statement and try to break it: the trivial case, the empty set, equal things, the infinite case. Most errors found in this library stood in the prose round correct theorems. Lay each law beside its proof and see that every hypothesis which the proof uses is in it. Try each rule on every digit, every case.
5. Check, build and look:

```sh
node docs/proposals/inquiries/workshop/check.mjs <name>
node docs/proposals/inquiries/workshop/build.mjs /tmp/inq <name>
node docs/proposals/inquiries/workshop/look.mjs /tmp/inq <name> /tmp/look
node docs/proposals/inquiries/workshop/use.mjs /tmp/inq <name>
```

`build` needs `web/node_modules` (`npm ci` in `web/`). `look` opens every chapter and leaves pictures: look at them, all pieces included. `use` presses and moves everything in each piece at both sizes, and reports errors, things that lie under others, and changes of height. A thin line whose middle is crossed by another may be reported and be all right. Bring each piece to its goal once and look at that picture, not only at the first one: a crossing marked in the wrong place, or the cut edge of a solid, is seen by no script. In a script of your own pick a button with a formula by its position, since its accessible name is not its plain text. A goal must take more than one press, and a wrong first press must be possible. If a part of the piece grows or shrinks, the buttons stand above it. Try a piece at its very first step too, and read every sentence that it can say: a false number or a "there is one" that is not true shows only there, so test these lines in `check.mjs`. A check over all cases should take seconds, by going back as soon as a case fails. Neither knows whether a piece says the truth: `check.mjs` in your folder tests that.

6. Write `notes.md`: a table of sources for names, years and quoted facts; for each theorem the atom of the library that states it, compared word by word, with its conditions, or "no atom"; each `On trust`; what was checked, and what was not. This is the list from which Astra works later.
7. Have it read by a session that did not write it. It works every task before it opens "Ours", tests every sentence as a statement, looks at the first and the hardest chapter as pictures like a beginner, and lays the page beside the best earlier text on the subject: what does this page add, what does the other have that is missing here, what only repeats? After your corrections it reads the corrected passages again, because corrections bring new faults. In the first five pages that were reviewed in this way, these were found most often:
   - A proof leaves out "a few" cases, and the examples that follow are among them. Put each example through the hypotheses of your own proof.
   - A bound is given, and the sentence after it says more than the bound shows.
   - "One always needs both", "never", "the only way": there is a small case where it is not so, sometimes on the same page.
   - Two things are said to differ, and the difference given holds for both.
   - A simple instrument that every reader has in hand is not used, and the text says that there is none.

## Before anybody sees it online

The place on the site is not built yet. Nothing goes online without certificates, without Astra's review and without the owner's word. Say in each pull request what has not been checked.
