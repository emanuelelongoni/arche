# What helps a learner here? One reading and six connected pages

A teaching prototype by Opus 5.6, 24 December 2026. It asks what a learner needs at each place of a reading, and on a level-0 page to which they may have come from anywhere. To study it, open `prototype/index.html` through a local web server. The notes in the margin say why each thing stands where it stands.

It replaces the comparison of three page designs that stood here first (in the history of this branch).

## Rulings by the owner, 24 December 2026

- A page is text first. A bench is for coming back. The third design, the leaf, is dropped.
- Readings end with problems, inquiries with more open assignments. A quiz is good enough for plain knowledge.
- Written input is received and stored in one way on the whole platform. That is the component `Answer` of the site (PR 1219); what is used here is a stand-in with the same sizes (`line`, `short`, `proof`), the same kind of ids and the same data, `{source, hand}`.
- Level-0 pages need the techniques, a comparison of the proofs, and related concepts sorted by kind. Definitions need the reason why they are right, and how one may find them.
- Drills inside a reading take little height: the next one lies behind the present one, and small circles show how many are done.

Later the same day, after studying the prototype:

- Every reading is written together with such drills. Everything is certified in Lean and reviewed by GPT-6.3 Astra.
- Everything is illustrated.
- Teaching notes are always on, as sidenotes.
- Drills carry marks that the reader does not see, for later personalisation.
- A question answered by yes or no gets a bubble with yes, no and not sure, and shows the answer only when pressed. Only where that is natural.

The drills therefore live in the library now, in [library/drills](../../../library/drills/README.md), and the rules for writers in [library/developments/README.md](../../../library/developments/README.md).

## The reading

*Why do all the cosets of a subgroup have the same size?* (`dev.grp.cosets.lagrange.equal-cosets`, copied unchanged by `build.py` from PR 1218). Its text is good. What follows is where a learner may stall, guess wrong or believe too soon, and what was put there. These are judgements from working through the text; no learner has tried it yet.

| Place | What may happen | What is added |
|---|---|---|
| The three cosets in $S_3$ | One nods, and finds out about the order of composition much later | Compute one coset by hand, at once |
| The first pause | The guess is forgotten, and later the answer seems obvious | The guess is written down and shown again after the proofs |
| Any subset has equal translates | "So sets that are no subgroups never tile" | Make a set that tiles and one that does not; the computer tests any answer |
| The criterion | It is used to compare cosets, and not to see what they are | A worked passage (circles in the complex numbers), then four worlds in which the learner finds what a coset shares |
| $hH = H$ | Half of it is proved | Find the faulty line in two proofs that look sound |
| Two tellings of the cut | One reads past the point that both need the criterion | The one question to be answered in a few sentences |
| Three properties, three conditions | One example does not show which pays for which | Several sets, each breaking something else |
| After Lagrange's theorem | One learns what it forbids before it has done anything | Groups of prime order, in four sentences |
| $A_4$ and index two | Every line is checked and the idea is missed | Change the two to a three, and find where the argument breaks |
| Order five given lines of the proof | Can be solved from the grammar | Write the proof with nothing in front; the five lines are the last hint |
| The list of lessons | One agrees and forgets | Say your own first, then see the list |
| The problems | None asks for what the reading promises | The odd integers; from two to $n$ |

One exercise is taken out of the course (recalling the counting rule a few lines after reading it), and one is kept as a hint.

## Rules that seem to hold for every reading

1. An exercise stands where a definite wrong belief can arise, and the writer can say which.
2. Repetition is for tools only. In this reading that is one tool, the criterion.
3. After a tool is proved, show once what a master sees with it, and then take the help away step by step.
4. Ask for one guess early, keep it, and show it again after the proof.
5. After a proof, change a number or a hypothesis and ask which line breaks.
6. At least once let the learner make an example, when a computer can test any answer.
7. One question in words in the middle, one whole proof from memory at the end.
8. A theorem first does something, and then we see what it does not do.
9. The problems at the end test the promises of the reading (`able` in its design).
10. Inquiries end with work that has no single answer. What good work does is stated, and no model answer is given.

## The six pages

Coset, same size, when equal, partition, uniform fibres, Lagrange. They need each other, and the reader may arrive at any of them. So each page says in one line what one must know; opens with what the reader may know under another name, or with a use; and names the reading only at the end. They differ in length and in order on purpose. "All cosets have the same size" is short, because the fact is short.

**Why a definition is right.** Three steps: the learner tries to make it from a case they know; what we want is stated as a demand; and a small theorem says that nothing else meets the demand. For cosets: the partitions of a group that left multiplication respects are exactly the partitions into left cosets of a subgroup. Then the rivals, each with what goes wrong.

**Comparing proofs.** The table asks the same questions of each proof, and ends in a judgement: which are one proof in two languages, where a circle threatens, and which one to take along to a new problem. That last is an exercise.

**Neighbours.** Sorted by what the link claims:

| Kind | Claim |
|---|---|
| The same, said differently | each follows from the other, here |
| More general, a special case | one follows from the other; what is lost is said |
| What rests on it | it is used there, with something else |
| The same thing in another setting | with the sense in which it is the same (below) |
| Easily confused with it | with an example in which the two differ |

"The same" has degrees, and the link names the degree: *a case of this*; *this is a case of it*; *carried over by* a named correspondence or choice, which may hold only under conditions (degrees of fields and indices, by Galois theory); *only alike*, with the place where the likeness ends. The library's relations (`same-idea-as`, `equivalent-to`, `generalises`, `confusable-with`) do not record this degree yet.

**Choosing a tool** is not practised on these pages, because a page names its own tool. It is practised under *Practise*, mixed, with the source named only afterwards.

## What was checked, and what was not

- **Lean.** All 51 fixed drills, the 10 families with changing numbers (1848 cases) and the 34 claims of the prose (in [claims.yaml](claims.yaml), and for the six pages in [library/pages](../../../library/pages/README.md)) have certificates in `lean/Arche/Drills/`, written by Opus 5.6 subagents. Each `scope` says what the theorem covers. The printed text of a case is not part of a theorem.
- **A second computation.** `tools/drills.py` works out every case again from the definitions. `prototype/check.py` does so for 22 statements in the prose and for the tilings of $\mathbb{Z}/12$.
- **On the page.** Every fixed drill and 1846 of the 1848 cases were answered through the page, at 1280 and at 390 pixels, and every key was accepted.
- **Reviewed.** Codex (GPT-6) reviewed the mathematics at `2f219ed99` on pull request 1215 and asked for corrections in 22 points, which have been made. Nobody but the writer and its subagents has read the corrected version.
- **Not done.** No learner has tried it. That 72 is the smallest $n$ for which the tiling question has the answer no is quoted, not proved.

## On the site

The reading `dev.grp.cosets.lagrange.equal-cosets` has these additions in its own source now, and the site shows them (`web/DESIGN.md`, "Drills"). The six pages are on the site too, on the pages of their atoms: their text is in [library/pages](../../../library/pages/README.md), and what is changed there is not changed in `prototype/pages.js`. The three proposed problems are not there yet, because they need atoms.

## Files

`claims.yaml` the claims of the prose, without those of the six pages; in `prototype/`: `reading.js` what is added to the reading; `assignments.js` the end of the inquiry; `pages.js` the six pages; `engine.js` the exercise, the pile, the bubble, the input; `app.js` the rooms and the margin; `text.js` and `drills.js` written by `build.py`; `check.py` the second computation for the prose. The figures are drawn by `tools/drill_figures.py`.
