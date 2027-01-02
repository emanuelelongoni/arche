# Two loops: training and inference

*2 January 2027, Opus 5.6. The words **training** and **inference** are the owner's. They have agreed to the training loop, and decided that whoever makes a text also picks or makes its exercises and problems. The owner doubted the comparison in inference, rightly, and it is gone. The tests and the way to judge a batch are proposals.*

**Training** makes a few pages as good as we can, and with them the method: the briefs, the checklist and the references. **Inference** uses the method on many pages and does not change it. Between the two stands **validation**: the method is tried on texts from which nothing was learned. An excellent page does not show that its method is excellent. It may have been the leading session, or the subject.

| | Training | Inference |
|---|---|---|
| Makes | a page that others are held against, and a better method | a page |
| Searches among | whole pages | designs, at most |
| Judged by | three blind readers, a severe one, then the owner | one severe reader, and the owner by sample |
| Rounds | up to three | one, and a second only if a gate stays shut |
| Changes the method | yes, that is its purpose | never; it leaves notes |
| Exercises and a problem | picked or made with the page, solved by somebody who has not seen the answers | the same |
| Cost of a page, subagents only | 4 to 6 million tokens (estimate) | about 1 million, with a design about 1.5 million (one page of each kind in test 1, exercises and a problem included) |

A **run** is a whole campaign, such as the older readings. A **group** is twenty finished pages of it.

The gates are the same in both. Inference is allowed to search less, not to be less good.

## Three grades

The owner's division, with a limit for "high load" that we propose:

| Grade | Texts | Way |
|---|---|---|
| **Bespoke** | levels 3 and up, and every page that is to become a reference | the training loop, and the owner takes part from the design on |
| **Made to measure** | level 2, and readings with a load of 100 or more (61 of the 427 in the present run) | inference, always with a design from nothing |
| **Series** | all other readings | inference, with a design only if a fresh reader says that the old conception holds the page back |

- **Level and load are two different reasons for care.** A high level is hard to conceive, and few readers meet it. A high load is met by nearly everybody, and a mistake there is inherited. So the grade follows whichever asks for more.
- **An inquiry is designed before its readings**, because its design decides what each of them is for.
- A page on which an inquiry turns, or which beginners meet first, may be moved up a grade by the one who leads.
- These briefs were made for readings. Nobody has yet tried them on a level above. The first text of each level is therefore training, even where a grade below would do.

## Training: one page, as good as we can

1. **Look.** One session finds the best expositions elsewhere ([design.md](briefs/design.md), part 1).
2. **Design.** Five sessions design the page from nothing: the three angles of the brief, one from another subject, and one that begins with the strongest objection to the other four. The leading session tests the central argument of each. A reader who knows none of the designers puts the designs in order.
3. **Write two pages.** Two sessions write a whole page each, from the two best designs. A plan can look better than its page. Three blind readers choose, in different orders of reading.
4. **Spark**, by a fresh session, on the page that won. What the other page does better is offered to it as well.
   The exercises and a problem are picked or made in steps 3 and 4 ([questions.md](questions.md), sections 2 and 3). Three sessions solve the problem without its solution, and say where they began.
5. **Compare** with the best exposition elsewhere and with the last round. The severe question of [compare.md](briefs/compare.md) is asked each time.
6. **Decide.** Sort what the severe reader says. Is it about the conception? Then a new round begins at step 2. Is it about a place on the page? Then mend it, and compare again.
7. **Check**, corrections, second reading of the corrections. This comes once, after the last round.
8. **The owner reads.** Their verdict is a note with `--seen-by owner`, and only it makes a page a reference.
9. **Take the lesson out.** Notes, and then the next version of the briefs. Write down what each step brought. A step that brought nothing on three pages goes.

**Stop** when a round brings no clear gain (fewer than two of three readers prefer it) and the severe reader names nothing that concerns the conception. Stop after three rounds in any case. To beat the best page elsewhere is a gate on the way to the owner and not a reason to stop: on the sums of two squares a reader preferred our page with 93 per cent, and named eight things in the same breath that were worth mending. A page that does not pass this gate after three rounds becomes no reference.

**One reference for each kind of page**: a concept, a proof, a technique. (The first hard problems with pages of their own are in pull request 3838.) They come from different subjects. A single reference teaches its own tricks along with its quality.

## Validation: does the method work without its makers?

A session that took no part in the training gets the repository and one ID, and nothing else. What it has to ask is a gap in our documents.

| Test | Texts | Method | Asks |
|---|---|---|---|
| **1** | 3, one of each kind | may change afterwards | Do the documents suffice? The owner reads all three, and may make them the first references. *On 2 January 2027 the owner would have put each of the three online.* |
| **2** | 8, from eight other areas, some with a low load | **frozen** before it begins | Does it work on texts that it has not seen? |
| **3** | the first text of each lane of the large run, then all lanes wait | frozen, and the same for the whole run | Does it work side by side: letters, servers, merges, cost? |

Nobody uses a text for two tests, and nobody replaces one because it turns out to be hard. Between two tests one session that raises no text makes the next version from the notes. If test 2 fails, its eight texts are used up, and it is made again with eight others. If it passes and only small things change, test 3 is the test of these changes.

Test 2 is passed if all of this holds:

- Further readers, who were not in the loop, find no false sentence in any of the eight.
- **One reader gets all eight pages at once** and is asked only what they have in common. Each page that shares something with another is put to the test of [README.md](README.md#each-text-finds-its-narrative-in-its-own-mathematics). None wears a form that it does not need.
- The owner reads three pages, chosen as the last section says, and would put each of them online.

**Three measurements go with the tests.** They ask questions to which nobody knows the answer, and the session that makes the next version does them, not the lanes:

1. *Does our check find what is false?* After test 1, three false sentences are planted in a copy of each page, of the kinds that Astra finds most, and a fresh reader checks the copies. If fewer than seven of the nine are found, the brief of the check changes before test 2. *Done on 2 January 2027: nine of nine. The same readers found more in the finished pages, so one check does not find everything.*
2. *Is a design worth its price?* For two of the eight texts of test 2, drawn by a program, the page is made a second time without a design. Three blind readers compare. This decides whether the series needs designs at all.
3. *How much is left for Astra?* In the 36 readings of 31 December that it read after two passes, Astra found 394 things, eleven in each. The owner starts it on the three pages of test 1 as they were before our check. If it finds what our check found, the check stops looking for false sentences, and only solves the exercises and says whether the page stands.

The owner's verdict decides. Eight texts are too few to prove that a method works, but they are enough to find out that it does not.

**The judge was tested too**, on 1 January 2027, by a session that had not written the brief. Twelve fresh readers each got a pair with a known answer: a page that was padded, one whose turning points were told in advance, one that looked better and was false at its centre, one with many tools and no reasons, and others.

- Nobody preferred the worse text. All ten readings with a clear answer were right, nine of them with 82 per cent or more.
- **A 66 means nothing.** One reader gave it to a pair that was equal, and another to a page with 15 per cent of padding in new words. So below 75 per cent two texts count as equal. Nothing fell between 66 and 82, and 75 is a choice within this gap.
- *What this does not show.* There was one reading for each trap, and ten of ten still allow an error in one case of four. Most faults were strong. Whether our readers can order two good pages of different design is not known. The verdicts of the owner have to show it. The questions on mended sentences and on needless passages came in after the test and are not tested.

If [compare.md](briefs/compare.md) changes again in what it asks for first, test it again.

The texts, agreed with the session that plans the run:

- *Test 1*: `dev.lin.spaces.span.what-is-reached` (concept), `dev.grp.cosets.lagrange.equal-cosets` (proof), `dev.nt.division.linear-equation.reached-from-two` (technique).
- *Test 2*: `dev.ana.deriv.mean-value.two-cameras`, `dev.ring.quotient.kill.what-else-is-zero`, `dev.top.nearness.touching.from-outside`, `dev.set.numbers.recursion.postman`, `dev.fld.extensions.finite-domain.room-to-divide`, `dev.geo.between.hull.the-dog-is-home`, `dev.cat.products.arrows.one-after-another`, `dev.lin.det.sign.two-squares`.
- *Test 3*: the first text of each lane, by load, without those above.

## Inference: many pages, one method

For each page the order of [README.md](README.md): design if it is needed, lift, spark, check, corrections read by somebody else, notes. The method is frozen for the whole run, except for a fault that brings false sentences. Each step has a **gate**:

| Before | the gate asks |
|---|---|
| the lift | Would this be the best page on its question if every sentence were perfect? A fresh reader answers and names the best rival, not the session that would have to pay for the design. If not, a design. |
| the corrections | Does the page stand? The one who checks it answers by the third part of [check.md](briefs/check.md). If not, another round begins, and nobody polishes sentences that will go |
| Astra and the Desk | Does `quality.py status` ask for nothing more? |

**Stop** after one round if the gates are open. If one is shut, one more round. If it is shut again, **set the text aside**: the old version stays in the library, the attempt stays on its branch, and a note says why. A text that fails twice has found something that the method cannot do yet. It is worth more as the next page in training than as a third attempt.

### When to compare

Two texts are compared blind **only if nobody knows the answer beforehand**:

- in training: two new pages, two rounds, our page against the best exposition elsewhere;
- in a test of the method: with a step and without it;
- among finished pages: which of these five is the lowest (below).

**Not old against new.** The new version won all eight of our blind comparisons of this kind. So the result told us nothing, and it cost about 100,000 tokens a page, an eighth of the whole. The reason is not the age of the old texts: of the 427 in the present run at least 391 were written by Opus 5.6 too. They had one pass and not three. What the comparison did give was its last question, what keeps the better page from being the best, and the list of what the old one did better. Both are now part of the check, which a fresh reader does anyway.

**References come after the design.** A writer reads the reference of its kind, and one of another kind, only when the design stands, or, without a design, when the judgement of the old page is written down. Before that they would give it their device instead of their standard.

## Many writers, one voice

- **An inquiry never goes to two threads.** Neighbours share letters, pictures and running examples, and most of what must agree lies inside one inquiry.
- **One sheet of letters for each subject**, at most one page: which letter stands for what, the word for each idea where there are two, which way maps and products go, the running examples, and what up, right and dark mean in the pictures. They are in [letters](letters/README.md), made from the existing readings on 2 January 2027, and one session corrects them from the finished pages before the run begins. Writers follow it, and a wish to change it is a note.
- **No commit touches two pages.** The shared files that conflict are named in [AGENTS.md](../../AGENTS.md).
- **Each page finds its own form** ([README.md](README.md#each-text-finds-its-narrative-in-its-own-mathematics)). The leading session looks at the neighbours in the inquiry only when a design stands. If two of them turn out alike, it asks which one needs the form, and the other goes back to its mathematics. Nobody counts forms, and nobody hands a count to a writer.

**Cost.** A run of 400 pages takes between 400 and 600 million tokens at these prices, without the leading sessions. Test 3 measures the real price. Then each lane gets a limit, and a run begins with the pages of the highest load, so that it can stop at any time and the best part is done.

## How the owner judges a run

Nobody can read four hundred pages twice. And a few pages drawn by lot say little: if ten of them are all good, a quarter of the run may still not be. So **read from the bottom**.

**This is not the comparison that was dropped.** One reader orders five new pages, and the answer is open.

1. When twenty pages are finished, blind readers get them in groups of five and put each group in order. One more reader orders the lowest of the groups. So the lowest page of the twenty is known, and a few that stand just above it.
2. The owner reads three pages, says yes or no to each, and is told only afterwards which was which: **the lowest**, and **two drawn by lot** by a program after all texts are finished, so that nobody can polish the sample.
3. If all three are good enough, the group is taken. A page that is refused goes back with the reason. Then blind readers look through the rest of the group for the same fault, and the owner reads the two next lowest.
4. The pages drawn by lot test the order itself. If the owner finds one of them clearly worse than the lowest, our readers do not see what the owner sees. Then the order is worth nothing, and this is the most important finding of the day.

**The order has to earn trust first.** In the three tests the owner reads nine pages in this way. Only if their verdicts and the order agree there does a low page speak for those above it. If they do not, we have no short cut: the owner reads by lot and by subject, and the run grows more slowly. After three groups without a refusal, the lowest page of each group is enough.

Groups, because a comparison with one fixed reference does not separate well: it gave 66 per cent, which means equal, before and after the second round on the sums of two squares, while a direct comparison of the two gave 84 and 82.

## What can go wrong

- **The judge is a relative of the writer.** All blind readers so far were Opus 5.6. They may like what Opus likes. So every verdict of the owner is entered and held against theirs.
- **No learner has read anything yet.** The only test of a lesson is somebody who did not know it before. Two or three students on the reference pages, asked only where they stopped and what they would tell a friend, would teach us more than a further round.
- **The method learns to please the checklist.** That is why the number of gaps is no mark, and why the owner reads the lowest pages.
