# What next: finding the edge of what a reader knows, and building on it

Proposal and first version, 24 December 2026, by Opus 5.6. It can be tried at `/next`. The content of the questions is in [library/placement](../../../library/placement/README.md).

The owner asked for the part of Math Academy they like, a proactive recommendation of what to do, "paired with a robust assessment system that finds the edge of my knowledge and builds up (while giving me the freedom to read everything)".

## What it does

1. **Two questions about yourself.** How far have you come with groups, and which of permutations, remainders and matrices do you know? No later question uses what you lack.
2. **At most 16 questions.** Each is chosen because its answer would say most about where your edge is: the readings you do not have although you have everything they need. *Not sure* is an answer. Nothing is said about right and wrong until the end; then all answers are there with explanations.
3. **Up to four kinds of step, each with its reason.**
   - *Go on*: the next reading, and two others behind a fold. If you name something you want to reach, such as Sylow's theorems, they lie on the way there.
   - *Go deeper*: a question about something you have. Does the converse hold, what if a hypothesis goes?
   - *Look across*: the same idea in another subject, such as rings, order or linear algebra.
   - *Keep*: the questions that come back.
4. **Questions that come back** after about 3, 10, 30, 90 and 240 days, for what you had. After a miss, the next day.
5. **A picture of the plant**, with what you seem to have, what is proposed and what comes later. You can correct every leaf, and every page opens at any time.

Everything you answer in the drills and exercises of a reading changes the picture too, with half the weight, because the page has just explained it.

## What it covers now

88 readings on groups, with two questions each. Since 25 December 2026 most of the questions are drills of the readings, chosen from those that their writers proposed. Where a proposal was only a sentence, or could be answered without the reading, another drill of the same page was taken. Some questions of the first version remain, and 17 of them were written for this page. Every key has a Lean certificate.

Left out are readings on groups that need one from a subject with no questions yet: *every set a group*, *maximal subgroups* and *the distributive lattice*, which need readings on choice, on sizes and on modules. The four older Sylow readings keep their first questions until their drills are done. The two newer ones, and five readings on simple groups, have none yet.

Eight readings on rings and four on linear algebra have their questions in files of their own. The page does not use them yet.

## Why it is made so

| Choice | Reason |
|---|---|
| Few questions, chosen by the links between the readings | Math Academy and ALEKS both do it. In ALEKS at most 29 questions place a student among 314 items, and its predictions change little after about the tenth ([Cosyn and others, 2021](../../research/measuring-understanding.md)). |
| Ask about the edge, and not about every reading | A paper of December 2026 ([arXiv 2612.15994](https://arxiv.org/abs/2612.15994)) saved 24 to 35% of the questions this way, in simulations only. |
| A reading can be had although something it needs is not | The links of the plan are advice about teaching and no logical implications. In the same paper 16 of 50 generated links were rejected. |
| A proposal and not an order | In a randomised study with 530 students ([Meyer and Friege, 2026](https://doi.org/10.3389/feduc.2026.1894519)) those who could overrule the recommendation learned no measurably less, and liked it. About 84% of the recommendations were followed. Only 229 records were complete. |
| Adapting at all | In a randomised trial in ten high schools ([arXiv 2608.16907](https://arxiv.org/abs/2608.16907)) choosing the next programming problem for each student gave 0.15 standard deviations more in an exam than a fixed order. Beginners gained, and students with experience did not. |
| Old things come back at growing intervals | Spacing helps in mathematics: 0.28 standard deviations over 27 studies (Murray, Horner and Göbel, 2025; read in a summary only). |
| **No credit for an old reading because a later one went well** | Math Academy gives such credit, but withholds it very often in proof-based courses, and no study tests it for proofs. So a reading comes back until it was answered itself. |
| No score, no streak, no time | Rulings R6 and R8 of the [vision](../../vision/vision.md). |

No study found here tested any of this with adults who learn mathematics by proofs. The nearest are school mathematics and first programming. What works for one reader has to be seen from that reader's answers.

## How the calculation goes

`web/lib/study/known.ts` keeps 1500 possible states of knowledge, each a set of readings one may have. A state is likely when each reading in it stands on what it needs, and when it reaches about as far as the reader said. Each answer makes some states likelier: somebody who has a reading is taken to answer its question rightly in 88 of 100 cases, and somebody who has not, as often as guessing allows. The next question is the one after which, on average, least doubt is left about the edge. It stops when the best question would tell little, or after 16.

The proposal is the reading that is most probably on the edge, weighed by how much stands on it, by the inquiry begun last, and by the aim. It runs in the browser and nothing is sent.

**The numbers 88, 0.05 for a loose link, and the intervals are guesses.** With each answer the page stores how probable a right answer seemed before. After a few hundred answers one can see whether 70% means 70%, and set them right.

**Deeper and across.** 50 steps are written by hand in [library/placement/steps](../../../library/placement/README.md), 36 deeper and 14 into another subject, and the plan's arcs give 2 more. One is offered only when every reading it starts from is held with a probability of at least 0.7, and never when it uses what you lack. Readings answered lately or on the way to your aim count more, and the day decides among equals, so that all have their turn. *I know this* and *Not this week* work here too. There is no search by similar text: measured on the plan, the ten nearest texts contain only 16% of its steps between subjects, and similar is not what a reader who wants to understand more needs. The numbers are guesses, as above.

## How well it finds the edge

With the 88 readings, on 160 invented learners of each kind (`node scripts/simulate-placement.mjs 160`), after 12 questions. "Fits" means that the first proposal is new to the learner and everything it needs is there.

| Way of asking | Learners as the calculation expects: judged rightly | fits | Learners with holes, who are careless and guess: judged rightly | fits |
|---|---|---|---|---|
| No questions, only what they say | 78% | 15% | 66% | 14% |
| Questions at random | 89% | 28% | 79% | 36% |
| The same 12 questions for everybody | 89% | 27% | 80% | 36% |
| The most uncertain reading | 93% | 68% | 81% | 47% |
| **The edge** | 93% | 77% | 81% | 56% |
| The edge, as the page does it, with 14 to 16 questions | 95% | 81% | 82% | 66% |

So choosing the questions makes the first proposal fit nearly three times as often for the first kind of learner, and half as often again for the second. The edge is ahead of the most uncertain reading by about nine points for both, which 160 learners suggest and do not prove. Where the first proposal does not fit, the learner mostly has it already: everything it needs was there for 93% and 84%. That is why *I know this* stands beside it. These learners are invented, and real ones will do worse.

## What comes next

1. **Use it.** The owner tries it, and says where a proposal or a question was foolish.
2. **Keep it in the account.** Now it is in one browser. The answers are a list that only grows, so two devices can be joined without loss.
3. **Two questions with every new reading.** It is now a rule for writers, and the page grows with the plan. Linear algebra and rings follow when they have readings enough. Then one placement crosses subjects: a reader without determinants is sent there first.
4. **A day.** The desk opens with one reading, what comes back, and a problem, in the proportion the reader likes. This is stage 4 of the strategy.
5. **Written proofs.** An answer that is only chosen shows little about proving. When the review of written answers is ready, a gap or an error that the reader accepts can already guide what to read. "No fault found" counts for nothing until the reviewer has been measured on answers with known faults.
6. **Set the numbers right** from real answers, as above.

## What a reviewer should check

- The 50 steps in `library/placement/steps/groups.yaml`: whether each `why` is true as it stands, and whether the target answers its question. An Opus 5.6 subagent, briefed by the writer, read a first version and found 12 sentences to correct and 15 steps that led nowhere new. The corrections and the nine steps that came in for those, have been read by the writer only. Nobody independent has read any of it.
- The 17 new questions in `library/drills/placement.yaml`, their explanations, and the theorems in `lean/Arche/Drills/Items/Placement{Laws,Quotients}.lean`. An Opus 5.6 subagent wrote the theorems and gave the questions a first read. A Codex review on GitHub (model not stated) read 16 of them and `library/placement/groups.yaml`; its one finding, an exercise that did not name its theorem, was answered with `every-subgroup-of-index-three`, which nobody independent has read.
- Whether each question in `library/placement/groups.yaml` asks for its reading, whether its words stand alone, and whether `needs` names all that it uses. The choice was made by the writer alone, on 25 December 2026.
- The needs in the plan. They now decide what is proposed.
