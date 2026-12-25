# What next: the evidence behind the engine

Written on 25 December 2026 by Opus 5.6. No independent review has happened. The design it supports is in [README.md](README.md).

Three kinds of evidence stand here and must not be mixed up: what others found with real learners, what we computed from public answers of real learners who are not ours, and what we simulated with invented learners. None of it is about adults who learn mathematics through proofs, because nobody seems to have measured that.

## What others found

| Finding | Source | What we do with it |
|---|---|---|
| Asking where the answer says most about the frontier saves 24 to 35% of the questions. Simulated only, with 25 to 72 skills. | [arXiv 2612.15994](https://arxiv.org/abs/2612.15994) | An assessment chooses each question. |
| ALEKS repeats an assessment after a certain number of topics learned or a certain time worked. What was mastered at the edge is answered rightly about 0.6 of the time later, and what lies five or more layers below about 0.8. | Cosyn and others, 2021 (preprint) | Checks follow the work and not the calendar. What nothing stands on yet comes back first. |
| Spacing in mathematics gains 0.28 standard deviations over 27 studies. That recalling beats restudying in mathematics is not settled. | Murray, Horner and Göbel, 2025 | We space. We ask questions for what they show and for the reader's sake, and claim no more. |
| Exercises of several kinds mixed, instead of one kind at a time: 61% against 38% in a test a month later, in 54 classes. | Rohrer and others, 2020 | Neighbours in a session come from different subjects or inquiries. |
| Questions before a text help with what they asked (0.54) and hardly with the rest (0.04). | St. Hilaire and others, 2023 | A few questions before a new subject, to place the reader, and no promise that they teach. |
| Practice by recall in nine university courses helped with problems of the same form and little with distant ones. | Bego and others, 2024 (abstract only) | Coming back asks for another purpose each time, and sometimes for the statement with its proof. |
| Simple models of memory with 7 numbers predict nearly as well as one with 34. | [arXiv 2610.10548](https://arxiv.org/abs/2610.10548) | Ours is simple. |

We found no study on writing proofs from memory. That part is a bet.

## What 26 million answers say

Junyi Academy published the answers of 247,606 learners to 722 exercises of school mathematics, with the 899 links that its teachers drew between them (Chang, Hsu and Chen, 2015; for non-commercial use, and not repeated here). We asked it about the assumptions that our engine had made by guess.

1. **What was once practised well is forgotten slowly.** After a good end, the first answer on a later day is right in 87% of the cases after one day, and still in 84% after four months or more (636,174 returns of 41,211 learners). Those who return may be those who remember, so the true loss is larger.
2. **Work on what stands on a thing keeps it alive, but only a little.** A good answer there is worth 0.28 (95% interval 0.20 to 0.36) of a good answer about the thing itself. Unrelated work is worth nothing. Our first version gave no such credit. Now a good answer about a reading counts one quarter for what it needs.
3. **How hard a question is matters far more than the map.** To predict the first answer to a new exercise, its difficulty alone gives an AUC of 0.795 (0.5 is a coin, 1 is certainty); the learner's general level raises that to 0.813; the links between the exercises add nothing more. So the map is for deciding what can be understood next, and not for guessing who will answer what.
4. **We do not have that difficulty yet, and few answers would give it.** Without any data the engine reaches 0.671. With 3 answers for each question 0.738, with 10 answers 0.776, with 100 answers 0.805.
5. **A guess of the difficulty is better than none.** Opus 5.6 put 150 exercises in order from their names alone. The rank correlation with the truth was 0.63 (0.53 to 0.72), against 0.47 for the depth in the map. So the engine now uses the mark `load`, which the writers gave each drill.

School exercises are not proofs, and these numbers may be different here.

## When should one be assessed?

Invented learners study for sixteen weeks, one reading on each of five days a week, 70 readings in four subjects. They forget; what they work on lasts longer, and what stands on it helps by the 0.28 above. The engine sees only their answers (`node web/scripts/simulate-study.mjs 40 112`; 40 learners, the same for every way; standard errors of the last column about 1.3).

| Way | Questions beyond the readings' own | The proposal fits | Has what the proposal needs | Readings still there a month later |
|---|---|---|---|---|
| Neither reviews nor checks | 0 | 19% | 53% | 17.8 |
| Reviews only | 125 | 29% | 66% | 28.2 |
| Reviews, and two more of them a day | 134 | 30% | 59% | 28.7 |
| Reviews, and a larger exam every four weeks | 189 | 42% | 77% | 35.1 |
| Reviews, and a check every two weeks | 206 | 46% | 80% | 37.3 |
| Reviews, and a check after 3 readings | 239 | 42% | 84% | 34.3 |
| Reviews, and a check after 8 readings | 204 | 43% | 76% | 37.2 |
| Our first idea: when the doubt has grown | 195 | 39% | 76% | 33.8 |
| **Reviews, and a check after 6 readings or two weeks with any** | 215 | 47% | 78% | 37.8 |

- Reviews make the largest difference, and checks add to it. More reviews of the kind that is due add nothing.
- When exactly a check comes matters little. Our first idea, to measure the growing doubt, was more complicated and did not do better, so we dropped it.
- Of the ways that did equally well we took the one that follows the work: somebody who studies a lot is asked sooner, and somebody on holiday is not asked at all.

"Fits" means that the learner has everything needed and does not have the reading. The two marked runs, every two weeks and ours, were computed after the choice of subject for a check was repaired, the others before it; by that repair the every-two-weeks row went from 45 to 46% fitting, from 76 to 80% having what is needed, and from 37.5 to 37.3 readings.

## How well one assessment finds the edge

96 invented learners of each kind, each asked about one of the twelve subjects with all it needs of others (`node web/scripts/simulate-placement.mjs 96`). At most 12 questions.

| Way of asking | Learners as the calculation expects: judged rightly | the first proposal fits | Learners with holes, who are careless and guess: judged rightly | fits |
|---|---|---|---|---|
| No questions, only what they say | 80% | 15% | 75% | 19% |
| Questions at random | 89% | 39% | 80% | 38% |
| The same 12 questions for everybody | 91% | 60% | 79% | 35% |
| The most uncertain reading | 95% | 81% | 86% | 60% |
| The edge | 93% | 77% | 84% | 59% |
| **The edge, as the page does it, which stops when little is left to learn** | 93% | 77% | 84% | 60% |

Choosing the questions helps. Asking about the edge, as the paper above advises, is no better here than asking about the reading that is most uncertain, and may be a little worse; the differences are within what 96 learners can show. We keep the edge until real answers decide. Real learners will do worse than these.

## A path, or the best next step?

Sixty invented readers of each kind walk to a goal, after an assessment of at most 12 questions (`web/scripts/simulate-paths.mjs`). They understand 90% of what they can follow and 35% of what they cannot. In the last column stands how much of what the goal asks for they have at the end. "Had from 0.8" means that a reading is passed over if the reader has it with a probability of 0.8; one that was read, from 0.4.

| Way | Readings, knows little | Too early | Had at the end | Readings, knows more | Too early | Had at the end |
|---|---|---|---|---|---|---|
| Path, had from 0.6 | 16.6 | 9.0 | 64% | 14.7 | 7.6 | 65% |
| Path, had from 0.7 | 17.1 | 8.5 | 69% | 15.2 | 7.0 | 74% |
| **Path, had from 0.8** | 18.7 | 5.9 | 81% | 16.1 | 4.8 | 83% |
| From the ground up, had from 0.85 | 29.7 | 10.5 | 79% | 28.1 | 8.3 | 80% |
| Best next step towards the goal | 17.2 | 9.6 | 62% | 14.3 | 7.9 | 67% |
| The whole way, nothing passed over | 17.6 | 3.4 | 74% | 17.1 | 3.1 | 78% |

So the site uses 0.8. A best next step that knows only the subjects, and not the goal, took more than 70 readings and brought about 60%; it was not made for this. The readers are invented, the shares of understanding are assumptions, and with 60 readers differences of a few points mean nothing. The last way does nearly as well as a path here, because these readers know little on the way: 2 to 5 readings of 17.

## What is still a guess

The chances of 93, 87 and 78% that somebody who has a reading answers an easy, a middling and a hard question rightly, the chance to guess, the loose links, the first interval of 3 days, how many minutes a reading takes, and that a self-judged answer from memory counts half. The page stores with each answer how probable a right one seemed, so real answers can correct all but the minutes.

Not tried, for want of a key: decision models such as Gemini Decision 2, which return calibrated probabilities. They could check links and question marks when the library is built. The free tier trains on what is sent, so no reader's text may go there.
