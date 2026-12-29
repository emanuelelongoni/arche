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

## The repairs of 28 December

The tables above and below were made on 24 and 25 December, with fewer readings and the calculation of that time. With 442 readings in thirteen subjects a fresh look found four faults. The simulations had not shown them, because they ran on four subjects and no invented learner had begun nothing.

| Fault | Before | Now |
|---|---|---|
| Somebody who says "Nothing yet" everywhere: how probable the first readings of the subjects seemed | 0.65 to 0.67 | 0.23 to 0.26 |
| The same answers with another draw of the 1200 sets: readings whose probability moved by more than 0.2 | 12 to 77 of 442 | none, and none by more than 0.1, with four draws of four examples |
| A step deeper after twenty times "Not sure" | offered | needs a sign that you have what it starts from |
| After 1,800 answers about 300 readings: readings it still knew of | 166 | 300 |

The second came from the way the sets were drawn. Now they are built reading by reading, each choice weighed by the answers, and at the end each subject of each set is drawn anew as a whole, and kept or not by how well it fits. A test compares the outcome with an exact count on small examples.

A fifth fault came to light during the repair: whoever had begun nothing could press *I know this* and see no change. The word of the reader now counts as three answers.

Twelve invented learners of each kind study for twelve weeks in all thirteen subjects (`node web/scripts/simulate-study.mjs 12 84`), with the engine before and after:

| Learners | The proposal fits, before | Now | Mean squared error, before | Now | Readings still there a month later, before | Now |
|---|---|---|---|---|---|---|
| As the calculation expects | 89 ± 3% | 88 ± 4% | 0.043 | 0.036 | 53.0 ± 2.1 | 51.5 ± 2.1 |
| Had begun nothing | 88 ± 2% | 93 ± 1% | 0.011 | 0.002 | 44.2 ± 1.0 | 44.8 ± 0.9 |
| Knew much before | 81 ± 4% | 85 ± 3% | 0.091 | 0.080 | 108.3 ± 12.1 | 109.3 ± 12.0 |
| Knew things here and there | 69 ± 4% | 69 ± 3% | 0.203 | 0.197 | 134.4 ± 12.2 | 133.1 ± 12.4 |

So the repairs help those who begin, and for the others this shows no difference beyond chance. It is no evidence that real readers learn more.

The same evening the page was opened as a beginner who names no subject, and it offered the first reading on rings, "What does it mean that a ring acts?". By the plan it needs nothing, but its examples are groups. The plan says so under `helps`, and the engine had not read that. Now a reading was worth up to 30% less to somebody who has nothing of what helps with it. The 30% was a guess. The first proposal is now one that nothing else would have helped. In the simulation nothing changes beyond chance: proposals fit 93% before and now for those who had begun nothing, and 69% before and now for those who knew things here and there.

On the evening of 28 December the 30% became 40%. At 30% the first proposal for a beginner still hung on the draws in 4 of 336 cases (24 draws, each with "Not sure" in one of the thirteen subjects or in none), and one more reading in the plan was enough to change it. At 35% and more it happened in none of them. For twenty invented beginners over 84 days the change makes no difference beyond chance: proposals fit 92% before and 89 ± 2% now with check-ups, 91% before and 92% now without them. The test now looks at several draws.

## Known before, or learned here?

Invented learners study for sixteen weeks, one reading on each of five days a week, 80 readings in four subjects. They forget; what they work on lasts longer, and what stands on it helps by the 0.28 above. The engine sees only their answers (`node web/scripts/simulate-study.mjs 40 112`; 40 learners, the same for every way; standard errors of the last column 0.6 to 2.4).

On the evening of 25 December this showed a fault. Of readings that such a learner had never read and was never asked about, the engine believed some to be held with a probability above 0.9. In truth 9% of those were. It took every good answer as a sign of how far somebody had come in the subject, also the answers given right after reading a page. So whoever read twelve pages in order and answered well was soon thought to know pages further on, and was sent past them. Bayesian knowledge tracing has kept these two apart from its beginning: what was there at the start, and what was learned since. Now the engine does it too.

| Learners | Before: the proposal fits | Readings still there a month later | Now: the proposal fits | Readings still there |
|---|---|---|---|---|
| As the calculation expects | 53% | 42.4 | 86% | 61.6 |
| Knew much before (40 to 95% of what they could) | 36% | 56.7 | 71% | 75.3 |
| Knew things here and there, without what they need | 43% | 61.3 | 67% | 74.4 |
| Learn two readings a week elsewhere, and do not say so | 43% | 64.0 | 70% | 78.2 |
| Half of what they read does not stay at all | 68% | 30.2 | 74% | 33.6 |

"Fits" means that the learner has everything needed and does not have the reading. "Before" is the engine as it was, with its check after 6 readings or two weeks. The mean squared error of what the engine believes about a reading fell from 0.140 to 0.020 in the first row.

These learners were invented by the one who built the engine. The four other kinds were made to break its assumptions, and it holds with them, with one loss: of the last kind 78% of the proposals now come when everything they need is there, in place of 90%, because the engine expects a reading to stay. But that somebody who answers well after reading did not know the next pages is itself an assumption. A mathematician who leafs through what they know will at first be proposed things they have. For them there is an assessment, and the button *I know this*.

## When should one be assessed?

| Way, with the engine as it is now | Questions beyond the readings' own | The proposal fits | Has what the proposal needs | Readings still there a month later |
|---|---|---|---|---|
| Neither reviews nor checks | 0 | 78% | 82% | 45.2 |
| Reviews only | 209 | 86% | 94% | 60.8 |
| Reviews, and two more of them a day | 215 | 89% | 95% | 62.3 |
| Reviews, and a check after 6 readings | 265 | 89% | 95% | 63.1 |
| **Reviews, and a check after 12 readings or four weeks with any** | 232 | 86% | 93% | 61.6 |

- **Reviews make the largest difference.**
- **Checks add little or nothing now.** Before the repair they raised the last column from 30.4 to 42.4, because they corrected the fault. Without them the four other kinds of learners end with 74.1, 72.3, 77.6 and 33.0 readings, against 75.3, 74.4, 78.2 and 33.6 with them. So we ask half as often as before. We do not drop them: every invented learner answers three questions on each page, and a real one may answer none.
- They follow the work. Somebody on holiday is not asked at all.

## What did not help

All on the new engine with 32 learners, who differ in how fast they forget by a factor of about 1.8 up or down (standard deviation). The usual way left them with 61.1 readings.

| Way of coming back | Readings still there a month later |
|---|---|
| The interval fitted to each learner's own successes | 61.8 |
| The interval fitted to their true speed, which no engine can know | 59.4 |
| A third of that interval | 61.8 |
| What is best kept first; what is most probably held first | 61.0; 61.1 |
| The shortest interval first; the longest first | 61.8; 60.7 |
| What most stands on first | 61.3 |
| Leaving out what another review of the day uses; what any due one uses | 59.6; 61.3 |
| Up to eight a day in place of four | 60.1 |

The standard errors are about 1, so these are all the same. The code of these trials is not kept.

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

## A goal of several weeks, and how wide its mix should be

Sixteen invented learners who study everything, 84 days, one reading on each of five days a week (`node web/scripts/simulate-study.mjs 16 84 "mix:"`, 28 December 2026). Each value has its standard error. "Links" counts the pairs of readings from different subjects, both still there a month later, of which one needs or helps the other. "Whole" counts inquiries of which everything is there.

| Way | Proposal fits | Needs are there | Still there a month later | Links | Whole | Subjects |
|---|---|---|---|---|---|---|
| One reading at a time, as before | 0.91 ± 0.01 | 0.98 ± 0.01 | 53.3 ± 2.2 | 4.1 ± 1.1 | 1.9 ± 0.3 | 5.8 ± 0.5 |
| A goal, only going on | 0.89 ± 0.02 | 0.95 ± 0.01 | 53.8 ± 1.7 | 5.8 ± 1.4 | 3.2 ± 0.3 | 6.3 ± 0.5 |
| A goal, with something near | 0.90 ± 0.01 | 0.95 ± 0.01 | 53.2 ± 1.5 | 6.3 ± 1.0 | 3.2 ± 0.4 | 6.7 ± 0.4 |
| **A goal, the mix of the page** | 0.87 ± 0.01 | 0.94 ± 0.01 | 51.7 ± 1.9 | 7.1 ± 1.3 | 2.8 ± 0.4 | 7.2 ± 0.4 |
| A goal, wide | 0.86 ± 0.02 | 0.92 ± 0.02 | 51.5 ± 2.1 | 7.2 ± 1.1 | 2.3 ± 0.3 | 7.1 ± 0.4 |
| A goal, very wide | 0.89 ± 0.02 | 0.95 ± 0.01 | 53.4 ± 1.8 | 6.5 ± 0.9 | 3.4 ± 0.3 | 7.1 ± 0.4 |

A goal costs a little of the fit, since a plan for weeks cannot follow every answer. No way makes these learners keep measurably more or less. With a goal they bring more inquiries to an end and perhaps join more across subjects. Between the mixes there is no difference that sixteen learners can show, so **no optimal mix is known**. The mix of the page is a judgement: enough of one thing to get somewhere, and something of another subject every week. The learners do not get tired or curious, and they gain nothing from seeing how things hang together, which is the reason for going wide at all. Only real readers can decide it.

A first version took ground that was there with a probability of 0.6. Its proposals fitted in 77% only. The goal now stands on what is there with 0.75, or comes earlier in it.

## What is still a guess

The chances of 93, 87 and 78% that somebody who has a reading answers an easy, a middling and a hard question rightly, the chance to guess, the loose links, the first interval of 3 days, how many minutes a reading takes, and that a self-judged answer from memory counts half. The page stores with each answer how probable a right one seemed, so real answers can correct all but the minutes.

Not tried, for want of a key: decision models such as Gemini Decision 2, which return calibrated probabilities. They could check links and question marks when the library is built. The free tier trains on what is sent, so no reader's text may go there.
