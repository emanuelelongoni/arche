# What next: finding the edge of what a reader knows, and building on it

Proposal and first version, 24 December 2026, by Opus 5.6; all subjects, sessions, checks and new reviews since 25 December. What it rests on, with measurements, is in [evidence.md](evidence.md), and how it compares with the best that is known in [state-of-the-art.md](state-of-the-art.md). It can be tried at `/next`. The content of the questions is in [library/placement](../../../library/placement/README.md).

The owner asked for the part of Math Academy they like, a proactive recommendation of what to do, "paired with a robust assessment system that finds the edge of my knowledge and builds up (while giving me the freedom to read everything)".

## What it does

1. **What you say about yourself.** For each of thirteen subjects: how far have you come, and do you want to study it now? Also which of permutations, remainders, matrices and the like you know. No later question uses what you lack.
2. **An assessment**, of the things you said you have met or want to study. Each question is chosen because its answer would say most about where your edge is: the readings you do not have although you have everything they need. It ends when the best question left would tell little. *Not sure* is an answer. Nothing is said about right and wrong until the end; then all answers are there with explanations, and in words how far you seem to have come and what lies within your reach.
3. **A session for 15, 30 or 60 minutes**, in this order:
   - *Coming back*: one question each about what you are about to lose, first what the next reading needs, from changing subjects;
   - *Some questions*, if a check is due;
   - *Go on*: the next reading, with its reason, and two others behind a fold;
   - with an hour, *From memory*: write a statement with its proof without looking, compare, and judge yourself or ask for a review;
   - with an hour, *Go deeper* or *Look across*: does the converse hold, what if a hypothesis goes, where is the same idea in another subject?
4. **Two forms to compare**: the session as a list, or one thing at a time.
5. **A picture of the plant** for each subject, with what you seem to have, what is proposed and what comes later. You can correct every leaf, and every page opens at any time.

Everything you answer in the drills and exercises of a reading changes the picture too, with half the weight, because the page has just explained it.

Since 25 December there is also **a path to something one wants**: [paths.md](paths.md). And with **several goals at once**: [goals.md](goals.md). How inquiries, treatises and the other larger texts come in: [levels.md](levels.md).

## The goal of the next weeks

The owner, 28 December 2026: a recommendation "should not be just a n+1, what is next, but should pick a larger goal for the short-to-medium term, which will then be unpacked further. The goal can be composite." So `/next` and the front page now show one goal of about twelve readings, some three weeks for somebody who reads one on most days. It has two to five parts. Each part is an inquiry, with the readings of it that are still lacking.

| Who | The parts |
|---|---|
| has named an aim | the next pieces of the way to it, in the order of the chosen way |
| studies everything, or has named no aim | mainly one inquiry (5 readings), what goes on from it (3), something close to it from another subject (2), something far away (2) |
| studies some subjects | the same from these subjects; with several of them more of the second subject and less of the first, and nothing far away with one or two |

How close two inquiries are is counted from what the plan says: six tenths for readings of one that need, help or lead to readings of the other, and four tenths for how closely their subjects are joined in the same way. Every reading of the goal comes after what it needs.

The goal stays until it is reached, or until the reader changes the aim, the subjects or what they said about themselves. What they put off or know already is taken out, and a part of the mix can be exchanged. When it is reached, some questions ask what of it has stayed, and the answers shape the next one. The reading proposed now is always one of the goal: on the way to an aim the next in order, otherwise from the part of which the least is done, so that the parts take turns.

**Progress** is told in readings and not in points: for each part a mark for every reading (done, next, worth another look, put off, still to come), and below it how many readings of the whole aim one seems to have, by subject.

**From scratch.** One subject or all of Archē can be begun as if one knew nothing of it. Then no questions come first, and what was answered or said before that moment does not count there. The answers are kept, and one press lets them count again.

**One's own work first.** Whoever has an account, or has said on `/next` what they study, finds their next step and their goal at the top of the front page, and the page of the day below. The choice at the foot of the page changes this.

The code is `web/lib/study/stretch.ts`. The sizes of the parts are guesses; what invented learners say about them is in [evidence.md](evidence.md).

## When one is assessed

| When | What is asked | Questions |
|---|---|---|
| At first | the subjects you have met or want to study, with what they need of others | 6 to 24 |
| Before you begin a subject, if it builds on others | only what its first readings need, and whether they are new to you | 2 to 6 |
| When the goal of the weeks is reached | what of it has stayed | 4 to 8 |
| After 12 readings or after four weeks, whichever comes first, also after a pause | what you have read in the subject with the most doubt, and what stands next to it | 2 to 6 |
| When you name something you want to reach, if you ask | the way there | 3 to 10 |
| Whenever you want | one subject | 5 to 12 |

So the interval is counted in work and in time, and `/next` says when the next check comes. All of these are offered, and none has to be taken. Simulated, the regular check adds little since the engine keeps apart what you knew and what you learned; it stays for readers who leave out the questions on the pages ([evidence.md](evidence.md)).

## How things come back

After about 3, 10, 30, 90 and 240 days, for what you had; after a miss, the next day. A good answer about a reading counts one quarter for the readings it needs, so what you use rests longer.

**You are never sent to read a page again.** You get a question, out of all that are written for the reading (for half of the readings seven or more). After one that went well it asks for another purpose, and for something harder. After a miss you see the explanation, and then the same thing is asked in other words. Only then is there a link to the page, for whoever wants it.

## What it covers now

442 readings in thirteen subjects, with two questions each for an assessment, and 109 steps deeper or across. Most of the questions are drills of the readings. Every key of a drill has a Lean certificate.

## Why it is made so

| Choice | Reason |
|---|---|
| Few questions, chosen by the links between the readings | Math Academy and ALEKS both do it. In ALEKS at most 29 questions place a student among 314 items, and its predictions change little after about the tenth ([Cosyn and others, 2021](../../research/measuring-understanding.md)). |
| Ask about the edge, and not about every reading | A paper of December 2026 ([arXiv 2612.15994](https://arxiv.org/abs/2612.15994)) saved 24 to 35% of the questions this way, in simulations only. |
| A reading can be had although something it needs is not | The links of the plan are advice about teaching and no logical implications. In the same paper 16 of 50 generated links were rejected. |
| A proposal and not an order | In a randomised study with 530 students ([Meyer and Friege, 2026](https://doi.org/10.3389/feduc.2026.1894519)) those who could overrule the recommendation learned no measurably less, and liked it. About 84% of the recommendations were followed. Only 229 records were complete. |
| Adapting at all | In a randomised trial in ten high schools ([arXiv 2608.16907](https://arxiv.org/abs/2608.16907)) choosing the next programming problem for each student gave 0.15 standard deviations more in an exam than a fixed order. Beginners gained, and students with experience did not. |
| Old things come back at growing intervals | Spacing helps in mathematics: 0.28 standard deviations over 27 studies (Murray, Horner and Göbel, 2025; read in a summary only). |
| A quarter of the credit for an old reading when a later one went well | Measured on public answers from school mathematics: 0.28 of an answer about the thing itself. Math Academy gives such credit too, but withholds it very often in proof-based courses, and no study tests it for proofs. |
| No score, no streak, no time | Rulings R6 and R8 of the [vision](../../vision/vision.md). |

No study found here tested any of this with adults who learn mathematics by proofs. The nearest are school mathematics and first programming. What works for one reader has to be seen from that reader's answers.

## When an answer shows a mistake

A wrong answer can come from a rule that is wrong but looks right, such as $(ab)^n = a^nb^n$. For group theory [library/mistakes](../../../library/mistakes/README.md) names 22 such rules that come back, and the wrong answers in 93 drills that fit them. After such an answer the page names the rule and offers a question about just that. If this goes wrong too, it leads to the reading where the idea behind it is built up, and offers another question. A question that uses an idea the reader has not met is not offered.

Nothing is asked by itself: one presses a button or goes on. The answers count like all others. Which mistakes somebody makes is not kept or shown as a judgement; it can be worked out from the answers at any time.

The lists were made by Opus 5.6 from the marks of the drills, and nobody else has read them. That a wrong answer fits a rule does not show that somebody believes it. Whether a second question helps more than the explanation alone, only real readers can show.

## How the calculation goes

`web/lib/study/known.ts` keeps 1200 possible states of knowledge, each a set of readings one may have. A state is likely when each reading in it stands on what it needs, and when it reaches in each subject about as far as the reader said. Each answer makes some states likelier: somebody who has a reading is taken to answer an easy question about it rightly in 93 of 100 cases and a hard one in 78, and somebody who has not, as often as guessing allows. An old answer says less than a new one, so doubt comes back by itself. What you say yourself about one reading counts as three answers. The next question is the one after which, on average, least doubt is left about the edge.

What you knew before and what you learned here are kept apart. An answer given after the first one on a reading's own page tells how that reading went, and nothing about the pages around it. Until the evening of 25 December the engine took it as a sign that you had come far in the whole subject, and passed over pages you had never seen.

The proposal is the reading that is most probably on the edge, weighed by how much stands on it, by the inquiry begun last, and by the subjects worked on lately. If you named an aim or subjects to study now, it comes from there as long as anything is open there. It runs in the browser and nothing is sent.

A subject left at "Nothing yet" is taken at its word: most probably nothing of it is there. All answers count, however old. The browser keeps the last thousand in full and the older ones in brief: which question, how it went and when.

**Many of these numbers are guesses.** With each answer the page stores how probable a right answer seemed before. After a few hundred answers one can see whether 70% means 70%, and set them right. Which are measured and which are not is in [evidence.md](evidence.md).

**Deeper and across.** Most of the 109 steps are written by hand in [library/placement/steps](../../../library/placement/README.md), and the plan's arcs give the others. One is offered only when every reading it starts from is held with a probability of at least 0.75 and you have given a sign of having it: a right answer about it or about something that stands on it, or your word. It is never offered when it uses what you lack. Readings answered lately or on the way to your aim count more, and the day decides among equals, so that all have their turn. *I know this* and *Not this week* work here too. There is no search by similar text: measured on the plan, the ten nearest texts contain only 16% of its steps between subjects, and similar is not what a reader who wants to understand more needs. The numbers are guesses, as above.

## What comes next

1. **Use it.** The owner tries it, and says where a proposal or a question was foolish.
2. **Keep it in the account.** Done on 24 December 2026: for a reader who is signed in the answers are the same on all devices.
3. **Two questions with every new reading.** It is a rule for writers, and the page grows with the plan. One assessment crosses subjects.
4. **A day.** Done on 25 December 2026 as the session. The owner compares its two forms.
5. **Written proofs.** An answer that is only chosen shows little about proving. When the review of written answers is ready, a gap or an error that the reader accepts can already guide what to read. "No fault found" counts for nothing until the reviewer has been measured on answers with known faults.
6. **Set the numbers right** from real answers, as above. How hard each question is comes first: three to ten answers for each already help more than anything else we measured.

## What a reviewer should check

- Questions that come back are taken from the drills of a reading by their form and words alone (`drillsOf` in `web/lib/drills.ts`). Whether each of them stands alone has been checked by a pattern and by nobody.
- The 50 steps in `library/placement/steps/groups.yaml`: whether each `why` is true as it stands, and whether the target answers its question. An Opus 5.6 subagent, briefed by the writer, read a first version and found 12 sentences to correct and 15 steps that led nowhere new. The corrections and the nine steps that came in for those, have been read by the writer only. Nobody independent has read any of it.
- The 17 new questions in `library/drills/placement.yaml`, their explanations, and the theorems in `lean/Arche/Drills/Items/Placement{Laws,Quotients}.lean`. An Opus 5.6 subagent wrote the theorems and gave the questions a first read. A Codex review on GitHub (model not stated) read 16 of them and `library/placement/groups.yaml`; its one finding, an exercise that did not name its theorem, was answered with `every-subgroup-of-index-three`, which nobody independent has read.
- Whether each question in `library/placement/groups.yaml` asks for its reading, whether its words stand alone, and whether `needs` names all that it uses. The questions and these marks were chosen by Opus 5.6 alone, on 25 December 2026.
- The needs in the plan. They now decide what is proposed.
