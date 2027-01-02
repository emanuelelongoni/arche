# Exercises, problems and papers

Written by Opus 5.6 on 1 January 2027, after questions from the owner. On the same evening the owner chose to **build it on one path, sums of squares, and nothing else yet**. This is done, as a draft, and nothing is online. Whether the design holds, and everything else on this page, is not decided.

What was built: new exercises at the end of eight readings, five hard problems with pages of their own, ten first moves, six review questions and a paper of 90 minutes, in [library/problems](../../../library/problems/README.md), with the pages `/practice/sums-squares` and `/practice/sums-squares/paper`. The ninth reading, on gaps, is being rewritten elsewhere; its exercises wait in [examples.yaml](examples.yaml). Fresh Opus 5.6 subagents solved everything before they saw the answers, another one read the corrections, and its own six findings are worked in but not read again. There is no Lean certificate and no review by Astra.

To try: make `prototype/index.html` with [build.mjs](prototype/build.mjs) and open it in a browser. It holds the whole path, made from the library; only the site has the handwriting, the reviews and the links between the pages. [check.py](check.py) works out the numbers of the first examples again.

## The proposal in short

1. **An exercise belongs to a reading. A problem belongs to itself.** A reading ends with four to six exercises that get harder, while the help gets less. A real problem has a page of its own, and readings point to it.
2. **Nobody tells you how to begin.** This is what makes a problem, and it is the only thing the reader is told about its difficulty.
3. **Between the two stands the first move:** ten questions from a whole path, mixed, and for each one the reader says only what they would try first.
4. **Papers of 30, 90 and 180 minutes** show what a reader can do alone, some time later, with nothing named. They give no score. They name the readings worth another visit.
5. **Begin with one path**, sums of squares, and watch real people work on it before any large run.

## What we have

Counted on 1 January on the working branch.

| | |
|---|---|
| Problems in the library | 5,969, each with a page; 26 have no solution |
| Problems that some reading shows | 767 |
| Problems cut into (a), (b), (c) | 47 per cent; 64 per cent of those that readings show |
| Problems of the highest level, 4 | 211, all in group theory and techniques; 1,539 have no level |
| Problems whose text does not name the idea | 666, where this is recorded |
| Questions at the end of a reading | mostly two or three, and nearly every written one has a hint |
| What a reader learns about the difficulty | nothing |

I read 82 problems. Most are good exercises. Few are hard, because the question usually gives away the first step, and the parts (a), (b), (c) give away the rest. Some hard ones are hidden: `x.grp.free.tietze.17` asks whether two finitely presented groups with equally many homomorphisms to every finite group are isomorphic, and it stands under a heading where nobody looks for it.

So we have many exercises, few hard problems, and no place where a reader works without help.

## When is a problem hard?

A problem is hard for a reader who has mastered the readings before it, and not because something was left out. The test:

- This reader has everything the solution needs.
- After ten minutes they do not yet see how to begin.
- The solution asks for at least two decisions that the question does not suggest.
- The question is not cut into steps.

That a language model solves it says nothing about this. Only the time and the first attempts of people do. Until we have them, each size is a guess, and the page says so.

Long calculations, heavy notation and missing theory make a question laborious. They do not make it a problem.

## A reading

The exercises have five jobs, in this order. A reading uses four to six exercises, and a job that does not fit is left out.

| | Job | Help |
|---|---|---|
| 1 | Again, with one thing changed | a hint |
| 2 | Does it apply? | a hint |
| 3 | With something older | a question |
| 4 | The idea, moved to another place | one sentence |
| 5 | On your own | a general question, and an answer that also says how one could find it |

After the last one comes one line with a problem, if one fits: its title, its question, and no promise about its difficulty. This link lives in a file of the problem, which names the readings it follows. So problems can come later and no reading has to be edited.

This ladder is on trial in the first tests of the large run, by [docs/quality](../../quality/README.md). The run over all readings waits for the owner's word on it.

## The page of a problem

- **At first only the question**, with a place to work. What the reader writes stays for days.
- **Help in steps, each opened by the reader:** a question back, a smaller question, the idea, the solution. Before the first step the reader says in one sentence what they tried. They can also just open it: a locked door teaches nothing. Something to try things out on comes with the first help, because it can show what may be varied.
- **After the solution:** how one could have found it, a further question, other solutions, and only now our guess of its size: minutes, an evening, days.
- **On the desk:** the problems you carry, so that coming back is normal. A solved problem comes back once, a month later, as a question about its idea and not as a repetition.

Showing the size only afterwards has a price: nobody can choose a problem that fits their evening. A filter in the list of problems can give it to those who ask.

## A path

1. **First moves.** Ten questions from the whole path, in mixed order, with no heading that gives the tool away. Fifteen to twenty minutes.
2. **Review problems.** Six to ten, also mixed. Whoever has worked through the path should solve most of them.
3. **Challenge problems.** Three to five. Nobody is expected to solve them all, and the page says so.
4. **Open assignments**, which our long inquiries have already.

*Review* and *challenge* follow The Art of Problem Solving; the first moves are ours.

The help fades along the path too. Early readings may name the tool. In the last third, exercises 4 and 5 do not, and the challenge problems never do.

## A paper

| | When | What |
|---|---|---|
| 30 minutes | after a stretch of a path | four short questions and one longer |
| 90 minutes | after a path | part one for everybody, part two: choose two of three |
| 180 minutes | after a subject | the same, larger; or one long problem that leads to a theorem |

- It is offered a week or more after the last reading, with some older material in it. A paper on the same evening measures the evening.
- Each question is new to the reader. A question that was in a paper is spent: it becomes an ordinary problem afterwards, and a second paper needs new ones.
- In part two a whole solution counts for more than several beginnings.
- The clock is soft. It can be hidden, and when the time is over the reader goes on in a second field. So one sees both: what came in time, and what comes at all.
- Afterwards the reader compares with an answer and says: whole, nearly, begun, not tried. The page names the readings worth another visit. There is no score, because we do not know yet what one would mean.
- The AI review may comment afterwards, never during the paper, and only when it is ready for everybody.
- Anybody may take a paper without the clock.

Our repository is public, so whoever looks finds the questions. The papers are for the reader, and no certificate can rest on them.

## Why I believe this

What I opened and read:

- [The preface of *Calculus*](https://www.exodusbooks.com/samples/aops/66786sample.pdf) by The Art of Problem Solving. Review problems test the chapter, and the reader should manage most or all. Of the challenge problems some are "very, very hard". The hints stand at the back in mixed order, so that one does not see the next one by accident.
- [The schedules of the Cambridge Mathematical Tripos](https://www.maths.cam.ac.uk/undergrad/course/schedules.pdf). Section I is for every conscientious student. Section II is harder, and the marking favours whole answers.
- [Evan Chen on his scale of difficulty](https://web.evanchen.cc/upload/MOHS-hardness.pdf) for olympiad problems. He warns that ratings can hinder the student, and advises not to look before one is done. Hence the size after the solution.
- [Knuth's ratings](https://www.informit.com/articles/article.aspx?p=3150366&seqNum=2), which measure time, from a minute to a research problem.
- [A trial of mixed practice](https://gwern.net/doc/psychology/spaced-repetition/2019-rohrer.pdf) with 54 classes. A month later the mixed group had 61 per cent, the other 38. Mixed practice took more time. It was school mathematics, and whether the gain is as large in ours is not known.
- [A study of hints](https://www.cs.cmu.edu/afs/cs.cmu.edu/Web/People/bmclaren/pubs/AnEtAl-RevisitingTheHintButton-LAK2026.pdf) with 999 pupils. Asking for hints too early went with smaller gains. This is a connection and not proof of a cause.
- [Slides by Alan Schoenfeld](https://cwsei.ubc.ca/sites/default/files/cwsei/outcomes/events/Schoenfeld_talk_Apr-10.pdf). He asks students what they are doing, why, and how it helps. Hence the sentence before the first help.

What I know only from abstracts or search results, so take it as a direction: trying a problem before the theory helps older students on average; worked examples help beginners and hinder the advanced; tests help memory; time limits lower accuracy.

What no source told me: how many problems a reader needs, whether the first moves work, and whether one sentence before the help is a good threshold or an annoyance. I have not read Pólya, or anything by or about Moore, for this page.

## Where the problems come from

1. **Ours first.** Look through the 211 of level 4 and the 666 that do not name their idea, take those that pass the test above, and give them a clean question without parts.
2. **From the raising of older readings.** Whoever raises a reading knows it best, and may note candidates in `library/problems/candidates/<reading>.yaml`, without writing them out. The first candidate has become [a problem](../../../library/problems/x.nt.counting-squares.exactly-2027.yaml).
3. **New ones**, and classical ones in our own words with their source. No text of a contest or a book is copied.

Whoever writes a problem does not check it. A second session solves it before it sees the solution, notes where it began and what it tried, and looks for a shorter way.

## The first step

One path, sums of squares, complete: exercises at the end of its readings, three to five problems with pages, ten first moves, six review problems, one paper of 90 minutes. Then the owner and a few readers work on it with a clock beside them. Three things decide whether we go on:

- Do people take longer to begin on the problems than on the last exercises?
- Do they come back to a problem on another day?
- Does the paper name readings that they agree they should visit again?

Only after this a batch of some ten paths, and then the rest.

## What the owner decides

1. Does the first step begin as described, on sums of squares? *Yes (1 January 2027).*
2. Is the size of a problem shown only after the solution?
3. Is it right that a paper gives no score?
4. Are *exercise*, *problem*, *challenge*, *first move* and *paper* the right names?

## What else belongs here

Asked for by the owner as an open question. None of it has to wait for the large run, and none of it has to come before it.

- **Writing proofs.** Nearly all our questions ask for the idea. Once in a path the reader should write one proof to the end, compare it with a good one, and write it again.
- **Posing questions.** After a theorem: change one hypothesis and ask something yourself. Strong mathematicians do this all the time, and few books train it.
- **Wrong solutions.** A plausible proof with one real gap. The page of false claims shows short ones; a path could end with a hard one.
- **Several solutions.** For a few problems, two or three that differ in their idea, side by side, and the question what each explains.
- **Working together.** A problem that stays open for a week, and for which solutions are shown only afterwards.
