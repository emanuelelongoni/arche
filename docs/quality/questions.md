# Questions, exercises, problems

*Version 4, 2 January 2027, Opus 5.6. Section 1 explains what the floor already asks. **No hints**, just below, is a decision of the owner and holds for every text. **Sections 2 and 3 are on trial in the three tests of [loops.md](loops.md) only**, until the owner has judged them on the pages of the tests. They do not bind any other text.*

**No hints.** Exercises do not need them, and problems never have them, least of all the hard ones (the owner, 2 January 2027, as a rule of thumb). So write no `+++ hint`, no "Hint:" in a question, and no first step on request. This also holds for the questions to be answered in writing inside a text.

- *If you raise a text that has hints, take them out.* Read each one first. What the question needs in order to be clear or solvable, such as a definition, a condition or a fact that the reader cannot know, goes into the question. What shows the way goes, or moves into the answer, where it can say how one comes to the idea.
- *Then solve the question anew without the hint.* If it cannot be done with what the page and the readings before it give, the question is wrong for this place: change it, or take another. Do not hide a hint in the wording instead.
- *An answer is no hint.* The good answer stays behind its fold, and a drill still explains after the reader has chosen.
- *If you think that one exercise really needs a hint*, leave it out all the same and say so in your report.

## 1. Which kind of question stands where

Ask first what should happen to the reader's answer.

| Use | if | and not if |
|---|---|---|
| `:::pause` | the very next lines need this step, and a good reader finds it in about two minutes without a pen | it asks for a whole proof, a number that one can only guess, or something that the next lines do not use |
| `:::pause yes` / `no` | the same, and the question is naturally a yes or a no | the word alone says nothing: then ask for the reason or the example |
| `::drills` | you can name one wrong belief, a program can check the answer, and the idea has just been explained | it asks again what stands a few lines above |
| `::live` | the reader can find out something by changing it, before the text says it | it shows again what was said |
| `:::write … line` | the reader commits to a guess that comes back later with `:::recall` | the guess never comes back |
| `:::write … short` / `proof` | the reader's own argument is the point, and it takes a pen | one word or one number would do |

**The test with closed folds.** Read the page once without opening any fold. Every definition, every main theorem and the reason why it is true must still be there. A fold may hold a calculation, or the reader's own version of a step. If it holds the only proof, move the proof or its idea into the open after the question.

There is no fixed number of pauses. But never two in a row, and each must change what the next paragraph can say.

Keep the names of all `:::write` blocks.

## 2. What stands at the end

The heading stays `## Problems`, because the site looks for it. Under it stand four to six exercises. Each has a job of its own, and the solver has to decide more from the first to the last:

1. **Again, with one thing changed.** The method is clear, the case is new.
2. **Does it apply?** The reader has to see whether the theorem can be used, and it may be that it cannot.
3. **With something older.** It needs an earlier reading too, and the text does not say which. Skip this only if nothing comes before.
4. **The idea, moved.** The proof has to be adapted, and the theorem alone is not enough.
5. **On your own.** The last one says only what is wanted. The question names no method, and it is not cut into (a), (b), (c) that give the route away.

Fewer good ones are better than a job filled with a weak one. Say in the report which job is missing and why. Keep the exercises that are there, and put them into this order.

**What makes an exercise harder** is what the question leaves open, and not how much help is taken away. On 1 January 2027, 1,466 of the 1,486 written questions at the end of our readings had a hint, and nearly two thirds of our problems there were cut into parts. So the reader seldom had to begin alone.

**Solutions show the choice.** The good answer to the last exercise begins with how one could come to the idea, and what one would try first in vain. Then comes the proof.

## 3. Hard problems: collect, do not write

Nobody writes hard problems in this run. They get pages of their own later, and are attached to a reading by a file. So no reading has to be changed for them, and no place has to be kept free.

But nobody knows a reading better than the session that has just raised it. After the check it writes zero to three candidates into `library/problems/candidates/<id of the reading>.yaml`. Nothing found is a good answer, and then there is no file.

```yaml
reading: dev.nt.squares.circle.three-hundred-and-sixteen
candidates:
- title: Exactly 2027
  asks: Is there a circle on squared paper with exactly 2027 crossings inside it? And for which other numbers is there one?
  decisions:            # what the solver has to think of without being told; at least two
  - give up crossings as centres, although every picture so far had one
  - ask when two crossings are equally far away, and look for a centre where this never happens
  solution: >-
    Take the centre (√2, 1/3). If (a, b) and (c, d) are equally far from it, then a = c, since √2 is irrational,
    and then b = d, since b + d = 2/3 is impossible. So the crossings can be counted one by one as the circle grows,
    and every number occurs.
  needs: [dev.nt.squares.circle.three-hundred-and-sixteen]
  uses_subjects: [numbers]
  for: reading          # reading, path, or assessment
  origin: a question of Steinhaus, in our words     # or "ours". Never copy the words of a book or a competition.
  by: Opus 5.6
```

**Nobody has checked a candidate.** It is a note and not a text, no page shows it, and the check of the reading does not look at it. Whoever later writes the problem derives the solution anew, and another session reads it before it goes anywhere.

**When is it hard?** A student who has mastered the reading does not see in ten minutes how to begin, and still needs nothing that they do not have. Long calculations, heavy notation and obscure facts do not make a problem hard. Ask of each `decision` whether the question gives it away.
