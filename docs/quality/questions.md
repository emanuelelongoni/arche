# Questions, exercises, problems

*Version 6, 2 January 2027, Opus 5.6. Two things on this page are decisions of the owner of that day: **no hints**, and that **whoever makes a text also picks or makes its exercises and problems**. The five jobs and the form of a candidate are our proposal, which the tests of [loops.md](loops.md) try out.*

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
3. **With something older.** It needs an earlier reading too, and the text does not say which. Take it from the readings that `python3 tools/quality.py place <id>` lists as read by everyone: many paths cross a page, and only these lie on all of them. Skip this only if nothing comes before.
4. **The idea, moved.** The proof has to be adapted, and the theorem alone is not enough.
5. **On your own.** The last one says only what is wanted. The question names no method, and it is not cut into (a), (b), (c) that give the route away.

Fewer good ones are better than a job filled with a weak one. Say in the report which job is missing and why. Begin with what exists: keep the good exercises that are there and put them into this order. Then look through the problems of the cluster (`grep -l 'kind: problem' library/atoms/<cluster>/x.*.yaml`, and `tools/show_atom.py`). Make a new one only where nothing fits. Show an atom that fits as it is with `::problem`; do not change it.

**What makes an exercise harder** is what the question leaves open, and not how much help is taken away. On 1 January 2027, 1,466 of the 1,486 written questions at the end of our readings had a hint, and nearly two thirds of our problems there were cut into parts. So the reader seldom had to begin alone.

**Solutions show the choice.** The good answer to the last exercise begins with how one could come to the idea, and what one would try first in vain. Then comes the proof.

## 3. A hard problem: pick one, or make one

For each text look for **one problem** that is worth an evening or several days. Picking comes first. The library holds nearly 6,000 problems, and some hard ones stand where nobody looks for them. Two are enough, and none is a good answer if you have looked: a problem that is only long is worse.

It will get a page of its own, and a file will attach it to the reading. So no place has to be kept free in the text. The form of these pages is being made in pull request 3838. Until it is merged, write what you found into `library/problems/candidates/<id of the reading>.yaml`, in the form below. A problem that exists is named with `pick`, and with a cleaner question if it needs one. One that you made is written out with its whole solution. **A candidate has no hints.** The claims of its solution stay in this file and do not go into `mathematics.yaml`, unless the text uses them.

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
  found: How one could come to the solution, and what one would try first in vain.
  next:                 # a further question, for those who have solved it
    ask: …
    answer: …
  by: Opus 5.6
- pick: x.grp.free.tietze.17     # another example: a problem that the library has
  why: The question does not name the idea, and the reading gives all that it needs.
```

**Somebody else solves it first.** The one who checks the text gets the question without the solution, works on it, and then says where they began, what they tried in vain, and whether the question gives a decision away. A language model that solves it says nothing about how hard it is for a student. Until students have tried it, the size is a guess.

**When is it hard?** A student who has mastered the reading does not see in ten minutes how to begin, and still needs nothing that they do not have. Long calculations, heavy notation and obscure facts do not make a problem hard. Ask of each `decision` whether the question gives it away.
