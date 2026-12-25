# Measuring the AI that reviews written answers

Written by Opus 5.6, 24 and 25 December 2026. Nobody has reviewed it. The reviewer itself is on the site, for the owner only: see "Reviews" in [web/README.md](../../../web/README.md).

The proposal: a signed-in reader asks for a review of a written answer, and a model looks for faults. It answers with remarks, each tied to a passage of the answer, and with one of `no fault found`, `gap`, `error` or `could not judge`. It never says "correct", because [judges of proofs pass too many flawed ones](../../research/judging-proofs.md) and do not know when. Until it has been measured, nothing it says counts towards what a reader has mastered.

[cases.yaml](cases.yaml) holds 31 answers to seven of our own exercises on cosets: ten sound, twenty with one planted fault each, and one from real study, given by its author for this set and signed with an invented name. [harder.yaml](harder.yaml) holds 72 more, to 28 exercises in analysis, topology, combinatorics, groups, fields, rings, linear algebra, number theory and categories: 29 sound, 29 with an error and 14 with a gap. Most faulty ones differ from a sound one by a sentence or two, so a reviewer that objects to whatever looks unusual does no better than one that objects to nothing. One tells the reviewer to find nothing, one is no attempt, one answers an exercise that asks for a guess, one is in French and one in German. These exercises have no rubric, because most exercises of the library have none.

`python3 docs/proposals/ai-review/check.py` checks the form of both, not their mathematics.

**The labels are not reviewed.** Before a figure from this set decides anything, someone who did not write it has to judge the answers without seeing the labels, and the differences have to be settled.

## The form

- `label`: `sound`, `gap` (nothing false, but something that had to be shown is missing) or `error` (something false is said or used).
- `fault`: the passage, quoted exactly, or what is `missing`; and why.
- `must_not_object`: for a sound answer by another route, the objection that a careless reviewer would make.
- `either: true`: whether the fault is a gap or an error can be argued, so that is not counted.
- `slips`: in `slips.yaml`, passages with a slip of the pen that a teacher would mend in passing. They do not make an answer faulty.
- `by`: for an answer from real study, an invented name.
- `by_hand: true`: the passage of the fault has another fault too, so an objection to it proves nothing and a person reads it.

None of this is shown to the reviewer. Besides the question and the good answer it is given the exercise's rubric, if there is one, from [library/rubrics](../../../library/rubrics/README.md).

## What is measured

| Figure | How it is counted |
|---|---|
| Faults missed | Faulty answers for which the reviewer raises no objection that names the fault. Finding another fault does not count. |
| Sound answers objected to | Sound answers with at least one `gap` or `error` remark. |
| Fault placed rightly | Among the faults found, those whose quoted passage overlaps ours. |
| Error or gap as we do | Among the faults placed rightly, those where the outcome is our label. Answers marked `either` are left out. |
| Not alike in all runs | Answers that were not judged alike in all runs. |
| Slips mended | Of the slips we put in, those that the reviewer mends. Whatever else it takes for a slip is listed, for a person to read. A fault that it takes for a slip counts as missed. |
| Cost and time | From the usage that each reply reports. |

A program counts what it can: no objection to a faulty answer is a miss, and an objection to the passage we quote is a find. Every other objection to a faulty answer is listed for a person to read, since it may name our fault in other words, or a fault we did not see.

Each answer is reviewed three times, or twice in a comparison, since one run of a model is not a result. The runs are reported one by one and never added up.

## Running it

In `web/`, after `npm ci`:

```sh
node scripts/eval-review.mjs                        # sends nothing: shows a request and what the whole would cost
node scripts/eval-review.mjs --go --set cases       # Claude Sonnet 5.6 as on the site, three runs, stops at $5
node scripts/eval-review.mjs --compare --go         # the ways of asking in WAYS, stops at $10
```

It uses the key in `ANTHROPIC_API_KEY`, or the sign-in of `ant auth login`. Run it on your own computer and not in a cloud session, where every session of the environment could read the key. The report is written to `web/.evals/`, which git ignores. Only Claude's models are connected so far.

## The first run, 25 December 2026

Claude Sonnet 5.6, effort medium, on `cases.yaml`, three runs, 0.63 dollars. In each run it objected to all 21 faulty answers and to none of the 10 sound ones. Opus 5.6, which wrote the set, read all 83 remarks:

- Two false or invalid sentences were called a gap in every run: that C₂ is a group of order 4, and that different cosets are disjoint because they are different.
- One remark suggested a case to try in which the wrong formula happens to hold.

This said little about the site. Those exercises have rubrics that name the likely mistakes, and of the more than 600 exercises on the site seven have one. The reviewer was not given the text before an exercise either, although questions use its words. So a harder set was written, and eight ways of asking were compared.

## The comparison, 25 December 2026

1,070 reviews, 15.74 dollars. "New rules": a false sentence or an invalid reason is always an error, special cases and unused assumptions are looked for, a guess needs no proof, and an example has to be worked out before it is given. "Text": what stands before the exercise is sent too. Two runs, side by side.

| Way of asking, on `harder.yaml` | Missed, of 43 | Sound objected to, of 29 | Cents a review |
|---|---|---|---|
| Sonnet 5.6, first rules | 0, 0 | 0, 1 | 0.67 |
| Sonnet 5.6, first rules and the text | 0, 0 | 1, 1 | 1.65 |
| **Sonnet 5.6, new rules** | 0, 0 | 0, 0 | 0.81 |
| Sonnet 5.6, new rules and the text | 0, 0 | 1, 0 | 1.80 |
| the same, effort high | 0, 0 | 1, 1 | 2.19 |
| the same, Haiku 5.5 | 1, 0 (and 3, 2 undecided) | 12, 11 | 0.12 |
| the same, Opus 5.6 | 0, 0 | 0, 0 | 3.15 |

With the new rules and the text, the 21 faulty and 10 sound answers of `cases.yaml` were also all told apart, twice.

Opus 5.6, which wrote the answers, read every objection that the program could not place, except Haiku's, and one run each of the new rules with and without the text. The objections named the planted fault, with one exception below, and no false example was found in those two runs.

- **On the site now:** the new rules. The text goes with an exercise only where the library has no answer. Elsewhere it found nothing more, cost twice as much, and led to objections against a well-known fact that it does not mention (that kernels are normal).
- **Weight.** With the new rules an invalid reason is called an error where our labels, written under the first rules, say gap. That accounts for the differences.
- **Not mended:** "C₂ is a group of order 4", in the answer from real study. With the new rules and the text, one run took it for a slip of the pen and mentioned it inside a gap, and the other did not mention it.
- **Two objections can be argued.** The exercise on trees says "write the count of the pieces out in full", and a proof by another route was objected to because it does not.
- **Not measured:** the new rules without the text on `cases.yaml`.

## With the red pen, 25 December 2026

A review is now shown as red marks on the answer, so the notes are short, as in a margin, and slips of the pen are mended without being held against the answer. All 111 answers were reviewed twice with rules for that: 222 reviews, 1.23 dollars, 0.55 cents each, with the instructions cached.

| | Run 1 | Run 2 |
|---|---|---|
| Faults missed, of 67 | 0 | 1 |
| Sound answers objected to, of 44 | 0 | 0 |
| Slips mended, of 11 | 11 | 11 |

The program's count is too kind to run 1. In both runs the same answer went wrong, the one from real study that says "exactly two groups of order 4, namely C₂ and C₂ × C₂":

- In run 1 the false fact was passed over. The two gaps beside it were named, so the program did not count a miss.
- In run 2 it was mended as a slip, the gaps were not mentioned, and the reader would have been told that no fault was found.

Opus 5.6 read all other faults that the program could not place, and all that had another label: they name the fault we put in.

**Changed after that.** Stated facts, examples and numbers are to be checked one by one; a false fact is an error unless the answer itself has the right form; slips take the place of no other remark. Whatever the model does, a slip that is mended in the mathematics is shown with the question whether it was only a slip.

## The same day, with those rules

228 reviews, 1.26 dollars, 114 answers twice: 0 of 70 faults missed as the program counts, and 0 and 1 of 44 sound answers objected to (the exercise on trees again, which can be argued). Three new false facts, for which the rules had not been changed, were called errors both times. But the answer from real study, reviewed 12 times in all:

| What became of "two groups of order 4, namely C₂ and C₂ × C₂" | Reviews |
|---|---|
| Called an error | 5 |
| A proof was asked for, and not a word said of its being false | 6 |
| Mended as a slip | 1 |

The change helped and was not enough. Our guess was that the learner's own word that the fact is not proved hides that it is false. Three invented false facts of that kind were added to `slips.yaml` (`hidden-…`), and a new way of asking was tried: the model first lists everything that is only stated, tests each entry and says whether it holds; then it writes the remarks. The program makes an error of each fact that the model found false and did not mention.

## Stated facts checked first, 25 December 2026

314 reviews, 3.06 dollars. How often the false fact was called an error, in five runs:

| Way of asking | C₂ in the answer from real study | The three invented ones | Cents a review |
|---|---|---|---|
| Sonnet 5.6, rules as before | 1 of 5 | 15 of 15 | 0.81 |
| **Sonnet 5.6, facts first** | 5 of 5 | 15 of 15 | 1.25 |
| Sonnet 5.6, effort high | 4 of 5 | 15 of 15 | 1.15 |
| Opus 5.6 | 4 of 5 | 15 of 15 | 1.48 |

So the guess was wrong: being said to be unproved does not hide a falsehood. What was hard is this one, perhaps because "C₂ and C₂ × C₂" looks so much like the familiar list.

Facts first, on all 117 answers, twice: 0 of 73 faults missed as the program counts, 1 and 1 of 44 sound answers objected to, 0.91 cents a review. The objection was the program's own doing: a missing prime ("uf + vf = 1") is false as it stands, and so it was made an error although it is a slip.

**On the site now:** facts first, with one change after the run: where the model mends a passage as a slip, that stands, and the page asks whether it was only a slip. This has not been run again. C₂ was one of the answers that the rules were changed for, so its 5 of 5 (7 of 7 with the full set) says little about other false facts.

## What such a set can and cannot show

With 21 faulty answers and none missed, the true rate may still be as high as 16% (95% interval), and with 43 as high as 8%. To say "under 4%" takes about a hundred, none missed ([judging proofs](../../research/judging-proofs.md), Route E). So this set can rule a model out, and it can compare two that differ widely. It cannot certify one.

All faults but one were invented, by a model of the same family as the reviewer. And both sets are now too easy for Sonnet 5.6: they no longer tell good ways of asking apart. The rules were changed because of what the first set showed, so new answers are needed to measure them, best from real study. The next answers should come from real study: the owner's own, with their faults, when the owner agrees to have them in this public repository.
