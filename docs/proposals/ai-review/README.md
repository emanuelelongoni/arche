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
| Cost and time | From the usage that each reply reports. |

A program counts what it can: no objection to a faulty answer is a miss, and an objection to the passage we quote is a find. Every other objection to a faulty answer is listed for a person to read, since it may name our fault in other words, or a fault we did not see.

Each answer is reviewed three times, or twice in a comparison, since one run of a model is not a result. The runs are reported one by one and never added up.

## Running it

In `web/`, after `npm ci`:

```sh
node scripts/eval-review.mjs                        # sends nothing: shows a request and what the whole would cost
node scripts/eval-review.mjs --go --set cases       # Claude Sonnet 5.6 as on the site, three runs, stops at $5
node scripts/eval-review.mjs --compare --go         # eight ways of asking, two runs each, stops at $30
```

It uses the key in `ANTHROPIC_API_KEY`, or the sign-in of `ant auth login`. Run it on your own computer and not in a cloud session, where every session of the environment could read the key. The report is written to `web/.evals/`, which git ignores. Only Claude's models are connected so far.

## The first run, 25 December 2026

Claude Sonnet 5.6, effort medium, on `cases.yaml`, three runs, 0.63 dollars. In each run it objected to all 21 faulty answers and to none of the 10 sound ones. Opus 5.6, which wrote the set, read all 83 remarks:

- Two false or invalid sentences were called a gap in every run: that C₂ is a group of order 4, and that different cosets are disjoint because they are different.
- One remark suggested a case to try in which the wrong formula happens to hold.

This says little about the site. Those exercises have rubrics that name the likely mistakes, and of the more than 600 exercises on the site seven have one. The reviewer is not given the text before an exercise either, although questions use its words, such as "the halving distance" or "you may use *Nest*". So two changes are to be measured before they go online:

- `--context` sends the text before the exercise.
- `--next` uses other rules: a false sentence is always an error, special cases and unused assumptions are looked for, what was read before may be used, a guess needs no proof, and an example has to be worked out before it is given.

`--compare` tries each alone and both together on the harder answers, both on the easier ones, and both with more effort, with Claude Haiku 5.5 and with Claude Opus 5.6.

## What such a set can and cannot show

With 21 faulty answers and none missed, the true rate may still be as high as 16% (95% interval), and with 43 as high as 8%. To say "under 4%" takes about a hundred, none missed ([judging proofs](../../research/judging-proofs.md), Route E). So this set can rule a model out, and it can compare two that differ widely. It cannot certify one.

All faults but one were invented, by a model of the same family as the reviewer. Once the rules have been changed because of what these answers showed, the same answers no longer measure them, and new ones are needed. The next answers should come from real study: the owner's own, with their faults, when the owner agrees to have them in this public repository.
