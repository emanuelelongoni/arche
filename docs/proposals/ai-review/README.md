# Measuring the AI that reviews written answers

Written by Opus 5.6, 24 December 2026. Nobody has reviewed it. No model has been run on the whole of it. The reviewer itself is on the site, for the owner only: see "Reviews" in [web/README.md](../../../web/README.md).

The proposal: a signed-in reader asks for a review of a written answer, and a model looks for faults. It answers with remarks, each tied to a passage of the answer, and with one of `no fault found`, `gap`, `error` or `could not judge`. It never says "correct", because [judges of proofs pass too many flawed ones](../../research/judging-proofs.md) and do not know when. Until it has been measured, nothing it says counts towards what a reader has mastered.

[cases.yaml](cases.yaml) holds 31 answers to seven of our own exercises on cosets: ten sound, twenty with one planted fault each, and one from real study, given by its author for this set and signed with an invented name. `python3 docs/proposals/ai-review/check.py` checks its form, not its mathematics.

**The labels are not reviewed.** Before a figure from this set decides anything, someone who did not write it has to judge the 31 answers without seeing the labels, and the differences have to be settled.

## The form

- `label`: `sound`, `gap` (nothing false, but something that had to be shown is missing) or `error` (something false is said or used).
- `fault`: the passage, quoted exactly, or what is `missing`; and why.
- `must_not_object`: for a sound answer by another route, the objection that a careless reviewer would make.
- `by`: for an answer from real study, an invented name.
- `by_hand: true`: the passage of the fault has another fault too, so an objection to it proves nothing and a person reads it.

None of this is shown to the reviewer. Besides the question and the good answer it is given the exercise's rubric, from [library/rubrics](../../../library/rubrics/README.md).

## What is measured

| Figure | How it is counted |
|---|---|
| Faults missed | Faulty answers for which the reviewer raises no objection that names the fault. Finding another fault does not count. |
| Sound answers objected to | Sound answers with at least one `gap` or `error` remark. |
| Fault placed rightly | Among the faults found, those whose quoted passage overlaps ours. |
| Cost and time | From the usage that each reply reports. |

A program counts what it can: no objection to a faulty answer is a miss, and an objection to the passage we quote is a find. Every other objection to a faulty answer is listed for a person to read, since it may name our fault in other words, or a fault we did not see.

Each answer is reviewed three times, since one run of a model is not a result. The runs are reported one by one and never added up.

## Running it

In `web/`, after `npm ci`:

```sh
node scripts/eval-review.mjs                 # sends nothing: shows a request and what the whole would cost
node scripts/eval-review.mjs --go            # Claude Sonnet 5.6, three runs, stops at $5
node scripts/eval-review.mjs --go --repair   # the same, asked to repair the proof first
node scripts/eval-review.mjs --go --model claude-haiku-5-5
```

It uses the key in `ANTHROPIC_API_KEY`, or the sign-in of `ant auth login`. Run it on your own computer and not in a cloud session, where every session of the environment could read the key. The report is written to `web/.evals/`, which git ignores. Only Claude's models are connected so far.

## What thirty-one answers can and cannot show

With twenty-one faulty answers and none missed, the true rate may still be as high as 16% (95% interval). To say "under 4%" takes about a hundred, none missed ([judging proofs](../../research/judging-proofs.md), Route E). So this set can rule a model out, and it can compare two that differ widely. It cannot certify one.

It also covers one subject, and all its faults but one were invented. The next answers should come from real study: the owner's own, with their faults, when the owner agrees to have them in this public repository.
