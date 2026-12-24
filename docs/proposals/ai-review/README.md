# Measuring the AI that reviews written answers

Written by Opus 5.6, 24 December 2026. Nobody has reviewed it, and the owner has not yet said anything about it. No model has been run on it.

The proposal: a signed-in reader asks for a review of a written answer, and a model looks for faults. It answers with remarks, each tied to a passage of the answer, and with one of `no fault found`, `gap`, `error` or `could not judge`. It never says "correct", because [judges of proofs pass too many flawed ones](../../research/judging-proofs.md) and do not know when. Until it has been measured, nothing it says counts towards what a reader has mastered.

[cases.yaml](cases.yaml) holds 30 answers to seven of our own exercises on cosets: ten sound and twenty with one planted fault each. `python3 docs/proposals/ai-review/check.py` checks its form, not its mathematics.

**The labels are not reviewed.** Before a figure from this set decides anything, someone who did not write it has to judge the 30 answers without seeing the labels, and the differences have to be settled.

## The form

- `must`: what any correct answer has to establish, by whatever route. Never the steps of the library's own proof.
- `may_use`: what may be cited without proof at this point of the library.
- `mistakes`: wrong turns that are likely here.
- `label`: `sound`, `gap` (nothing false, but something that had to be shown is missing) or `error` (something false is said or used).
- `fault`: the passage, quoted exactly, or what is `missing`; and why.
- `must_not_object`: for a sound answer by another route, the objection that a careless reviewer would make.
- `standard: true`: the label depends on how much may be cited, which the owner has to rule.

The first three are what the reviewer is given with an exercise, besides the question and the model answer that the library has already. The rest is never shown to it.

## What is measured

| Figure | How it is counted |
|---|---|
| Faults missed | Faulty answers for which the reviewer raises no objection that names the fault. Finding another fault does not count. |
| Sound answers objected to | Sound answers with at least one `gap` or `error` remark. |
| Fault placed rightly | Among the faults found, those whose quoted passage overlaps ours. |
| Cost and time | From the usage that each reply reports. |

Whether an objection names our fault is judged by a second model from the label and then read by a person, for every case where the two reviewers under comparison differ. An objection to a faulty answer that is not the planted fault may be right too, so those are read by hand.

Each answer is run three times, since one run of a model is not a result.

## What thirty answers can and cannot show

With twenty faulty answers and none missed, the true rate may still be as high as 17% (95% interval). To say "under 4%" takes about a hundred, none missed ([judging proofs](../../research/judging-proofs.md), Route E). So this set can rule a model out, and it can compare two that differ widely. It cannot certify one.

It also covers one subject, and its faults were invented. The next answers should come from real study: the owner's own, with their faults, when the owner agrees to have them in this public repository.
