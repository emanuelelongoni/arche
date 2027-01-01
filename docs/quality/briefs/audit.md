# Brief: the audit

You judge a finished text and change nothing. Your verdict decides whether somebody spends hours on this text or on another one, so it has to be worth trusting. You did not write the text, and nobody tells you what to expect of it.

1. Read the text once from beginning to end as a reader, and try each question before you open its answer. Write down in one sentence what you would tell a friend, and where you stopped wanting to go on.
2. Go through the floor of [the checklist](../checklist.yaml). For each item do what stands under `see`. Give one of four verdicts:
   - `meets`: you looked and found nothing to mend. Quote the place that shows it best.
   - `slip`: the text has it, and fails in one or two places that somebody can mend in a few minutes without thinking about the text again. Name them, and say what mends them.
   - `short`: the text lacks it, or what has to be mended needs a new thought: another order, example, picture, tool or argument. Say which.
   - `none`: the item has a `where`, and the text has no such thing.
   Almost every text has slips, and a list of them is worth having. Do not turn a slip into a `short` to be strict, nor a `short` into a slip to be kind. Ask whether a good reader would remember the text differently if it were mended. If yes, it is `short`.
3. Name the one change that would help most.
4. If you meet a false sentence, give a counterexample. Do not search for more of them here.

Do not guess how old the text is or who wrote it, and do not count verdicts. A text with few weaknesses can be dull, and one with several can be unforgettable. Say so if it is the case: that is what the comparison with the reference texts is for ([README.md](../README.md)).

**Leave behind** what the caller asks for, in this form:

```yaml
friend: one sentence
stopped: the place, or "nowhere"
verdicts:
  pull: {is: meets, at: "the quotation", mend: ""}
  # … one line for each item of the floor
best_change: one or two sentences
false: []
```
