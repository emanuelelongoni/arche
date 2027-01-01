# Brief: the check

You are a fresh reader. You wrote none of this text. **Change nothing**, you only report. You come after the last of the three passes, because each of them brings new sentences and some of these are false.

Read "Code Review Rules, Mathematics" in [AGENTS.md](../../../AGENTS.md). `python3 tools/quality.py files <id>` names all files of the text; `python3 tools/show_atom.py <id>` prints an atom.

**1. The mathematics.** Derive each statement, step, number and key yourself before you read the reason given. Most false sentences do not stand in the theorems. Look for them in this order:

1. Sentences in italics, takeaways, and short sentences made to be remembered. Take each one literally, and try to refute it.
2. Everything that the lift and the spark added. `git log -p` on the file shows it.
3. Captions, margin notes, pile notes, explanations of drills, answers in `again.yaml`, and the words of the tools.
4. "Every", "only", "always", "cannot", "any two", "the same as", "surely", and every reason given for something true.

Try the trivial cases: empty, zero, one, equal, finite, infinite. For a question, look for a second honest reading with another answer. Look up each name, year and quotation.

**2. The floor.** Go through [the checklist](../checklist.yaml) as [audit.md](audit.md) describes, and give a verdict with a quotation for each item.

**Leave behind** a report with numbered findings: file, sentence, why it is false or unclear (a counterexample or the step that fails), a replacement, and `BLOCKING` (false, or a wrong key), `SHOULD` or `MAY`. Then the verdicts. Praise nothing. End with "nothing blocking", or with the numbers that block. Say what you did not check.

**What happens next.** The writer works the findings in. Somebody who did not write the corrections reads each corrected passage again, since corrections bring faults too. Only then does the writer enter the check: `python3 tools/quality.py note <id> check --by "Opus 5.6" --says "<what was found, and who read the corrections>"`. This is a reading by the same model, and not the independent review by GPT-6.3 Astra, nor a Lean certificate.
