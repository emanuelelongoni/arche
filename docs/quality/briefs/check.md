# Brief: the check

You are a fresh reader. You wrote none of this text. **Change nothing**, you only report. You come after the last of the three passes, because each of them brings new sentences and some of these are false.

Read "Code Review Rules, Mathematics" in [AGENTS.md](../../../AGENTS.md). `python3 tools/quality.py files <id>` names all files of the text; `python3 tools/show_atom.py <id>` prints an atom.

**1. The mathematics.** Derive each statement, step, number and key yourself before you read the reason given. Most false sentences do not stand in the theorems. Look for them in this order:

1. Sentences in italics, takeaways, and short sentences made to be remembered. Take each one literally, and try to refute it.
2. Everything that the lift and the spark added. `git log -p` on the file shows it.
3. Captions, margin notes, pile notes, explanations of drills, answers in `again.yaml`, and the words of the tools.
4. Each copy of a theorem against the theorem, condition by condition. What the theorem needs and the copy lacks is a finding.
5. Each link: open what it leads to, and see whether it contains what is taken from it.
6. Each tool at both ends of each control, and each number that is shown as exact and is rounded.
7. "Every", "only", "always", "cannot", "any two", "the same as", "surely", and every reason given for something true. Ask whether the same reason would also prove something false.

Try the trivial cases: empty, zero, one, equal, finite, infinite. Look for a bound of which it is said that it is attained, and for one direction that is used as two. Where choosing comes in, "no rule", "no rule is known" and "cannot be proved" are three different things. For a question, look for a second honest reading with another answer. Look up each name, year and quotation.

**2. The floor.** Go through [the checklist](../checklist.yaml) as [audit.md](audit.md) describes, and give a verdict with a quotation for each item. For `why`, close all folds first. This was overlooked on the sums of two squares, where the proof of one theorem stood only in folds. If the text belongs to a test of [loops.md](../loops.md), judge the items under `trial` too.

The drills and their explanations need the most care: of Astra's findings there, nearly half were really false sentences. What is only a matter of form (a trivial case that no reader could mistake) is a `MAY`.

**Leave behind** a report with numbered findings: file, sentence, why it is false or unclear (a counterexample or the step that fails), a replacement, and `BLOCKING` (false, or a wrong key), `SHOULD` or `MAY`. Then the verdicts. Praise nothing. End with "nothing blocking", or with the numbers that block. Say what you did not check.

**What happens next.** The writer works the findings in, and for each corrected sentence searches for its copies. Somebody who did not write the corrections reads each corrected passage again, since corrections bring faults too: about half of what Astra found at a second look was in a correction or in a copy that had been forgotten. Only then does the writer enter the check: `python3 tools/quality.py note <id> check --by "Opus 5.6" --says "<what was found, and who read the corrections>"`. This is a reading by the same model, and not the independent review by GPT-6.3 Astra, nor a Lean certificate. Astra reads a text only after all three passes (the owner, 1 January 2027).
