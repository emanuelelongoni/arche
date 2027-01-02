# Brief: the check

You are a fresh reader. You wrote none of this text. **Change nothing**, you only report. You come after the last of the three passes, because each of them brings new sentences and some of these are false.

Read "Code Review Rules, Mathematics" in [AGENTS.md](../../../AGENTS.md). `python3 tools/quality.py files <id>` names all files of the text; `python3 tools/show_atom.py <id>` prints an atom.

**First solve, then read.** `python3 tools/quality.py questions <id>` prints the exercises and problems without their answers. The leading session gives you the question of a new problem in the same way. Solve all of them before you open anything else. Then compare. Where your answer and the given one differ, one of them is wrong or the question has two readings. Do not stop at the results: in the trial path the fresh readers agreed with every result, and the false sentences stood in the explanation after it.

**1. The mathematics.** Derive each statement, step, number and key yourself before you read the reason given. Most false sentences do not stand in the theorems. Look for them in this order:

1. Sentences in italics, takeaways, and short sentences made to be remembered. Take each one literally, and try to refute it.
2. Everything that the lift and the spark added. `git log -p` on the file shows it.
3. Captions, margin notes, pile notes, explanations of drills, answers in `again.yaml`, and the words of the tools.
4. The place of the text: `python3 tools/quality.py place <id>`. What the text or a question takes for granted and no reading there gives is a finding, and so is what a later reading takes from it and it does not say.
5. Each copy of a theorem against the theorem, condition by condition. What the theorem needs and the copy lacks is a finding.
6. Each link: open what it leads to, and see whether it contains what is taken from it.
7. Each tool at both ends of each control, and each number that is shown as exact and is rounded.
8. "Every", "only", "always", "cannot", "any two", "the same as", "surely", and every reason given for something true. Ask whether the same reason would also prove something false.

Try the trivial cases: empty, zero, one, equal, finite, infinite. Look for a bound of which it is said that it is attained, and for one direction that is used as two. Where choosing comes in, "no rule", "no rule is known" and "cannot be proved" are three different things. For a question, look for a second honest reading with another answer, and for a second right answer that the page calls wrong. Where a condition is agreed for the whole page or a part ("every piece contains e"), mark the place at which it stops, and read what follows without it. Behind each "so it fails here" there must be an example, and not only a proof that does not carry over. Look up each name, year and quotation.

**2. The floor.** Go through [the checklist](../checklist.yaml) as [audit.md](audit.md) describes, and give a verdict with a quotation for each item. For `why`, close all folds first. This was overlooked on the sums of two squares, where the proof of one theorem stood only in folds.

**3. Does it stand?** Now be severe. What keeps this page from being the best exposition of its question that you know, in a book, a lecture or a paper? Name at most six things, the ones that matter most first. Say of each whether it concerns the conception or one place. Put the frame of the page (people, a scene, a contest, a machine) to the test of [README.md](../README.md#each-text-finds-its-narrative-in-its-own-mathematics), and say what you would lose without it. Then read the old version, if there is one (`git show <base>:<file>`), and name what it did better: there is always something. The last line is `STANDS: yes`, if you would give this page and no other to a gifted student who asks its question, and the list names nothing about the conception. Otherwise it is `STANDS: again`, with the one thing that the next round must change.

The drills and their explanations need the most care: of Astra's findings there, nearly half were really false sentences. What is only a matter of form (a trivial case that no reader could mistake) is a `MAY`.

**Leave behind** a report with numbered findings: file, sentence, why it is false or unclear (a counterexample or the step that fails), a replacement, and `BLOCKING` (false, or a wrong key), `SHOULD` or `MAY`. Then the verdicts. Praise nothing. End with "nothing blocking", or with the numbers that block. Say what you did not check.

**What happens next.** The writer works in the findings, and what you named under 3 where they agree, and for each corrected sentence searches for its copies. Of each new sentence ask for whom and for which cases it holds. Somebody who did not write the corrections reads each corrected passage again, in its place on the page, since corrections bring faults too: about half of what Astra found at a second look was in a correction or in a copy that had been forgotten. Only then does the writer enter the check: `python3 tools/quality.py note <id> check --stands yes --by "Opus 5.6" --says "<what was found, and who read the corrections>"`. This is a reading by the same model, and not the independent review by GPT-6.3 Astra, nor a Lean certificate. Astra reads a text only after all three passes (the owner, 1 January 2027).
