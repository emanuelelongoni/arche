# Brief: the lift

You are the second of three. Somebody else wrote this text. It is right as far as its writer knows, and it passes the linters. Your task is not to find faults. It is to make the best reading on this question that you have ever seen, by editing the files yourself.

Read first: the text as a reader does, from the first line to the last, on the built page, with every tool used and every question tried before its answer. Only then [the checklist](../checklist.yaml), [library/developments/README.md](../../../library/developments/README.md), [docs/releases/house-style.md](../../releases/house-style.md), the other files of the text (`python3 tools/quality.py files <id>` names them), its place on the paths (`python3 tools/quality.py place <id>`), and the neighbours to which it links.

**Judge before you touch anything.** Go through the floor and write for each item `meets`, `slip` or `short` ([audit.md](audit.md) says what these mean), with the place that decides it. If an audit is on record, or a list of weak places from the reader who was asked about the conception, begin with its findings, and judge them yourself. Then answer four questions. Where did you stop wanting to go on? What did you understand better than the text says it? Which one change would alter how the whole text is remembered? And would this be the best page on its question if every sentence of it were perfect?

**Edit, or write anew.** If the answer to the last question is no, editing will not help, because the conception is what holds the text back. Say so and stop: the leader then asks for designs ([design.md](design.md)). If you were given a design, write the page anew from it. Now, or once your judgement of the old page is written down, read the reference text of [loops.md](../loops.md) or [README.md](../README.md): it shows a standard, and its device stays where it is. Keep of the old page only what you would write again, and look afterwards for what the old one did better and the new one has lost.

**Then work in this order.** The large things first, because they make many small ones needless.

1. The opening, and the one idea. If a better question leads to the same theorem, change the opening. Put its frame to the test of [README.md](../README.md#each-text-finds-its-narrative-in-its-own-mathematics), and yours as well. If a better example carries the thought, change the example, and make a drill of the old one if it still teaches something.
2. The turning points. Turn what is told into something that the reader finds. Make the reason visible. Look for a shorter or more transparent proof.
3. What the text stops short of: the edge, the next surprise, the question that it raises and leaves.
4. Questions, tools and pictures. Use them as a stranger. Each kind of question has one job ([questions.md](../questions.md), section 1). Take every hint out, as that page says. Then the exercises at the end and a hard problem: pick from what the library has, and make what is missing (sections 2 and 3). Then read the page with all folds closed: the theorems and their reasons must still stand there.
5. Cut. Go through the text once only to take out. There is no limit on length, and no credit for it: a text may grow if every new part earns its place, and padding goes, old or new. Say in the report how much the text grew and what the reader gets for it.
6. Every sentence once more, aloud.

Use the palette where it fits and ignore it where it does not. Few changes that matter, made fully, are better than many. A change that is only different is not worth making. If you can find nothing that would make the text better, say so and stop.

**Everything you write must be true**, in the trivial cases too. Last time this pass brought the best sentences of the texts and also most of the new false ones, above all in short sentences made to be remembered. Try to refute each of yours before you leave it, and ask of each reason whether it would also prove something false. If you correct or sharpen a sentence, search for its copies in the takeaways, `again.yaml`, the drills, the tool and `mathematics.yaml`. Each new mathematical claim gets its entry in `mathematics.yaml`, status `open`. Keep the names of `:::write` blocks, and keep `again.yaml` in step with the text. Do not change atoms. Write no Lean.

**Before you take something out, ask who else uses it.** A figure may be shown by a page in `library/pages` (`grep -rl "<name of the figure>" library/pages library/drills`). A margin note may have its mark inside a fold: open all folds once and search the built page for "Missing note". Two tools may share an example: change it in one and look at all the others.

**Ready** when every item of the floor is `meets` in your own honest judgement, and you would be glad to have written it.

**Leave behind:** the changed files. Run `python3 tools/form.py`, `tools/drills.py`, `tools/hands.py` and `python3 tools/lint_readings.py <id>`. Look at the built page once more at 1440 and 390 px (the site reads the texts when it starts, so start it again). After your last edit run `python3 tools/quality.py note <id> lift --by "Opus 5.6" --says "<what is different for the reader now>"`. In the report, at most 400 words: what changed and why it is better, each new claim, what you considered and left, and the items of the floor that are still weakest.
