# Drills

A drill is a question with a key and an explanation, to be answered on the page. Every reading is written together with its drills, and a statement or definition may have its own. This folder holds them, one file for each owner: `<reading id>.yaml` or `<atom id>.yaml`, `practise.yaml` for questions that must not be asked on any page, because the page would give the tool away, and `placement.yaml` for questions of the [placement](../placement/README.md) about readings that are not written yet.

What a drill is for, and where one belongs, is in [the proposal](../../docs/proposals/mastery/README.md).

## A file

`piles` are shown one drill at a time, the next one behind it. A pile has a `name`, a `title`, the number to `show`, its `place` in a reading (the heading or the first words it follows), and a `note`.

The `note` is always shown, in the margin beside the pile, and it speaks to the reader: why this is asked here, and what is easily believed. It opens with a few words in italics that could stand alone, `*Change the number.*`, and has 25 to 50 words in all. A first line `![name]` puts a figure above it. It never gives the answer away.

An entry of `items` is one of four things:

- a drill, with an `id` that never changes once someone may have answered it;
- `use: <id>`, a drill that another file holds;
- `check: <id>`, an older exercise in the reading's `checks/`;
- `family: <name>`, a drill whose numbers change.

| `form` | The reader | `answer` |
|---|---|---|
| `yesno` | says yes, no or not sure; the answer opens at once | `true` or `false` |
| `choice` | picks one, or with `many: true` all that apply; `notes` say what is wrong with an option | a place, counted from 0, or a list of places |
| `numbers` | fills in numbers, best whole ones; else as a fraction `"3/8"` or a decimal number. The page takes 3/8, 0.375, 0,375 and 1 1/2, and every key rounded to three or more digits after the point; a key with two to four digits after the point counts as rounded itself | a list |
| `fault` | finds the first line that does not follow | a place |
| `make` | builds an example that a small program tests, so there are many right answers | none |
| `tool` | picks the fact that opens a problem, from the list `tools` | a place |

Ask for `yesno` only where the question is naturally a yes or a no. A question that wants a reason, a number or an example gets another form.

A drill may be met on any page, so its words stand alone. Say in which order products are read wherever two permutations are multiplied. Ask “which condition is necessary and sufficient?” and not “when?”, because a condition that is only sufficient is also an answer to “when”. Say *left* coset and *non-empty* fibre where the other kind would change the answer. A choice between proofs or tools has to say what makes one of them the answer.

An `explanation` may hold a figure too: `![name]` as a paragraph of its own. Figures are in `figures/<name>.svg`, 256 wide, in the style of [web/DESIGN.md](../../web/DESIGN.md). Draw them in `tools/drill_figures.py`, which computes every position that states something, such as which element lies in which coset. A figure that repeats what a sentence says as well is left out; one that lets the reader see the argument is worth drawing.

## Marks

Every drill carries `marks`. The reader never sees them. They are there so that a page can one day choose for each reader, and so that an answer given today can be understood later.

| Mark | Says |
|---|---|
| `purpose` | What it trains. **Drills with the same purpose can stand for each other.** |
| `needs` | What it asks for, in the question, the notes or the explanation, beyond what its owner assumes: names from [background.yaml](background.yaml). |
| `world` | Where it is set: `S3`, `Z/n`, `GL2`, … |
| `capability`, `about` | Which of the seven capabilities, and which atoms. |
| `belief` | The wrong belief that a wrong answer points to. Mistakes that come back in several drills are gathered in [library/mistakes](../mistakes/README.md), with the answers that show them; only those are followed up on the page. |
| `load` | 1 for one step, 2 for two or three, 3 for more. A judgement of the writer. |

A reader who does not know determinants meets the drill on matrices of determinant 1. Its `needs` is `determinants` and its purpose is `what-a-coset-shares`, which five other drills have too. So a page that knows this reader can deal another one, and nothing has to be written again. Two rules follow for a writer: **a drill that needs more than its owner assumes must have a sibling with the same purpose that does not** (`tools/drills.py` checks that every purpose has a drill whose `needs` is empty; the explanation and the notes count too), and an answer is recorded with the drill's id, and for a family with its `case`, never only as right or wrong.

## Drills whose numbers change

They look unbounded, but every one of them is drawn from a finite list, and no page computes an answer.

1. **The rule is a theorem.** For each family a Lean file in `lean/Arche/Drills/` proves that the way the key is found is right. The theorem is about all groups, or all numbers, that the family can speak of, and not about samples.
2. **Lean writes the list.** The same file goes through all the cases and prints one row for each, with the key and what the explanation needs. `python3 tools/drills.py --write` puts them in `banks/<family>.json`.
3. **A second program works out every row again**, in other code and from the definitions: `python3 tools/drills.py`. It reads the rows as the reader sees them, so it also finds a wrong sign or a cycle written wrongly, which the theorem does not speak about.
4. **The page only fills in the words** of `families/<family>.yaml` with a row.

A family file has the `question` and `explanation` with `{slots}`, the `slots`, the `cases` in words, and the rule in words under `correct`. Three keys are optional: `draw: variant` first draws the kind of case and then the case, so that a rare kind is met often enough; `question_end` is added to every question; `world_notes` adds a sentence where the setting needs one, such as how products are read in $S_3$.

**To add a family:** write its YAML file; add `lean/Arche/Drills/<Family>.lean` with the general theorem `certificate`, the list `rows` and `print`, after the pattern of `Relation.lean`; add the second computation of a row, and of the number of cases, to `tools/drills.py`; run `--write`, then the check. Do it only for a skill that is worth repeating. In a reading that is usually one tool. Everything else is a fixed drill.

So a wrong answer would need a wrong theorem, or the same slip in two programs. What stays with a human reader is that the words of the question say what the theorem says.

## Lean

`lean` on a drill has the `path`, the `declaration`, the `scope` and a `status`: `certified`, or `open`. The certificate says that the key is right and that each other option is wrong. Where a drill asks for a judgement, as when it asks which proof to take along, it certifies the mathematics that the explanation claims, and `scope` says what is left to judgement.

The certificates of fixed drills are in `lean/Arche/Drills/Items/`, imported in `lean/Arche/Drills.lean`. The writer of the drills does not write them: Opus 5.6 subagents do, as [delegate-verification](../../.claude/skills/delegate-verification/SKILL.md) describes, and the writer reads each statement against the drill. `python3 tools/drills.py --open` names what still lacks one. GPT-6.3 Astra then reviews the mathematics and the wording on the pull request.
