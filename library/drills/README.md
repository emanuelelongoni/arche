# Drills

A drill is a question with a key and an explanation, to be answered on the page. Every reading is written together with its drills, and a statement or definition may have its own. This folder holds them, one file for each owner: `<reading id>.yaml` or `<atom id>.yaml`, and `practise.yaml` for questions that must not be asked on any page, because the page would give the tool away.

What a drill is for, and where one belongs, is in [the proposal](../../docs/proposals/mastery/README.md).

## A file

`piles` are shown one drill at a time, the next one behind it. A pile has a `name`, a `title`, the number to `show`, its `place` in a reading, and a `note`: why it stands there, which wrong belief it answers. The note is printed in the margin for the reader.

An entry of `items` is one of four things:

- a drill, with an `id` that never changes once someone may have answered it;
- `use: <id>`, a drill that another file holds;
- `check: <id>`, an older exercise in the reading's `checks/`;
- `family: <name>`, a drill whose numbers change.

| `form` | The reader | `answer` |
|---|---|---|
| `yesno` | says yes, no or not sure; the answer opens at once | `true` or `false` |
| `choice` | picks one, or with `many: true` all that apply; `notes` say what is wrong with an option | a place, counted from 0, or a list of places |
| `numbers` | fills in whole numbers | a list |
| `fault` | finds the first line that does not follow | a place |
| `make` | builds an example that a small program tests, so there are many right answers | none |
| `tool` | picks the fact that opens a problem, from the list `tools` | a place |

## Marks

Every drill carries `marks`. The reader never sees them. They are there so that a page can one day choose for each reader, and so that an answer given today can be understood later.

| Mark | Says |
|---|---|
| `purpose` | What it trains. **Drills with the same purpose can stand for each other.** |
| `needs` | What it asks for beyond what its owner assumes: names from [background.yaml](background.yaml). |
| `world` | Where it is set: `S3`, `Z/n`, `GL2`, … |
| `capability`, `about` | Which of the seven capabilities, and which atoms. |
| `belief` | The wrong belief that a wrong answer points to. |
| `load` | 1 for one step, 2 for two or three, 3 for more. A judgement of the writer. |

A reader who does not know determinants meets the drill on matrices of determinant 1. Its `needs` is `determinants` and its purpose is `what-a-coset-shares`, which five other drills have too. So a page that knows this reader can deal another one, and nothing has to be written again. Two rules follow for a writer: **a drill that needs more than its owner assumes must have a sibling with the same purpose that does not**, and an answer is recorded with the drill's id, and for a family with its `case`, never only as right or wrong.

## Drills whose numbers change

They look unbounded, but every one of them is drawn from a finite list, and no page computes an answer.

1. **The rule is a theorem.** For each family a Lean file in `lean/Arche/Drills/` proves that the way the key is found is right. The theorem is about all groups, or all numbers, that the family can speak of, and not about samples.
2. **Lean writes the list.** The same file goes through all the cases and prints one row for each, with the key and what the explanation needs. `python3 tools/drills.py --write` puts them in `banks/<family>.json`.
3. **A second program works out every row again**, in other code and from the definitions: `python3 tools/drills.py`. It reads the rows as the reader sees them, so it also finds a wrong sign or a cycle written wrongly, which the theorem does not speak about.
4. **The page only fills in the words** of `families/<family>.yaml` with a row.

So a wrong answer would need a wrong theorem, or the same slip in two programs. What stays with a human reader is that the words of the question say what the theorem says.

## Lean

`lean` on a drill has the `path`, the `declaration`, the `scope` and a `status`: `certified`, or `open`. The certificate says that the key is right and that each other option is wrong. Where a drill asks for a judgement, as when it asks which proof to take along, it certifies the mathematics that the explanation claims, and `scope` says what is left to judgement.
