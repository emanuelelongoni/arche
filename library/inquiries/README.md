# Inquiries

An inquiry that is written has a folder here, named as its design: `<inquiry>/text.md` holds its chapters. How to write one is in the [guide](../../docs/proposals/inquiries/GUIDE.md).

| File | Holds |
|---|---|
| `text.md` | The head (`title`, `question`, `design`, `needs`, `colour`, `form`) and the chapters with their tasks. `needs` is not shown. It says in words what a reader must bring. |
| `../../requires/inquiry/<inquiry>.yaml` | The same as a list that recommendations are computed from, with the chapter where each thing is first needed: [how to write it](../requires/README.md). `tools/check.py` fails without it. |
| `pieces.js`, `math.js`, `style.css` | What the reader works with, and what it computes. `draw.js` beside the folders is what all of them draw with; it stands in `web/inquiry/`. |
| `check.mjs` | Tests by numbers of what the text and the pieces say. Run `node docs/proposals/inquiries/workshop/check.mjs <inquiry>`. |
| `mathematics.yaml` | The claims of the text that no atom holds, each with its `id`, its `place`, the `claim` and `lean`, `open` or with its certificate, as for a reading. What the text says and the claim change together. |
| `notes.md` | Sources, the nearest atom for each theorem, what is taken on trust and what is not checked |

The name after `:::try` and the stage after `:::answer` are part of the names under which readers' own texts are kept (`inquiry.<inquiry>/<name>`, `inquiry.<inquiry>/answer0`). So they never change once the text is online, and no task has the name of an assignment of the same inquiry.

# The end of an inquiry

A reading answers a question. An inquiry should leave the reader able to work alone, so it ends with two or three assignments that have no single right answer. `<inquiry>.yaml` here holds them, named as the design of the inquiry in `docs/proposals/levels/designs`, and the page of the inquiry shows them after its readings.

Each entry has

| Key | Holds |
|---|---|
| `id` | A short name. The reader's text is kept under it, so it never changes. |
| `title`, `question` | What to do, in parts that lead from a definite task to an open one |
| `good` | What good work does: a list of sentences that a reader can hold against their own text |
| `note` | Optional: something definite to check oneself against. It is folded away. |
| `why` | Optional: for the margin, why this is worth doing. Its first line may be a figure `![name]` of `library/drills/figures`. |

There is no model answer. At least one assignment of an inquiry uses two subjects. What a question or a note asserts needs a certificate like any other sentence, or says that it is quoted and from where.

`python3 tools/assignments.py` checks the form.
