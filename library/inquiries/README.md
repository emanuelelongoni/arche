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
