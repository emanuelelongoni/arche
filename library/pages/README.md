# Pages of atoms

An atom states one thing. Its page on the site gathers what the library knows about it: proofs, neighbours, examples, exercises. For an atom that much rests on, that is not enough to learn it from. A file `<atom id>.md` here gives such a page what a list cannot: a first use, why the definition is the right one, the proofs side by side, drills, notes, and neighbours with a word on how far the likeness goes.

The reader of a page may come from anywhere. So it refers to no reading except in one line at its end, and says in one line what it takes for granted (`needs`). The six pages on cosets are the first; [the proposal](../../docs/proposals/mastery/README.md) says how they were made.

## A file

The front matter:

| Key | Holds |
|---|---|
| `id`, `status` | The atom, and `draft` |
| `reading` | The reading that leads to the atom step by step. The page links to it, and may use its figures. |
| `says` | The statement in plain words, only where the atom holds more than a first reader wants. The atom's own text is then folded away below it. It must say nothing that the atom does not. |
| `needs` | What a reader must know, in one or two sentences |
| `techniques` | A list of `name`, `says`, and `atom` where the technique has one. `says` tells when to reach for it. |
| `neighbours` | By kind, see below |

The text is written [like a reading](../developments/README.md), with the same blocks: `::drills`, `:::note`, `:::pause`, `:::write`, `:::recall`, `::problem`. Three more are only for pages:

| In the text | Shows |
|---|---|
| `::techniques` | The techniques of the front matter |
| `::neighbours` | The neighbours |
| `:::claim <name> \| <title>`, the claim, `+++`, its proof, `:::` | A statement that no atom holds. `<name>` is its entry in the page's mathematics, and its Lean certificate stands below it. |

Below the text the site adds what the library lists: the proofs step by step, other neighbours, examples, false claims, exercises, what rests on what. It leaves out what the page has named already.

## Neighbours

Each kind has `items`, and perhaps a `note` for the margin. An item has a `name`, what it `says`, the `atom` it leads to, and for the first kind perhaps an atom that says `more`.

| Kind | Claims that |
|---|---|
| `same` | each follows from the other, here; say how |
| `stronger`, `weaker` | it is more general, or a special case; say what is lost |
| `elsewhere` | it is the same thing in another setting. `how` says in what sense: *a case of this*, *this is a case of it*, *carried over by …*, or *only alike* |
| `confused` | it is easily taken for it; give something that tells the two apart |
| `next` | it rests on this |

*Only alike* is an honest answer, and must be given where no theorem carries one to the other.

## Mathematics

What a page states in its own words and no atom holds goes into `<atom id>.mathematics.yaml`, with `id`, `place`, `claim` and `lean`, as for a reading (R16). Opus 5.6 subagents write the certificates. A claim that other pages would want to quote should become an atom.

Before the pull request run `python3 tools/pages.py`, which checks the files, and `python3 tools/drills.py`.
