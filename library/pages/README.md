# Pages of atoms

An atom states one thing. Its page on the site gathers what the library knows about it: proofs, neighbours, examples, exercises. For an atom that much rests on, that is not enough to learn it from. A file `<atom id>.md` here gives such a page what a list cannot: a first use, why the definition is the right one, the proofs side by side, drills, notes, and neighbours with a word on how far the likeness goes.

The reader of a page may come from anywhere. So it refers to no reading except in one line, and says in one line what it takes for granted (`needs`). The six pages on cosets are the first; [the proposal](../../docs/proposals/mastery/README.md) says how they were made.

## A file

The front matter:

| Key | Holds |
|---|---|
| `id`, `status` | The atom, and `draft` |
| `reading` | The reading that leads to the atom step by step. The page links to it at its end, and may use its figures and its maps of proofs. For a definition it is a list of `id` and `says`: every reading built around the definition, with what one finds there. These are linked near the top. |
| `says` | The statement in plain words, only where the atom holds more than a first reader wants. The atom's own text is then folded away below it. It must say nothing that the atom does not. |
| `needs` | What a reader must know, in one or two sentences |
| `techniques` | A list of `name`, `says`, and `atom` where the technique has one. `says` tells when to reach for it. |
| `neighbours` | By kind, see below |

The text is written [like a reading](../developments/README.md), with the same blocks: `::drills`, `:::note`, `:::pause`, `:::write`, `:::recall`, `::problem`. `::proofs <name>` shows a map of proofs, from `figures/<name>.yaml` here or in one of the page's readings. Three more are only for pages:

| In the text | Shows |
|---|---|
| `::techniques` | The techniques of the front matter |
| `::neighbours` | The neighbours |
| `:::claim <name> \| <title>`, the claim, `+++`, its proof, `:::` | A statement that no atom holds. `<name>` is its entry in the page's mathematics, and its Lean certificate stands below it. |

Below the text the site adds what the library lists: the proofs step by step, other neighbours, examples, false claims, exercises, what rests on what. It leaves out what the page has named already.

## The page of a definition

A definition that matters has whole readings around it. A reading *arrives* at the definition. Its page has the definition at hand, for someone who comes from anywhere or comes back. So the page does not tell the discovery again. It begins with these, in this order:

1. The definition in plain words, what it needs, and the readings around it (`reading`).
2. **One thing that everybody has met in which the definition already lives**, in three to eight sentences with a picture, and in it a question to which ordinary words have no good answer. What time is it, if nobody has said when the day begins? What is a film made of? Which hour does a clock mean that shows three? The definition is what makes the question clear. Take another example than the reading's opening, so that who has read both has seen two.
3. **A table of the same thing in several places**, in other subjects too, with a column for each part of the definition.
4. **The move it allows**: what one can do in a proof as soon as one has it.
5. Why it is the right definition: what one wanted, a proof that nothing else would do, if there is one, and what goes wrong when a word is left out.

The pages on [torsors](grp.actions.torsor.md) and [products](cat.products.binary.md) are models.

## Several proofs

<<<<<<< HEAD
Proofs side by side are not yet a comparison. Say how they are related: what they share, what each knows that the others do not, how one is got from another by forgetting something or by a choice, and which of them survives when the setting changes. Always draw the map of proofs, `::proofs <name>`, wherever a page gives more than one proof of the same statement, short ones too (the owner, 27 December 2026). In it a strut from below says that the statement above *uses* the one below, so word the rooms so that this is true. The page on [the tower law](grp.cosets.index-multiplicative.md) is the model. It ends with a part for advanced readers that treats the proofs as objects. Write such a part only where there is a theorem to tell.
=======
Proofs side by side are not yet a comparison. Say how they are related: what they share, what each knows that the others do not, how one is got from another by forgetting something or by a choice, and which of them survives when the setting changes. Wherever a page gives more than one proof, it shows the map of proofs (the owner, 27 December 2026). In it a strut from below says that the statement above *uses* the one below, so word the rooms so that this is true. The page on [the tower law](grp.cosets.index-multiplicative.md) is the model. It ends with a part for advanced readers that treats the proofs as objects. Write such a part only where there is a theorem to tell.
>>>>>>> origin/claude/inquiry-uniform-fibres

## The proof on the bench

`::bench <atom>` shows a proof in one place, line by line, with the conditions of its theorem. The reader takes a condition away and says which line is the first that no longer follows; a line that is pressed shows what it rests on. It belongs on the page of a theorem whose conditions are each used by the proof, and it shows one proof, so the text says which. The page on [Banach's theorem](ana.contract.banach.md) is the model.

It is written in `<atom id>.bench.yaml`:

| Key | Holds |
|---|---|
| `conditions` | `id` (a letter) and `says`, a few words |
| `lines` | `says`, and `uses`: the letters of conditions and the numbers of earlier lines that this line itself uses |
| `without` | For each letter: `instead`, what holds in place of the condition; `stands`, the lines that still follow; `why` the first of the others falls; `still`, why the rest stands; `example`, where the theorem fails without the condition |

A line that uses the condition may still stand for another reason; then `still` gives the reason. Everything else that does not rest on the condition stands, and `python3 tools/hands.py` checks this. An `example` needs a proof like any other claim.

## Coming back

`<atom id>.again.yaml` turns on "Come back to it" under the title: each part folds to one question, as [in a reading](../developments/README.md). It has the same form. The part `The statement` stands for the theorem itself, which is folded too, so ask for it first. A part without a question stays open; leave the problems so.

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
