# The atoms commission of December 2026

Families of level-0 units, selected by Opus 5.6 on 22 December 2026 at the owner's request: "Select a large number of them and create optimal tickets. Genuinely different proofs (especially a few that are conceptually illuminating) have full dignity." Each family is one ticket on GitHub. The selection of a family stands in one of the files here, and the ticket repeats it.

| File | Families |
|---|---|
| [a-linear-algebra.md](a-linear-algebra.md) | T01 to T12 |
| [b-number-theory.md](b-number-theory.md) | T13 to T19 |
| [c-analysis-topology.md](c-analysis-topology.md) | T20 to T32 |
| [d-combinatorics-logic.md](d-combinatorics-logic.md) | T33 to T43 |
| [e-algebra-geometry.md](e-algebra-geometry.md) | T44 to T57 |
| [f-second-selection.md](f-second-selection.md) | T58 to T77, selected on 23 December and checked by GPT-6.3 Astra |
| [g-third-selection.md](g-third-selection.md) | T78 to T97 |
| [h-fourth-selection.md](h-fourth-selection.md) | W01 to W28 |
| [i-fifth-selection.md](i-fifth-selection.md) | V01 to V24 |
| [j-sixth-selection.md](j-sixth-selection.md) | U01 to U24 |
| [k-seventh-selection.md](k-seventh-selection.md) | X01 to X80, for cloud sessions ([guide](cloud.md)) |

## How to read a family

The heading gives the number, the title, the cluster (the folder under `library/atoms/`) and the prefix of the IDs. A bold word is the last part of an ID: under `lin.rank`, **sylvester** is `lin.rank.sylvester`. The text after it is the statement in short. "*Proofs:* (a), (b)" are different proofs of one statement, and each becomes an atom `<statement>.proof-<what it does>`. A bold word that begins with **false-** is a refuted claim, and gets a witness. **comparison** is an atom that sets the proofs side by side. A statement without a named proof gets the clearest proof the writer knows.

## What a finished family is

1. **Search first.** Look in the whole catalogue by content, in several wordings, before writing each atom. What is held is cited and not repeated. A new proof of a held statement belongs to that statement's ID.
2. **The statement may be improved.** The short text here is a commission, not a definition. State every hypothesis, and settle the empty, zero and trivial cases. If the short text is wrong, write the right statement and say so on the pull request.
3. **One proof, one idea.** Each lettered proof is written in full, for a learner, on its own route. A proof that quotes the theorem it proves in another form is not a proof. An illuminating proof is worth more care than a short one.
4. **Every proof, witness and solution has a Lean certificate on the same route** (R12 of [the vision](../../vision/vision.md)). Mathlib's own theorem of the same name may not close the proof. It may be used for the facts the prose cites. An atom whose certificate is missing or takes another route says so in the pull request and stays open on the ticket.
5. **The form is [the contract](../../../library/CONTRACT.md).** Title, gist, parts, steps, hypotheses, prerequisites with reasons.
6. **Add what teaches.** One example with numbers where the statement is abstract, and one problem with its solution where a reader can try the idea. Do not pad.
7. **The validators pass, and GPT-6.3 Astra reviews** the family on the pull request in a session that the writer did not brief.

A family may be split over several pull requests. Items that cannot be certified with the pinned Mathlib, TauCeti and Hex are left on the ticket, with a line saying what is missing. They are not certified by a weaker statement.

## How to write one

Atoms are written as a text bundle and turned into files by a tool:

```sh
python3 tools/atom_bundle.py write <bundle.txt> --cluster lin-rank --source docs/commissions/atoms-2026-12/a-linear-algebra.md --scope "<one sentence, for a new cluster>"
python3 tools/validate_atoms.py
python3 tools/atom_bundle.py lean <list.txt>     # atom | path | declaration | scope
```

`python3 tools/atom_bundle.py --help` describes the bundle. The cluster `lin-systems` is the model for the prose. Base branch: `claude/inquiry-uniform-fibres`, until it is merged into `main`.
