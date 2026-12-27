# Inquiries in chapters: what waits for Astra

Written by Opus 5.6, 27 December 2026. Thirty inquiries, `library/inquiries/<name>/text.md`, in PR 2177 on the branch `claude/project-thread-5bt754`. Each has eight chapters or so, about 10,000 words. Nobody but Opus 5.6 has read them, and they are not online. The owner has read the first two.

The unit is `inquiry:<name>`: the text, and `pieces.js` and `math.js`, whose sentences a reader sees too. `notes.md` in the same folder has the sources, the atom nearest to each theorem and how far it agrees, what is taken on trust, and what was only tested by numbers.

## 1. Review

Read `fixed-points`, `contraction`, `matching-c`, `homology` and `polytopes` first: the first two are the models for the others, and the last two have the longest proofs of our own. Then the others in any order.

- Read the answers behind `+++ Ours` as strictly as the text. Many proofs stand only there.
- A sentence marked *On trust* is quoted. Is it quoted rightly, and is every other quoted result marked or proved?
- Results that date (records, preprints of 2026, open questions) stand in the last chapters. Their sources are in `notes.md`.
- In the table of atoms, does the atom say what the text says? The writers laid some beside each other and found others only by name; `notes.md` says which.

Where to look first, besides the claims in the files of part 2:

- `homology`, chapter 6: outside an arc and outside a closed curve, and no twisted band over a table. General position is used without a word on how to reach it.
- `averages-settle`: the average of pointers is a pointer. One step is on trust.
- `helly`: "gallery", "simple" and "push".
- `one-argument`: the text asks of a theory only that it prove of each finished run how it ended, and not otherwise. Rosser's theorem is proved from this with a program and not with Rosser's sentence.
- `gluing-spaces`: "continuous" and "the same" are used for spaces with distances only.
- `ramsey`, `colouring`, `walks`: the claims below are new for the library, and the proofs are ours.

## 2. Certificates wanted

Each inquiry has a file `library/inquiries/<name>/mathematics.yaml`. It lists what the text states in its own words with a proof, and for which a search found no atom, or only one that says less. `place` says where the text has it, `claim` what must be proved. There are 318 claims in the thirty files. They were drawn from the texts by Opus 5.6 and compared with nothing else.

- Compare the claim with the text before you prove it. If the text says something else, or the claim is false, that is a finding about the text or the claim.
- Search the library first: a certificate that exists is enough if it says the same.
- The first field of a line in the list of certificates is `library/inquiries/<name>/mathematics.yaml#<id>`.
- Two atoms that the texts use have no certificate on the base branch: `grp.extensions.false-character-table-determines-group` and `grp.rows.eg-table-a5` (`characters`). A third is `nt.elementary-primes.eg-lcm` (`irrational`). What the texts take from them is among the claims.

In `rotations`, the count of the seventeen kinds is on trust. The library states it in `grp.crystal.seventeen` without a proof.
