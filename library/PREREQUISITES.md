# What to list as a prerequisite

This rule says what goes into the `requires` field of an atom. It holds for new atoms and for old ones that get a list. It is **Proposed**: it was written on 31 December 2026 from the links the library had, and is to be changed where practice shows it wrong.

**The question.** A reader has the assumed basics and has opened this one entry. Without which other entries could they not follow it? Those are its prerequisites, and nothing else is.

## What counts as the entry

| Kind | List what the reader needs to |
|---|---|
| Definition, statement, technique, refuted claim | understand the definition or the claim. |
| Example, witness | follow the example and see that it does what is claimed. |
| Proof, solution | follow every step. |
| Problem | understand the question. What a solution uses goes on the solution. |

Leave out what serves only a closing remark, a comparison, a special case, an extension, an illustration or a pointer to another entry. An argument inside a definition or statement counts only if the definition makes no sense without it. If a statement has its proof in an entry of its own, the proof's needs go there.

## What is assumed and never listed

- Sets, subsets, unions, intersections, pairs, finite lists; maps, composition, injective, surjective, bijective, inverse map; "for all", "there is", proof by contradiction and induction.
- Integers, rationals and reals with their arithmetic and order; divisibility, division with remainder, primes, greatest common divisor, and $a \equiv b \pmod n$ as notation.

A theorem about these things is not assumed: Bézout's identity and unique factorisation are listed where they are used. Entries of the subjects that teach the basics are the exception: those in `cat.quotients` and `set` list sets and maps, and those in `nt` and `ring.euclid` list divisibility and congruence, so that these entries have an order among themselves.

## How to write a link

1. **Direct use only.** List what the entry itself uses, by name or by symbol. Do not list what is needed only to understand another prerequisite. If the entry uses both a notion and the one below it, both are listed.
2. **The entry that defines or proves it.** Not one that merely mentions it, and never a problem or its solution if a statement says the same.
3. **The weakest capability that suffices**, one of the seven: `read` for a term that must be understood, `state` if its exact wording matters, `recognise` if the reader must see that something is a case of it, `apply` if a result is used as a step, then `select`, `reconstruct`, `explain`. A definition, a statement or a problem nearly always needs `read`, and a proof or solution often `apply`.
4. **A reason a reader can use.** One sentence that says what the prerequisite does in this entry. It is shown on the site, so mathematics is written in LaTeX, as in the body. No line numbers, no "above" or "part of the proof", and no sentence that would fit any entry.
5. **A mention goes elsewhere.** Neighbours, contrasts and consequences go in `relations` or `references`. A claim that turned out false is never a prerequisite.
6. **Not what the entry is already tied to.** A proof is tied to its statement by `proves`, a solution to its problem by `solves`, a witness to its claim by `refutes`, a comparison to its proofs by `compares`. Do not repeat that entry in `requires`, nor what is needed only to understand it.
7. **No circles.** If two entries seem to need each other, one of them only mentions the other. Keep the link that the definition or the claim cannot do without.

Most definitions and statements have one to four prerequisites, and a proof has two to six. More than eight is a sign that remarks or indirect needs were listed.

## An empty list and a missing one

`requires: []` says that somebody looked and that the basics suffice. A missing field says that nobody has looked. Never write `[]` to silence a report. If you cannot decide, leave the field out and say why in the pull request.

## Example

"A group $G$ is *torsion* if every element has finite order. Every finite group is torsion." The definition needs the order of an element (`read`). It does not need the theorem on finite groups, which is a remark, nor the definition of a group, unless the entry works with the product itself.
