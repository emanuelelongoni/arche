# What to list as a prerequisite

This rule says what goes into the `requires` field of an atom. It holds for new atoms and for old ones that get a list. It is **Proposed**: it was written on 31 December 2026 from the links the library had, and is to be changed where practice shows it wrong.

**The question.** A reader has the assumed basics and has opened this one entry. Without which other entries could they not follow it? Those are its prerequisites, and nothing else is.

## What counts as the entry

| Kind | List what the reader needs to |
|---|---|
| Definition, statement, technique, refuted claim | understand the definition or the claim. |
| Example | follow the example and see that it does what is claimed. |
| Witness | see that the first object named refutes the claim. Further witnesses, why none is smaller, and where the tempting argument fails count as remarks. |
| Proof, solution | follow every step. |
| Problem | understand the question, with every result or argument that its text quotes for the reader to examine. What a solution uses goes on the solution. |
| Comparison | follow what is said about the things compared. If the field `compares` is missing, the entries compared are listed too. |
| Explanation | follow the explanation. |
| Object, construction, representation | understand how it is built. Facts that a data sheet only tabulates, with a pointer to where they are shown, do not count. |

Leave out what serves only a closing remark, a comparison with something else, a special case, an extension, an illustration or a pointer to another entry. A case or a convention that belongs to the definition itself is part of it.

**Arguments in the body.**

- *In a definition* an argument counts only if the definition makes no sense without it. A formula or a consequence derived there does not count.
- *In a statement or a false claim* the argument belongs to its proof or witness, if that is an entry of its own. If it is not, and the body gives the argument, list what the argument uses, with `apply`. If the argument is given nowhere, list what the claim needs and say so in the pull request.
- A fact that such an argument states without deriving it is listed if an entry shows it. In a false claim with several witnesses in its body, only the first counts.
- An entry headed "Definition and theorem" follows the second case for its claims.

## What is assumed and never listed

- Sets, subsets, unions, intersections, pairs, finite lists, families as a notation; maps, composition, injective, surjective, bijective, inverse map; "for all", "there is", proof by contradiction, induction, and that a non-empty set of natural numbers has a least element.
- Finite sets and their number of elements, $n!$, finite sums and products.
- Integers, rationals and reals with their arithmetic and order; divisibility, division with remainder, primes, greatest common divisor, $a \equiv b \pmod n$ as a notation, and the integers with their addition as a group.

Division with remainder is the one theorem that is assumed. Others are listed where they are used, such as Bézout's identity and unique factorisation. Not assumed are equivalence relations and quotient sets, orders, the axiom of choice, rules of counting, complex numbers, matrices, limits, derivatives and integrals. What stands on neither list is not assumed: list the entry that defines or shows it, or name the gap in the pull request.

The exception is an entry that belongs to the introduction of these things: the families `cat.quotients`, `set.maps`, `set.numbers`, `grp.order`, `comb.tally`, `nt.division`, `nt.primes`, `ring.euclid` and `ring.residues`. It lists the earlier entries it builds on, so that they have an order among themselves.

## How to write a link

1. **Direct use only.** If the entry works with a notion's content (a condition, an operation or a value that the reader must unfold here), list it, even if another prerequisite on the list rests on it. If a notion only names the setting ("let $G$ be a group"), list it only if no other prerequisite on the list rests on it. Do not list what is needed only to understand another prerequisite.
2. **The entry that defines or proves it.** A definition or statement is better than an example if both define the notion. Not an entry that merely mentions it, and never a problem or its solution if a statement says the same. If several entries fit, take the one that the body names, then the more general one. If no entry fits, list nothing for it and name the gap in the pull request.
3. **The weakest capability that suffices**, one of the seven: `read` for a term that must be understood, `state` if the reader must have the exact statement with all its hypotheses at hand, `recognise` if the reader must see that something is a case of it, `apply` if a result is used as a step, and, seldom, `select`, `reconstruct` or `explain`. Their full meanings are in the [gluing trial](../docs/vision/gluing-trial.md). They are not rungs of one ladder. A definition, a statement or a problem nearly always needs `read`, and a proof or solution often `apply`.
4. **A reason a reader can use.** One sentence that says what the prerequisite does in this entry. It is shown on the site, so mathematics is written in LaTeX, as in the body. No line numbers, no "above" or "part of the proof", and no sentence that would fit any entry.
5. **A mention goes elsewhere.** Neighbours, contrasts and consequences go in `relations` or `references`. A claim that turned out false is never a prerequisite.
6. **Not what the entry is already tied to.** A proof is tied to its statement by `proves`, a solution to its problem by `solves`, a witness to its claim by `refutes`, a comparison to its proofs by `compares`. Do not repeat that entry in `requires`, nor what is needed only to understand it. If a step of a proof or solution uses a definition or a result from there, that one is listed, a result with `apply` and a definition with what item 3 gives, even if the statement or problem lists it too.
7. **No circles, also through proofs.** A statement needs at least one of its proofs, with all that this proof uses. If every proof of $A$ uses $B$, then $B$ must not require $A$, neither directly nor through other entries and their proofs. List the definitions that both share, and put $A$ in `relations` or `references`. If the shared definition stands inside $A$ ("Definition and theorem"), leave the field `requires` out of the entries that would close the circle until $A$ is split, and name them in the pull request. The validator sees only circles made of `requires`. So `python3 tools/requires.py`, which `tools/check.py` runs, also looks for circles through proofs and names the entries in them. Since 2 January 2027 there are none.

Most definitions and statements have one to four prerequisites, and a proof has two to six. More than eight is a sign that remarks or indirect needs were listed.

## An empty list and a missing one

`requires: []` says that somebody looked, and that nothing is needed beyond the basics and the entry this one is tied to by `proves`, `solves`, `refutes` or `compares`. A missing field says that nobody has looked, or that item 7 above asks to leave it out. `tools/check.py` refuses an entry without the field. An entry left out under item 7 is named in `WAITING` in `tools/requires.py`. Never write `[]` to silence a report. If you cannot decide, name the entry in `WAITING` too and say why in the pull request.

## Example

"A group $G$ is *torsion* if every element has finite order. Every finite group is torsion." The definition needs the order of an element (`read`). It does not need the theorem on finite groups, which is a remark, nor the definition of a group: that only names the setting, and the order of an element already rests on it.
