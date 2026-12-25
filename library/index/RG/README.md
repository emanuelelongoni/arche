# Roman's Group Theory in the atoms

This index goes through Steven Roman's *Group Theory* (version 2.1.0) unit by unit. For each result, example, definition, worked argument and exercise part it names the atoms that carry the same mathematics, and says what is missing. Start from a chapter in the table, or look up one place in the book or one atom:

```sh
python3 tools/source.py RG.x5.11          # an exercise, with all its parts
python3 tools/source.py RG.t5.10          # a theorem
python3 tools/source.py grp.cosets.product-fibres   # an atom: see book_index in the report
```

<!-- table -->
| Chapter | Entries | Exact | Stronger | Partial | Missing | Exercise parts that a problem atom sets | Printed proofs held by the same route | Printed answers held by the same route | Closest match has a linked Lean certificate | Closest match has Lean named only in a comment | Faults in print |
|---|---|---|---|---|---|---|---|---|---|---|---|
| [1. Introduction](chapter-1.md) | 38 | 35 | 2 | 1 | 0 | 0 of 0 | 9 of 9 | 0 of 0 | 8 of 38 | 12 of 38 | 4 |
| [2. Groups](chapter-2.md) | 182 | 177 | 4 | 1 | 0 | 31 of 55 | 29 of 33 | 17 of 21 | 23 of 182 | 56 of 182 | 20 |
| [3. Symmetric Groups and Free Groups](chapter-3.md) | 109 | 108 | 0 | 1 | 0 | 33 of 50 | 25 of 25 | 19 of 20 | 44 of 109 | 0 of 109 | 15 |
| [4. Entr'acte: Applications of Groups in Mathematics](chapter-4.md) | 19 | 19 | 0 | 0 | 0 | 0 of 0 | 3 of 5 | 0 of 0 | 6 of 19 | 0 of 19 | 5 |
| [5. Subgroups and External Direct Products](chapter-5.md) | 100 | 99 | 0 | 1 | 0 | 30 of 43 | 26 of 26 | 18 of 20 | 25 of 100 | 15 of 100 | 10 |
| [6. Finitely-Generated Groups; Group Templates](chapter-6.md) | 66 | 63 | 3 | 0 | 0 | 21 of 25 | 19 of 19 | 11 of 16 | 6 of 66 | 5 of 66 | 11 |
| [7. Special Families of Groups](chapter-7.md) | 79 | 77 | 2 | 0 | 0 | 19 of 23 | 31 of 34 | 11 of 13 | 14 of 79 | 13 of 79 | 14 |
| [8. Cosets, Index and Normal Subgroups](chapter-8.md) | 145 | 134 | 11 | 0 | 0 | 33 of 54 | 50 of 52 | 23 of 29 | 52 of 145 | 11 of 145 | 20 |
| [9. Direct Products, Cauchy's Theorem and Finite Abelian Groups](chapter-9.md) | 74 | 70 | 4 | 0 | 0 | 17 of 22 | 23 of 26 | 9 of 12 | 20 of 74 | 2 of 74 | 15 |
| [10. The Isomorphism Theorems](chapter-10.md) | 70 | 70 | 0 | 0 | 0 | 17 of 36 | 9 of 9 | 15 of 17 | 20 of 70 | 5 of 70 | 8 |
| [11. Symmetric Groups](chapter-11.md) | 96 | 90 | 5 | 1 | 0 | 26 of 46 | 32 of 34 | 21 of 25 | 31 of 96 | 0 of 96 | 24 |
| [12. Group Actions](chapter-12.md) | 91 | 90 | 1 | 0 | 0 | 20 of 45 | 26 of 26 | 21 of 23 | 35 of 91 | 1 of 91 | 10 |
| [13. Sylow Theory](chapter-13.md) | 83 | 81 | 2 | 0 | 0 | 15 of 25 | 37 of 39 | 9 of 13 | 11 of 83 | 1 of 83 | 11 |
| [Appendix A. Background](chapter-A.md) | 14 | 14 | 0 | 0 | 0 | 0 of 0 | 3 of 3 | 0 of 0 | 4 of 14 | 0 of 14 | 1 |
| [Appendix B. Partially Ordered Sets and Lattices](chapter-B.md) | 63 | 62 | 0 | 1 | 0 | 18 of 20 | 12 of 12 | 8 of 8 | 1 of 63 | 2 of 63 | 11 |
| **Whole book** | 1229 | 1189 | 34 | 6 | 0 | 280 of 444 | 334 of 352 | 182 of 217 | 300 of 1229 | 123 of 1229 | 179 |
<!-- /table -->

Each column counts entries, and the figures after "of" say what they are out of. A theorem with several clauses, or an exercise with several parts, can have several entries. None of these figures counts an independent review or the owner's acceptance.

Lean evidence comes in two strengths. Both columns look at the closest match only, with its proofs, witnesses and solutions. A **linked certificate** is recorded in one of those atoms, with its declaration and scope. Where Lean is **named only in a comment**, an older Lean file compiles and mentions the atom, but nobody has recorded how much of the argument it covers. Neither figure says that the certificate follows Roman's route: the entry's own proof line says that.

What is still to write, and every fault found in print, is in [one list](gaps.md). The units that are still partial are small examples and exercises with particular data. We make the same points with other data, and leave them so.

## What an entry claims

An entry says that an atom and a place in the book carry **the same mathematics**. It does not say that the atom was taken from Roman: most of the older group theory atoms were written from other sources. The index describes the mathematics in our own words and copies nothing from the book.

| Held | Meaning |
|---|---|
| Exact | The atom, or an explicit clause of it, has the book's hypotheses and conclusion up to notation. Extra clauses do no harm. |
| From a stronger result | No clause states the book's claim. It follows by specialising: the atom has weaker hypotheses or a more general object. |
| Partial | The atoms give part of the claim, a special case, or the same point with a different object. The gap is named. |
| Missing | Nothing relevant was found after searching in several wordings and across clusters. |

Rules that settle the recurring doubts:

1. **An explicit clause counts as exact**, and so does one direction of an explicit equivalence. A specialisation that the reader still has to make, such as dropping finiteness or putting a particular group into a general theorem, counts as stronger.
2. **The status describes the mathematics the book intends.** If the printed claim is false, fails in an edge case such as a trivial factor, assumes something impossible, has a step missing or is misprinted, the entry says so under "In print" and names the atoms that correct it. The status then says whether we hold the corrected mathematics. A fault in the proof or the printed answer is marked as such and does not touch the claim.
3. **A proof has its own line.** "Same route" means the same decisive idea in the same order of argument, not the same words. A unit can be exact while its printed proof is not held.
4. **An exercise is held as a problem only if a problem atom sets it**, or several do together. The table counts this separately, because a proved statement gives the mathematics without giving the task. A problem that asks for one step, one direction, a special case or the order of given lines sets the exercise only in part. Such exercises are not counted, and [the list of gaps](gaps.md) names them.
5. **Several atoms may carry one unit.** The closest match comes first. Duplicates in other clusters follow it.
6. **Renaming changes nothing.** A numerical task is exact when ours becomes the book's by renaming points or letters. A task with other data or another group is partial at most.
7. **A definition is exact when an atom defines the same notion.** Synonyms are fine. A different convention goes in a note.

## Unit names

| Name | Place |
|---|---|
| `RG.t5.10` | Theorem, lemma or corollary 5.10 |
| `RG.t5.1.meet` | one clause of Theorem 5.1 |
| `RG.e5.2` | Example 5.2 |
| `RG.x5.11.a` | Exercise 11(a) of Chapter 5, as in the [source maps](../../sources/README.md) |
| `RG.n5.generated-subgroup` | an unnumbered definition, example or argument of Chapter 5, with a name of our own |

Pages are physical PDF pages, with the printed page number in brackets. The printed numbers fall 13 to 7 behind, because blank pages are missing from the file. The label "Example 2.2" is printed twice, on PDF 33 and 67. The second is indexed as `RG.e3.2`, its place in Chapter 3.

## Roman's words and ours

| Roman | Archē |
|---|---|
| D₂ₙ, with the order of the group as subscript | Dₙ, with the number of sides |
| xᵃ for the conjugate of x by a | written out, as in axa⁻¹ |
| Essentially disjoint subgroups | subgroups with trivial intersection |
| Strongly essentially disjoint family | independent family |
| Normal interior | core |
| Gigantic subgroup | subgroup of index two |
| Lagrangian group | group satisfying the converse of Lagrange's theorem (CLT group) |
| Primary subgroup | primary component |
| Group template | [template](../../atoms/free/grp.free.template.yaml): like a presentation, but it may also fix orders |
| Inverse-pair free word | reduced word |
| Strong external direct product, weak external direct product | direct product, direct sum |

## Changing the index

Edit the `chapter-*.json` files, and name each new partial or missing unit once in [gaps.json](gaps.json). The pages beside them and the table above are generated. Each chapter lists the labels printed in it under `expected`, and [edition.json](edition.json) holds separate counts taken from the pages. The check fails if a printed unit has no entry, if an entry appears twice, if a count disagrees without an explanation, or if an atom no longer exists.

```sh
python3 tools/book_index.py --write
python3 tools/book_index.py --check
python3 tools/book_index.py --gaps
```
