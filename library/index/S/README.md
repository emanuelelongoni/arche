# Smith's Introducing Category Theory, Chapters 1–26, in the atoms

This index goes through the first twenty-six chapters of Peter Smith's *Introducing Category Theory* (third edition 3.4a) unit by unit. For each definition, theorem, example, argument and question to the reader it names the atoms that carry the same mathematics, and says what is missing. The Interlude and Chapters 27 onwards are not indexed yet. That says nothing about what we hold of them.

```sh
python3 tools/source.py S.t83            # a theorem
python3 tools/source.py S.n21.6.union    # an unnumbered place in §21.6
python3 tools/source.py cat.cancel.mono  # an atom: see book_index in the report
```

<!-- table -->
| Chapter | Entries | Exact | Stronger | Partial | Missing | Questions to the reader that a problem atom sets | Printed proofs held by the same route | Closest match has a linked Lean certificate | Closest match has Lean named only in a comment | Faults in print |
|---|---|---|---|---|---|---|---|---|---|---|
| [1. Introduction](chapter-1.md) | 1 | 1 | 0 | 0 | 0 | 0 of 0 | 0 of 0 | 0 of 1 | 0 of 1 | 0 |
| [2. Groups, and categories of groups](chapter-2.md) | 60 | 54 | 3 | 2 | 1 | 4 of 4 | 17 of 18 | 25 of 60 | 6 of 60 | 1 |
| [3. Sets, classes, collections, plurals](chapter-3.md) | 3 | 3 | 0 | 0 | 0 | 0 of 0 | 0 of 0 | 1 of 3 | 0 of 3 | 0 |
| [4. Where do categories of groups live?](chapter-4.md) | 8 | 6 | 0 | 0 | 2 | 0 of 0 | 1 of 2 | 1 of 8 | 0 of 8 | 0 |
| [5. Categories in general](chapter-5.md) | 49 | 45 | 4 | 0 | 0 | 4 of 5 | 6 of 7 | 39 of 49 | 0 of 49 | 1 |
| [6. Diagrams, informally](chapter-6.md) | 10 | 10 | 0 | 0 | 0 | 0 of 0 | 2 of 2 | 5 of 10 | 0 of 10 | 3 |
| [7. Categories beget categories](chapter-7.md) | 27 | 27 | 0 | 0 | 0 | 6 of 7 | 5 of 5 | 19 of 27 | 0 of 27 | 2 |
| [8. Kinds of arrows](chapter-8.md) | 36 | 34 | 1 | 0 | 1 | 3 of 6 | 21 of 22 | 25 of 36 | 0 of 36 | 1 |
| [9. Isomorphisms and isomorphic objects](chapter-9.md) | 29 | 28 | 0 | 1 | 0 | 3 of 4 | 11 of 11 | 24 of 29 | 0 of 29 | 1 |
| [10. Initial and terminal objects](chapter-10.md) | 42 | 41 | 1 | 0 | 0 | 4 of 4 | 15 of 16 | 37 of 42 | 0 of 42 | 1 |
| [11. Pairs and products, pre-categorially](chapter-11.md) | 14 | 12 | 0 | 1 | 1 | 0 of 0 | 6 of 6 | 13 of 14 | 0 of 14 | 2 |
| [12. Categorial products and coproducts](chapter-12.md) | 35 | 33 | 2 | 0 | 0 | 3 of 3 | 14 of 16 | 27 of 35 | 0 of 35 | 1 |
| [13. Products more generally](chapter-13.md) | 17 | 14 | 3 | 0 | 0 | 3 of 3 | 7 of 7 | 13 of 17 | 0 of 17 | 1 |
| [14. Binary products explored](chapter-14.md) | 22 | 21 | 0 | 0 | 1 | 14 of 14 | 14 of 17 | 20 of 22 | 0 of 22 | 2 |
| [15. Groups in categories](chapter-15.md) | 13 | 13 | 0 | 0 | 0 | 2 of 2 | 5 of 5 | 13 of 13 | 0 of 13 | 0 |
| [16. Quotients, pre-categorially](chapter-16.md) | 15 | 14 | 1 | 0 | 0 | 1 of 1 | 6 of 7 | 15 of 15 | 0 of 15 | 2 |
| [17. Equalizers and co-equalizers](chapter-17.md) | 33 | 32 | 1 | 0 | 0 | 10 of 10 | 13 of 15 | 30 of 33 | 0 of 33 | 1 |
| [18. Exponentials](chapter-18.md) | 32 | 29 | 2 | 0 | 1 | 0 of 0 | 14 of 15 | 27 of 32 | 0 of 32 | 0 |
| [19. Cartesian closed categories](chapter-19.md) | 24 | 23 | 0 | 0 | 1 | 9 of 9 | 13 of 13 | 23 of 24 | 0 of 24 | 2 |
| [20. Limits and colimits defined](chapter-20.md) | 31 | 29 | 0 | 0 | 2 | 10 of 10 | 11 of 11 | 21 of 31 | 0 of 31 | 5 |
| [21. Pullbacks and pushouts](chapter-21.md) | 28 | 28 | 0 | 0 | 0 | 9 of 9 | 15 of 16 | 27 of 28 | 0 of 28 | 4 |
| [22. The existence of limits](chapter-22.md) | 19 | 17 | 1 | 0 | 1 | 0 of 0 | 9 of 9 | 18 of 19 | 0 of 19 | 3 |
| [23. Subobjects](chapter-23.md) | 26 | 25 | 0 | 0 | 1 | 2 of 2 | 13 of 15 | 22 of 26 | 0 of 26 | 0 |
| [24. Subobject classifiers](chapter-24.md) | 34 | 33 | 0 | 0 | 1 | 2 of 4 | 20 of 23 | 33 of 34 | 0 of 34 | 3 |
| [25. Power objects](chapter-25.md) | 8 | 8 | 0 | 0 | 0 | 1 of 1 | 4 of 4 | 7 of 8 | 1 of 8 | 0 |
| [26. An axiom of infinity: NNOs](chapter-26.md) | 26 | 24 | 2 | 0 | 0 | 6 of 6 | 7 of 10 | 22 of 26 | 0 of 26 | 2 |
| **Chapters indexed** | 642 | 604 | 21 | 4 | 13 | 96 of 104 | 249 of 272 | 507 of 642 | 7 of 642 | 38 |
| Interlude and Chapters 27 onwards, PDF 252–528 (234–510) | not indexed |  |  |  |  |  |  |  |  |  |
<!-- /table -->

Each column counts entries, and the figures after "of" say what they are out of. A theorem with several clauses can have several entries. None of these figures counts an independent review or the owner's acceptance. The two strengths of Lean evidence are explained in the [index of Roman](../RG/README.md). What is still to write, and every fault found in print, is in [one list](gaps.md).

## What an entry claims

The rules are those of the [index of Roman](../RG/README.md#what-an-entry-claims). Three things are particular to this book:

1. **A claim about any category needs an atom about any category.** The same claim proved for sets or for groups counts as partial, and so does a step inside another proof.
2. **The book sets no exercises, but it often asks the reader something.** Such a place carries a question line. It counts as set only if a problem atom asks for all of it.
3. **The status describes the corrected mathematics** where the printed claim fails. The fault is recorded under "In print", with the atoms that correct it.

## Unit names

The numbers of definitions, theorems and categories run through the whole book, so these names carry no chapter.

| Name | Place |
|---|---|
| `S.d47` | Definition 47 |
| `S.t40` | Theorem 40 |
| `S.t16.2.epi` | one clause of Theorem 16 |
| `S.d3-star` | Definition 3*, the later restatement of Definition 3. The tickets write `S.d3*` |
| `S.c3.1` | the category C3, first direction |
| `S.n21.6.union` | an unnumbered place in §21.6, with a name of our own |

Pages are physical PDF pages, with the printed page number in brackets.

## Smith's words and ours

| Smith | Archē |
|---|---|
| Fork, co-fork | an arrow that makes two parallel arrows agree before, or after, composition |
| Corner, wedge | two arrows with a common target, two arrows with a common source |
| Point element | arrow from a terminal object |
| Separator | also called a generator elsewhere |
| ⟨⟨f, g⟩⟩ | ⟨f, g⟩, the arrow into a product with components f and g |
| Properly Cartesian closed | finitely complete with all exponentials |
| FinOrd | the category of finite ordinals and all functions between them |

## Changing the index

Edit the `chapter-*.json` files, and name each partial or missing unit once in [gaps.json](gaps.json). The pages beside them and the table above are generated. `expected` in each chapter lists the labels printed in it, and [edition.json](edition.json) holds the counts taken from the pages.

```sh
python3 tools/book_index.py --write
python3 tools/book_index.py --check
```
