# Notes on "Nothing more than asked"

Design `best-solution` (#4b4f9e), lane `analysis`. Written by Opus 5.6, 27 December 2026. 8 chapters, 36 tasks, 7 pieces, 2 passages on trust.

## The line of the text

A fire on a board ends in the same way in every order, because the end is the smallest quiet set. Then the question which wishes have a smallest fulfilment ("if and then", not "or"), and a plan for four students and four hospitals that is best for all students at once. In the fourth chapter solutions can no longer be compared by size, and "lies in" becomes "there is exactly one translation". The numbers are the best walk. After that the definition works: polynomials (an equation that holds for whole numbers holds in every commutative ring), the best invariant of peg solitaire, the group of the homophones, and a group known from two sides. The last chapter says when a best solution must exist and when there is none.

The readings of the design tell the same with other examples: whole euros, commuting pairs, the best commutative quotient. The clocks are there too (`no-best-clock`), and here in one task.

## Theorems and the nearest atoms

Titles and statements were compared, no certificates. The atoms are those of `claude/inquiry-uniform-fibres`.

| Here | Atom | Difference |
|---|---|---|
| The end of a fire, the number of matches, the rectangles, the cube | none found | Proved here. |
| If, and then | `cat.universal.closure` (b), `x.cat.universal.closure-operators` | The atoms have the step from intersections to smallest sets, for all sets. The equivalence with the rules, for finitely many lamps, has no atom that was found. |
| Smallest set with differences, the common divisor | not looked for by name | Proved here. |
| Everybody at once | `comb.order.stable` | The atom has (a) existence and (b) the best place. That every order of asking ends in the same plan is added here. |
| The worst for the hospitals, combining two plans | `comb.matchings.stable` | (c) and (a) of the atom. |
| Four lists without a stable plan | none found | Proved here. |
| There is only one | `cat.universal.unique`, `cat.universal.initial` | The same, told for "solutions of a task". |
| The numbers as the best walk, (a), (b), (c) | `cat.numbers.unique`, `cat.numbers.induction`, `cat.numbers.peano`, `cat.numbers.predecessor` | The atoms are for categories, here for sets. |
| Letters | `ring.free.universal` | The atom is for one letter over any ring. Here several letters with whole coefficients. |
| Proved for whole numbers, proved for all | `ring.poly.identity` | The atom is the step from values to coefficients. The step to all commutative rings is made here. |
| Cayley's equation | `lin.charpoly.cayley-hamilton` | The same statement, another proof. |
| The world with i, and clocks | none found | Proved here. |
| The last peg | `comb.games.solitaire` | The same. That the two colourings are a best observation has no atom. |
| All 26 letters are silent | none | The theorem of Mestre, Schoof, Washington and Zagier. |
| Six words, every word twice | `grp.free.von-dyck` (named by `grp.free.free-burnside-group`), `grp.foundations.exponent-two-abelian` | Proved here by hand. |
| When solutions can be combined | `cat.universal.best-quotient` (a) | The atom takes quotients of one group. Here the solution is built for letters and rules. |
| No best finite group | `cat.universal.false-finite` | The same idea, with one marked element. |
| No best decided world | `cat.universal.false-free-field` | The same idea for another task. |
| Sand, 1 − ba, a world with one half | none found | Proved here. |

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `grp.undecidable.novikov-boone`, `grp.geometric.exponent-three`, `grp.geometric.exponent-four`.

Told as history, with the source in the text, and no argument leans on it: Marshall Hall 1957, exponent 6 ([Burnside problem](https://en.wikipedia.org/wiki/Burnside_problem), title and year of the paper).

The numbers of closure systems for six and seven lamps are quoted as well, without the mark; those for one to three lamps are counted in `check.mjs`.

## Sources, opened on 27 December 2026

| Sentence | Source |
|---|---|
| Gale and Shapley 1962 | [Stable marriage problem](https://en.wikipedia.org/wiki/Stable_marriage_problem) |
| Young doctors: 1952, the students' complaint, 1997, the small difference | [National Resident Matching Program](https://en.wikipedia.org/wiki/National_Resident_Matching_Program) |
| Dedekind 1888, Peano 1889 | [Peano axioms](https://en.wikipedia.org/wiki/Peano_axioms) |
| Cayley 1858, Frobenius 1878 | [Cayley–Hamilton theorem](https://en.wikipedia.org/wiki/Cayley%E2%80%93Hamilton_theorem) |
| The game under Louis XIV, Bergholt 1912, Beasley 1964 | [Peg solitaire](https://en.wikipedia.org/wiki/Peg_solitaire) |
| The homophones, and the languages of the two proofs | [Mestre, Schoof, Washington, Zagier 1993](https://people.mpim-bonn.mpg.de/zagier/files/exp-math-2/fulltext.pdf), read whole. All 26 pairs are theirs. |
| Novikov 1955 | [Word problem for groups](https://en.wikipedia.org/wiki/Word_problem_for_groups) |
| Burnside 1902, n = 3, 4, 6, Novikov and Adian 1968 | [Burnside problem](https://en.wikipedia.org/wiki/Burnside_problem) |
| n = 5 is unknown | [Donoso-Echenique, Silva 2026](https://arxiv.org/abs/2608.20472), introduction read |
| The numbers of closure systems, seven lamps in 2010 | [OEIS A102896](https://oeis.org/A102896) |

For eight lamps a search in December 2026 found no number. The text says only that.

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say: fires in random orders, all quiet sets on a board of 16 fields, all collections of sets for up to three lamps, stable plans for random lists, the solitaire solution in the piece, the 26 pairs in their order. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and all pieces were used by a script at both widths. No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
