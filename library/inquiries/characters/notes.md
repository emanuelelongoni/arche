# Notes on "Back in order"

Written by Opus 5.6, 27 December 2026. Design: `characters`.

## Sources

Opened on 27 December 2026, except where it says otherwise.

| Sentence | Source |
|---|---|
| The four fundamental vibrations of methane, 2917, 1534, 3019, 1306, with one, two, three, three motions, and which are inactive in the infrared | [NIST Chemistry WebBook, methane](https://webbook.nist.gov/cgi/cbook.cgi?ID=C74828&Mask=800), after Shimanouchi 1972. It says that the second was observed through its coupling with the fourth, so "inactive" holds in the approximation of the text |
| Nine values for methane with two heavy atoms, between 1033 and 3013 | [NIST Chemistry WebBook, CH2D2](https://webbook.nist.gov/cgi/cbook.cgi?ID=C676551&Mask=800) |
| 46 different modes of $C_{60}$ | [arXiv cond-mat/9402033](https://arxiv.org/pdf/cond-mat/9402033), "the 46 distinct modes allowed by group theory" |
| Dedekind's factors for commutative groups, his example with three cards around 1886, the letter of 1896, Frobenius's solution within a few months | [K. Conrad, The origin of representation theory](https://kconrad.math.uconn.edu/articles/groupdet.pdf), sections 3 and 4. The papers of Dedekind and Frobenius were not opened |
| The counting of products of two rows: no picture known, and the conjecture that there is none | [I. Pak, What is a combinatorial interpretation?](https://arxiv.org/pdf/2209.06142), section 9, Conjecture 9.1: not in #P. "In an exact sense" stands for this |
| Brauer's first problem | [arXiv 2407.20854](https://arxiv.org/pdf/2407.20854), introduction, which states it for algebras: which are group algebras? For complex numbers this is the question of the text. That it is still open was seen in a **search** only |

The text says only that the lemma has its name from Issai Schur, not that he was the first to find it. The two open questions should be looked at again before this goes online.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`. Their statements were read. No certificate was compared.

| Here | Atom | |
|---|---|---|
| What a trace is made of | `grp.extensions.character-values` | same; ours leaves out the case of equality with another number than the dimension |
| The average | `grp.extensions.fixed-space-dimension` | same |
| Everything falls into simple parts | `grp.extensions.maschke-over-real-or-complex` | same, over the complex numbers |
| A rule that is blind to the moves | `grp.extensions.schur-nonzero-intertwiner-is-isomorphism`, `grp.extensions.schur-endomorphisms-are-scalars` | same, over the complex numbers and in finite dimension |
| Perpendicular | `grp.extensions.character-orthogonality`, `grp.extensions.character-determines-representation` | same |
| As many rows as kinds | `grp.chars.group-algebra` | same; our proof does without the algebra |
| The number of a kind | `grp.chars.central-character` | same, without the claim about whole numbers |
| The ways back | `grp.rows.many-factors` | the case of equal classes and the product 1. The atom has the example with four cards too |
| Averages of the powers of the cards in place | no atom looked for | |
| The ace | no atom looked for | |
| Four pitches, six, nine; the football | no atom looked for | |
| The same table | `grp.extensions.false-character-table-determines-group`, `grp.chars.square-roots` | same example |
| Sixty turns | `grp.rows.eg-table-a5` | the dimensions and the row of space |
| All rows from one | `grp.rows.one-faithful-row` | the atom asks only that the representation is faithful; ours that the entry is the dimension only at 1, which is the same |
| A large determinant | no atom looked for | that the factors cannot be divided further is not claimed |

Nothing is marked "On trust". Taken without proof: that small vibrations are governed by a linear rule and that a pitch is an eigenvalue of it; the measured values.

## Checked, and not

`check.mjs` tests by numbers: the kinds and the lines between them, the ways back for all four sorts of steps up to seven steps by counting through all orders, the table, the only two solutions of the piece `table`, both matrices of all 24 moves, the averages of powers for up to five cards, the 24 turns of the cube with their diagonals, faces, corners and edges, the rules on the die and on the corners, the ace, the springs of methane for many strengths with no, one and two heavy atoms, the lists of its fifteen dimensions, the averages over squares, the numbers of the icosahedron, and the determinant for three cards.

Each piece was used by a script at 1280 and 390 pixels and brought to its goal, and the pictures were looked at. Chromium only.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
