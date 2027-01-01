# Notes on "Nothing to find"

## Sources

| What the text says | Source | Opened |
|---|---|---|
| Hilbert published the theorem on zeros in 1893 | as in the reading `dev.ring.zeros.reason.eight-and-nine`; *Über die vollen Invariantensysteme*, Math. Annalen 42 | search |
| The degree for a chain of implications is nearly the best possible | S. Buss, T. Pitassi, *Good degree bounds on Nullstellensatz refutations of the induction principle*, J. Comput. System Sci. 57 (1998) 162-171 | abstract, through a search |
| A drawing that cannot be made in the plane decides whether actions help; players can win every time with a suitable entangled state and suitable measurements. For example, number the cards $1$ to $4$, let both use the nine signed permutation matrices of the actions, and take the state $\frac12\sum_j e_j\otimes e_j$. Each matrix $M$ is orthogonal, so $M\otimes M$ keeps the state, and the two signs in the common box agree | A. Arkhipov, arXiv:1209.3819 | abstract page |
| The same theorem, stated as on the page | arXiv:2205.04645 | abstract, by a reader |
| Mermin used such a table in 1990 | N. D. Mermin, Phys. Rev. Lett. 65 (1990) 3373; the table as such through the entry "Peres-Mermin square" of MathWorld, which also names Peres 1990 | search |
| No program decides whether wishes can be fulfilled by actions | W. Slofstra, arXiv:1606.03140, J. Amer. Math. Soc. 33 (2020) | abstract page |
| The same in finite dimension | W. Slofstra, arXiv:1703.08618 | abstract page |
| Hilbert's tenth problem has no program | entry `logic.diagonal.mrdp`, which holds the theorem and the names | yes |
| The years 1900 and 1970 for this problem | not in the entry | no source opened |
| Fractions | The main claim is a preprint of October 2026 published by OpenAI, *Hilbert's tenth problem over the rational numbers*, not opened. The page says "a preprint" and does not name the author, because a page says nothing about AI; the owner may decide otherwise. $27$ unknowns: Z.-W. Sun, arXiv:2610.20691, version 5 of 7 December 2026 | abstract page. **Look again before this goes online.** |

In Slofstra's papers the wishes are called binary linear system games, and actions on any set correspond to an element $J\ne1$ of the solution group.

## Which entry of the library holds what

| On the page | Entry |
|---|---|
| Hilbert's theorem on zeros | `ring.comm.weak-nullstellensatz`, for all algebraically closed fields. The page proves it for the complex numbers in another way. |
| Real numbers | `logic.real.positivstellensatz`, part (a), with the inequalities $f_j\ge0$ and $-f_j\ge0$. All products in which some $\pm f_j$ occurs are multiples of it. |
| No program for whole numbers | `logic.diagonal.mrdp` |
| $2$ and $2\sqrt2$ | `ana.quantum.bell`, `ana.quantum.tsirelson` |
| Three houses and three wells, five points joined | `comb.graphs.k5` |
| A polynomial that is nowhere negative and no sum of squares | `x.logic.real.motzkin` |

The sentence that a complex solution of equations with fractions can be replaced by one among algebraic numbers: `ring.zeros.finite-fields.proof`, step 3.

No entry was found for the laws "Signs", "Adding up", "Finite puzzles", "Reason or ghost" and "No reasons for whole numbers". They are proved on the page.

Told without proof: Arkhipov's theorem and the theorems of Slofstra. No task leans on them. The mirror paragraph and one line of the final answer rest on Slofstra's first theorem, which is cited. The rough idea under Arkhipov's theorem is only an idea. The task "mirror" supposes that there is no program; Slofstra proved it.

## What was checked

`check.mjs` tests by numbers: all signs for the table and the star, all trees for the party, the ghost for five and seven people with every product, the actions of each row and each column in all six orders, all pairs of actions, all $32$ states of the cards that can be reached, the identities with squares (the polynomial of degree $4$ with its remainder, the four cards, the product of two sums of two squares, the three people), the vector that reaches $2\sqrt2$, the remainders up to $400$, and the pigeons for two holes.

Not checked by a machine: the general proofs. No certificate exists for any claim.
