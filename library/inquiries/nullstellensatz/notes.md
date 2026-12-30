# Notes on "Nothing to find"

## Sources

| What the text says | Source | Opened |
|---|---|---|
| Hilbert published the theorem on zeros in 1893 | as in the reading `dev.ring.zeros.reason.eight-and-nine`; *Über die vollen Invariantensysteme*, Math. Annalen 42 | search |
| The degree for a chain of implications is nearly the best possible | S. Buss, T. Pitassi, *Good degree bounds on Nullstellensatz refutations of the induction principle*, J. Comput. System Sci. 57 (1998) 162-171 | abstract, through a search |
| A drawing that cannot be made in the plane decides whether actions help; players with entangled particles win every time | A. Arkhipov, arXiv:1209.3819 | abstract page |
| Mermin used such a table in 1990 | N. D. Mermin, Phys. Rev. Lett. 65 (1990) 3373; the table as such through the entry "Peres-Mermin square" of MathWorld, which also names Peres 1990 | search |
| No program decides whether wishes can be fulfilled by actions | W. Slofstra, arXiv:1606.03140, J. Amer. Math. Soc. 33 (2020) | abstract page |
| The same in finite dimension | W. Slofstra, arXiv:1703.08618 | abstract page |
| Hilbert's tenth problem, 1900 and 1970 | entry `logic.diagonal.mrdp` | yes |
| Fractions, October 2026, 27 unknowns | Z.-W. Sun, arXiv:2610.20691, version of 7 December 2026 | abstract page. **Look again before this goes online.** |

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

No entry was found for the laws "Signs", "Adding up", "Finite puzzles", "Reason or ghost" and "No reasons for whole numbers". They are proved on the page.

Told without proof, and no argument leans on it except in the last sentence of the star: Arkhipov's theorem. The theorems of Slofstra are used in the task "mirror" and in the text round it.

## What was checked

`check.mjs` tests by numbers: all signs for the table and the star, all trees for the party, the ghost for five and seven people with every product, the nine actions in every order, the identities with squares, the vector that reaches $2\sqrt2$, the remainders up to $400$, and the pigeons for two holes.

Not checked by a machine: the general proofs. No certificate exists for any claim.
