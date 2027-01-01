# Notes on "Taking turns"

Written by Opus 5.6, 29 December 2026. It is the long page to the seven readings of the inquiry `baire`.

## Sources

Opened on 29 December 2026. The articles of the encyclopaedias are not original sources. The papers of Osgood, Baire, Hausdorff, Banach, Oxtoby, Fekete, Pál, Ackermann, Erdős and Rényi, Rado, Sierpiński, Cohen, and Martin and Solovay were not opened.

| Sentence | Source |
|---|---|
| Mazur's question in the Scottish Book, Banach's answer of 4 August 1935, no proof printed by him; Oxtoby 1957 | [Banach–Mazur game](https://encyclopediaofmath.org/wiki/Banach-Mazur_game) |
| Osgood 1897 for the line, Baire 1899, Hausdorff 1914 for complete spaces | [Baire category theorem](https://en.wikipedia.org/wiki/Baire_category_theorem) |
| Fekete's series, reported by Pál in 1914 | [Universal Taylor series](https://en.wikipedia.org/wiki/Universal_Taylor_series) |
| Ackermann 1937, Erdős and Rényi 1963; the drawings with digits and with primes | [Rado graph](https://en.wikipedia.org/wiki/Rado_graph) |
| Sierpiński 1918 | [Spaces which cannot be written as a countable disjoint union of closed subsets](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/spaces-which-cannot-be-written-as-a-countable-disjoint-union-of-closed-subsets/D24FAD263DF49239740F1A548826CA1B), abstract and list of references |
| It is not known for any named digit, such as $7$, whether it occurs infinitely often in the decimal digits of $\pi$ | [arXiv 2403.16761](https://arxiv.org/abs/2403.16761), section 1.1 |
| Martin's axiom, with sizes in between | [Martin's axiom](https://en.wikipedia.org/wiki/Martin%27s_axiom) |

The year 1963 for Cohen's method was seen only in the results of a search. Schmidt's games of the 1960s in the assignment `ruler` are named from memory, not from an opened source.

## On trust

Nothing in the main line. Named without a proof, each with an atom: Weierstrass on polynomials, Gauss on reciprocity, Dirichlet on primes, the theorem that puts remainders together, the share of the digits with probability $1$ (the atom speaks of length, and the text says why independent throws of a fair die give the same), the list of the roots of polynomials, and the three sentences on axioms (Gödel, Cohen, Martin). That the consistency of the usual axioms is assumed is said in the text. That a smaller collection *can* fill everything under other axioms is neither claimed nor excluded.

## Theorems

Titles and statements of the atoms were read. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| Baire's theorem | `top.most.baire` |
| A plan against a set of reals, with intervals | `logic.games.banach-mazur`. The law "What a plan is worth" is the same theorem for rows of digits, and it is proved in the text for them |
| Obliging drawings are all the same | `logic.models.random-graph` |
| The queue | `logic.models.dense-orders` |

The other claims of the text are listed in `mathematics.yaml`, all without a certificate.

## Neighbours

- The seven readings prove Baire's theorem in the plane and use it: for bounds, for limits of functions, for a function some derivative of which is zero at each point, for chance, for functions without a slope. The long page asks another question: what one of two players can force. It proves the theorem in one task, and only the walk into the dust comes in both, for the stick here and for a function in "name a point".
- The old long text `choice` has a game with lamps and a switch as well, and shows by two boards at once that neither player has a plan. Here the same fact follows from the theorem on plans.
- The game with thin sets was an assignment of this inquiry (`moves`). Its main part is now solved in the text, so another assignment, `ruler`, has taken its place.

## Checked, and not

`check.mjs` tests by numbers: the list of the fractions and that each of my turns rules out the first one that is left; the eight digits $0.51505150$; the digits of the root; that a row which comes out of a game follows the plan at each of my turns; that my arrows never change an arrow of the reader, close all chains and add a ring of each length up to the number of the turn; the rings of the roots; that the drawing with the digits is obliging for 40 pairs of groups, and that joining primes does not depend on the order; partners for seven points; the first terms of a series that at more than two thousand points, both ends among them, comes within $\frac1{10}$ of three curves, with two different numbers of points, and of four curves that jump between the heights $1$ and $-1$ or until the search ends; the gaps in the stick. It proves none of the general statements.

In the drawing with two sides the piece looks for a partner only up to a bound. In 13 of the 60 games that `check.mjs` plays with its fixed random choices a partner lies above it, and the piece says so. This is no probability for the games of a reader. The piece with the series looks at the sums only at its points and proves nothing between them. It stops at the power $x^{4000}$ and says so. How many curves it can follow before that depends on the curves.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and every piece was used at both widths. That was the first version. After the corrections of 30 and 31 December every piece was opened again at both widths, and the series, the stick and the drawing with two sides were used. Safari, Firefox and a real phone were not tried.
