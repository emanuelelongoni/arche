# Notes on "The closed box"

Written by Opus 5.6 in the night from 29 to 30 December 2026.

The question of the design is "How does one find the group of an equation without its roots?" The page asks what lies behind it: how one gets to know a group that nobody can see. The question of the design is answered from "Numbers without names" on.

## Sources

Opened on 30 December 2026.

| Sentence | Source |
|---|---|
| Galois describes the group by a table with one row for each root of the irreducible equation for $V$; the same average proves that what the group keeps is rational | [Mémoire sur les conditions de résolubilité](https://fr.wikisource.org/wiki/%C5%92uvres_math%C3%A9matiques/7), Lemmas II and III, Proposition I |
| The memoir was refused in 1831 and printed in 1846 | [Galois theory](https://en.wikipedia.org/wiki/Galois_theory) |
| Frobenius: each pattern as often as in the group; Chebotarev 1922 | [Chebotarev density theorem](https://en.wikipedia.org/wiki/Chebotarev_density_theorem) |
| Dummit's polynomial of degree 6 for all quintics, and that it goes back to Cayley's | Abstract of [Solving solvable quintics](https://www.ams.org/journals/mcom/1991-57-195/S0025-5718-1991-1079014-X), and [Resolvent](https://en.wikipedia.org/wiki/Resolvent_(Galois_theory)) for Cayley. The factored form for $x^5 + ax + b$ was found here by calculation. "Try sextic" proves it, and `check.mjs` tests it with approximate roots; it is not claimed to be new |
| $M_{23}$: Mathieu 1861 and 1873, five groups, the order | [Mathieu group](https://en.wikipedia.org/wiki/Mathieu_group) |
| The equation of degree 23; how the group was proved: even, $M_{23}$ or $A_{23}$, sets of five and four, $p = 411000011$, $N = 411207463$, the bounds | [arXiv 2608.08538](https://arxiv.org/abs/2608.08538), version of the authors' page, Sections 1.4, 3.6 and Appendix A, read. Look again before release |
| Van der Waerden 1936, Bhargava's proof | [arXiv 2111.06507](https://arxiv.org/abs/2111.06507), abstract; "to appear in Annals of Math" |
| The inverse question is open; Shafarevich; the sporadic groups | [Inverse Galois problem](https://en.wikipedia.org/wiki/Inverse_Galois_problem) |

The definition of the group by equations between the roots, and the table, are Galois's in substance. The formula for the roots with $F'$ is an interpolation formula of the kind Lagrange used. The proof of the equation of the six stars by three special equations follows a proposal of the review by GPT-6.3 Astra. The proof that a prime shows an element, with letters $u_i$ and the comparison of $m$ on both sides, is of the kind that van der Waerden's book is known for (not opened); the step "Try match", which needs only the number of factors and the symmetry in the letters, was worked out here and is not claimed to be new.

## On trust

Nothing in the main line. What it takes from the library is linked at its place, and what a reader has to bring stands at the head of the text. From calculus the text uses the intermediate value theorem and the theorem of Rolle, for real roots. Reported without proof: Chebotarev and Frobenius on frequencies, the theorem on formulas for prime degree (linked), $M_{23}$ and the bound of Weil, van der Waerden and Bhargava, the open question.

## Theorems

These atoms say something near to a claim of the text. Whether a certificate exists was not looked at for each.

| Claim | Atom |
|---|---|
| Symmetric polynomials | `fld.equation.symmetric` |
| A good choice of the $c_i$; the table | `fld.equation.galois-table` |
| Pictures of an expression, and when a rational value is enough | `fld.equation.resolvent` |
| A prime shows an element | `fld.equation.prime-shows-element` |
| Whole values; an element of prime order | `nt.approx.rational-root`, `grp.actions.cauchy` |
| $x^4 + 1$ factors modulo every prime | `fld.equation.everywhere-reducible` |
| The discriminant and even permutations | `fld.inverse-galois.discriminant` |
| Prime degree and radicals | `fld.inverse-galois.prime-degree` |
| The average of kept things | `grp.actions.orbit-counting` |
| Every group over some field | `fld.inverse-galois.symmetric`, part (b) |

## Neighbours

The six readings of the inquiry answer: which values are known, one root from another, one expression as a question, the quartic by its cubic, a prime by letters in front of the roots, the table for cube roots. The page proves the theorem on symmetric polynomials and the table in other ways, and the theorem on primes with letters as in "two-discs", but without a map from the ring that the complex roots generate to a field of characteristic $p$: the factors of $m$ are compared on both sides, and after the reduction the $p$th power is applied to their coefficients. What it adds: if what one has seen does not generate the whole finite group, the subgroup that it generates leaves out at least half; drawings and the twelve that no drawing with arrows shows; the three divisions as pairs of lines through four points; the six double stars and all groups for five places that carry each place to each other one; two polynomials with the same degrees of factors for every prime greater than $3$ (at $3$ the degrees with their multiplicities differ); how the group $M_{23}$ was recognised in 2026. It leaves the fields in between to "Look-alikes", which uses $x^5 - x - 1$ and $x^4 + 8x - 12$. The old inquiry "What does the smallest field with all roots reveal?" lets the reader count roots modulo primes as an experiment at the end; here the statement is explained and the button is proved.

## Checked, and not

`check.mjs` tests the pieces and the numbers in the text: all $30$ groups of shuffles of four places, all $4096$ drawings, the pairs of lines, the irreducible factors of $F$ for the three equations of the piece (for each way to divide the values of a proposed factor into two parts it tests the part with the first value), the chance to stop too early for all $30$ groups by a finite recurrence in floating point, the polynomials $m$ and $k$ of the proof for the primes, the patterns of primes against the groups, the equation of the six stars for eight pairs $(a, b)$ with complex roots, the number of squares of each kind on the map of $12100$ equations. The tests of factors and of the equation of the six stars use approximate numbers. They are spot checks and no proofs. For the eight dark squares of the map with $a \ne 0$ the patterns of the primes below $500$ are compared with the predicted box, and none is found that the box does not have. The full boxes, the products and the line $a = 0$ are not compared in this way.

Why the map is right. A rational value of $\Theta$ is whole. For $|a| \le 60$, $|b| \le 100$ and $|y| > 1500$ the left side of the equation of the six stars is at least $0.92^4|y|^6$ and the right side at most $3125 \cdot 100^4 \cdot 1.12|y|$, so all whole solutions are found. `check.mjs` tests that each solution used is simple, so the box keeps a double star. For $a = 0$ this solution is $y = 0$: there the equation is $y^6 = 3125b^4y$, and $0$ is simple because $b \ne 0$. If in addition the discriminant is a square, the box has $5$ or $10$ elements. It has $10$: the derivative $5x^4 + a$ has at most two real zeros, so there are at most three real roots, and the mirror is a shuffle of order $2$ in the box. A product with a factor $x^2 + ux + v$ has $w = \frac bv = 2uv - u^3$ with $|v|, |w| \le 100$, so $|u| \le 20$. For $a = 0$ and $b$ not a fifth power the polynomial is irreducible: by Gauss a factor $x^d + \dots$ with $1 \le d < 5$ would have a whole number as its last coefficient, with the absolute value $|b|^{d/5}$, since each root has the absolute value $|b|^{1/5}$. So for each prime the exponent in $b$ times $d$ would be divisible by $5$, hence the exponent too, and $b$ would be a fifth power. So the box carries each root to each other one, and the law of the five places applies. The box has $20$ elements: it keeps a double star, and the discriminant $3125b^4$ is not a square, so the box has a shuffle that is not even, and with $5$ or $10$ elements it would have none.

All chapters were opened in Chromium at 1280 and 390 pixels, and every piece was used and brought to its goal at both widths. Not checked: the mathematics by an independent reviewer from outside, and no Lean.
