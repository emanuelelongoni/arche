# Notes on "What a clock can know"

Written by Opus 5.6, 29 December 2026. GPT-6.3 Astra has reviewed it since 30 December 2026. Its reviews, and the writer's answers with the corrections, are on pull request #3519. No certificate has been written for the claims in `mathematics.yaml`.

## What it adds

The seven readings `dev.nt.remainders.*` each answer one question. This page follows one family of equations, $y^2 = x^3 + k$, from an empty search to a proof, and it uses what the readings teach as tools: powers with few values, sums over a whole clock, Warning's theorem. New beside the readings are the theorem that no clock forbids any equation of the family, the clock that depends on the solution, a full proof of Kemnitz's conjecture (the reading `selections` only quotes it), and remainders together with a size.

The nearest long pages are in pull request 2177. `diophantine` asks when one may stop searching. It names $y^2 = x^3 + 7$ in passing and gives its proof as a problem at the end. This page takes $11$ and a whole family, and it proves that no divisor can help, which `diophantine` only says. Its descent, its staircases of solutions and its numbers $y + \sqrt{-2}$ are not repeated. `fixed-points` has one of Warning's congruences as a last problem. Here the theorem for several polynomials is needed as a tool. `reciprocity` tells which primes divide $y^2 - 5$; here the main line needs only $-1$, and its proof takes three lines. The last exercise on $x^3 - 6$ also uses the law for $2$, by a link.

## Sources

Opened on 29 December 2026, unless something else is said. The articles of the encyclopaedia are not original sources.

| Sentence | Source |
|---|---|
| All $x$ for $k = 17$ | [OEIS A124439](https://oeis.org/A124439), seen in the search results only. The list up to $20\,000$ was computed anew in `check.mjs` |
| Book numbers: weights, $11$, thirteen digits since January 2007, $1$ and $6$ | [ISBN](https://en.wikipedia.org/wiki/ISBN) |
| Kemnitz 1983; what he knew; the proof | Christian Reiher, [On Kemnitz' conjecture concerning lattice points in the plane](https://arxiv.org/abs/1603.06161), read in full |
| Reiher a student and di Fiore at school, autumn 2003 | [Kemnitz's conjecture](https://en.wikipedia.org/wiki/Kemnitz%27s_conjecture) |
| Cole, 31 October 1903; Lucas 1876 | [Frank Nelson Cole](https://mathshistory.st-andrews.ac.uk/Biographies/Cole/) and [Lecture sans paroles](https://thatsmaths.com/2016/06/30/lecture-sans-paroles-the-factors-of-m67/), seen in the search results only. That he did not say a word is a story, and the text says "it is told" |
| Selmer 1951 | the atom `nt.places.selmer`, which cites Acta Mathematica 85 |
| Hall 1970, Elkies 1998, the weaker form | [Hall's conjecture](https://en.wikipedia.org/wiki/Hall%27s_conjecture). The example was computed anew |
| $9n - 8$ in space | Dongchun Han and Hanbin Zhang, [The Erdős–Ginzburg–Ziv constant of $\mathbb Z_n^3$](https://arxiv.org/abs/2611.25050), 18 November 2026, second version 10 December 2026, abstract and introduction |

**Look again before this goes online:** the preprint of Han and Zhang. As far as was seen it has not passed a review, and the text says "announced".

## Theorems

| In the text | Atom | Compared |
|---|---|---|
| Few values | `nt.remainders.power-classes` | the text says "at most $d$ others" and proves it; the atom says exactly which |
| One prime at a time | `nt.remainders.one-prime-power`, with `grp.products.crt-congruences` | the text says it for one equation |
| One digit more | `nt.padic.hensel` | the text proves the case of squares |
| The sum of all powers | `nt.modular.power-sum` | proved in the text |
| The number $1 + a^h$ | `nt.reciprocity.euler-criterion` | quoted by a link |
| Where minus one is a square | `nt.reciprocity.minus-one` | the text proves the direction it needs |
| Too many unknowns | `nt.modular.warning-count` | proved in the text |
| Hasse's bound | `nt.elliptic.hasse` | the atom counts one more point, so $p + 1$ there is $p$ here |
| $-1$ as four squares on every clock | `nt.remainders.eg-no-sign` | same argument |
| Legendre's theorem on $ax^2 + by^2 + cz^2 = 0$ | `nt.quadratic.ternary` | the atom speaks of symbols at all places; the text says it with clocks and real numbers, and shows why solutions on all clocks $p^e$, not all three divisible by $p$, are the same as a $p$-adic solution |
| When agreement is enough | `grp.products.crt-congruences` | proved in one line |

The others have no atom and are listed in `mathematics.yaml`.

## On trust

In the main line, each with a link or said openly: Euler's criterion, Hasse's bound, that there are more than $37\,000\,000\,000$ primes below $10^{12}$ (there are $37\,607\,912\,018$), Legendre's theorem on $ax^2 + by^2 + cz^2 = 0$, and Selmer's theorem. None of them is used in the proof of a law of the text except Euler's criterion. The last two problems of "Still open" report results that are not proved here: that nineteen points in space are enough for three, and that the solutions of $y^2 = x^3 + k$ in whole numbers can be found for each $k$.

## Checked, and not

`check.mjs` tests selected numbers of the text and selected sentences of the pieces, not all of them: no square $11$ more than a cube up to $x = 100\,000$; every clock below $200$ for every $k$; the count and its remainder for all primes from $5$ to $79$, and Hasse's bound there for $k \ne 0$; the family $M^3 - N^2$ for small $M$ and $N$; the congruences of Reiher's proof on random lists for $p = 3$ and $p = 5$; that nine points on the clock $3$ never avoid three; every single wrong digit in the sample book number, with X at the last place, and every exchange of two digits.

An Opus 5.6 subagent that had not written the page rederived every law, task and answer and compared the page with `diophantine`, `fixed-points` and the seven readings. Its findings were worked in: the opening with two equations, the order of the chapters, the step to $+16$, the sign in the proof for $11$, the table of counts for nine points. That check came before Astra's reviews.
