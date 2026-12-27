# Notes on "Forbidden primes" (draft, paused on 27 December 2026)

Written by Opus 5.6. Design `reciprocity`. The text is a first draft: not yet read again, no number in it tested by a script, no piece built, no `math.js`, `check.mjs` or `style.css`.

## The pieces that the text calls for

| Piece | What it does |
|---|---|
| `values` | choose $x^2-5$, $-3$, $-2$; next $x$; the factors are collected in a table of primes, sorted by remainders on division by a number that the reader chooses (10, 3, 12, 8, ...) |
| `table` | odd primes against each other; press a field and see it with its mirror image; order by size or with the primes $4k+3$ first |
| `shuffle` | $n$ cards, multiplication by $a$, strings, crossings counted, sign |
| `deal` | $m \times n$ cards (3 by 5, 3 by 7, 5 by 7): by rows, by columns, along the diagonal; the sign and the crossings of each way |
| `stairs` | $s_n(a)$ brought down with three moves, beginning with 1001 and 9907 |
| `suspects` | a number, and which primes find out that it is not a square |
| `corners` | polygon with 5, 7, 11, 13 corners and signs; a prime $q$ moves the corner $t$ to $qt$ |
| `cubes` | like `values`, for $x^3-3x+1$ and $x^3-2$ |

## To look at again

- Wording: "Now gather nothing and deal nothing again", "the one of the falling to the left", "a square neither for $3$ nor for $5$", and the end of the paragraph on $x^2-5$ in the chapter on dealing.
- Without a source so far: Gauss's birthday, and "in private".
- An unreviewed manuscript of autumn 2026 claims a much better bound for the first nonsquare ([entry](https://vibemathed.com/problem/vinogradov-least-quadratic-nonresidue)). The text says "in the textbooks". Look again before it goes online.

## Sources opened on 27 December 2026

| Sentence | Source |
|---|---|
| Euler, Legendre, Gauss, 8 April 1796, golden theorem, six proofs and two more, over 240 published | [Quadratic reciprocity](https://en.wikipedia.org/wiki/Quadratic_reciprocity) |
| Zolotarev 1872 | [Zolotarev's lemma](https://en.wikipedia.org/wiki/Zolotarev%27s_lemma) |
| The dealing of cards is Matthew Baker's form of Zolotarev's proof (not named in the text yet) | [Baker](https://mattbaker.blog/2013/07/03/quadratic-reciprocity-and-zolotarevs-lemma/) |
| Solovay and Strassen 1977, half of the choices | [the test](https://en.wikipedia.org/wiki/Solovay%E2%80%93Strassen_primality_test) |
| $x^3-2$, $u^2+27v^2$, Gauss, remainders exactly for commuting symmetries, Langlands | [Dalawat, Splitting primes](https://arxiv.org/abs/1007.4426) |
| Bound for the first nonsquare | [Quadratic residue](https://en.wikipedia.org/wiki/Quadratic_residue) |
| No polynomial of degree two or more is known to have infinitely many prime values | [Bunyakovsky conjecture](https://en.wikipedia.org/wiki/Bunyakovsky_conjecture) |

## Atoms to compare

`nt.reciprocity.half`, `euler-criterion`, `zolotarev`, `minus-one`, `two`, `reciprocity` (`proof-dealing-cards`), `jacobi` (`proof-dealing-cards`), `jacobi-symbol`, `local-global-square`, `gauss-sum-square`, `least-nonresidue`; `nt.mutual.shuffle`, `perfect-shuffle`, `euler-form`, `deceiver`, `ending-nine`; `nt.frobenius.quadratic`, `x.nt.frobenius.fibonacci`. Still open from "Nothing between 0 and 1": the atoms marked "to be compared" in its notes.
