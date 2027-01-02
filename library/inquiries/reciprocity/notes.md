# Notes on "Forbidden primes"

Written by Opus 5.6, 27 December 2026. Design `reciprocity`.

## Sources

Opened on 27 December 2026. The original papers were not opened.

| Sentence | Source |
|---|---|
| Euler and Legendre conjectured the law; Gauss, 8 April 1796, the golden theorem, eight proofs, more than two hundred today | [Quadratic reciprocity](https://en.wikipedia.org/wiki/Quadratic_reciprocity) |
| Zolotarev 1872 | [Zolotarev's lemma](https://en.wikipedia.org/wiki/Zolotarev%27s_lemma) |
| The proof told with cards | [Matthew Baker](https://mattbaker.blog/2013/07/03/quadratic-reciprocity-and-zolotarevs-lemma/) |
| Solovay and Strassen 1977, at least half of the choices | [the test](https://en.wikipedia.org/wiki/Solovay%E2%80%93Strassen_primality_test) |
| $x^3-2$ and $u^2+27v^2$, Gauss; a remainder decides exactly if the symmetries commute; Langlands in the 1960s | [Dalawat, Splitting primes](https://arxiv.org/abs/1007.4426) |
| The bound for the first nonsquare, a little more than $p^{0.152}$ | [Quadratic residue](https://en.wikipedia.org/wiki/Quadratic_residue) |
| No polynomial of degree two or more is known to have infinitely many prime values | [Bunyakovsky conjecture](https://en.wikipedia.org/wiki/Bunyakovsky_conjecture) |
| The bound with $(\ln p)^2$, and the two proofs announced | [Quadratic residue](https://en.wikipedia.org/wiki/Quadratic_residue) for the bound of Ankeny. [Banks](https://arxiv.org/abs/2612.09198), an account of the proof by Alpöge and Claude; [Hassanat](https://arxiv.org/abs/2612.08225), on the review that has begun; [the second proof](https://github.com/openai/math/blob/main/lean/docs/384.md), scope of the formal version, with a [report on two independent runs](https://onthewire.ai/article/openai-says-it-has-proved-the-extended-riemann-hypothesis-and-two-independent-ru). Abstracts, scope and report read, on 28 December 2026. **This will date** |

**This will date:** the bound for the first nonsquare. An unreviewed manuscript of autumn 2026 claims a much better one ([entry](https://vibemathed.com/problem/vinogradov-least-quadratic-nonresidue)), so the text says "in the textbooks". Look again before the text goes online.

## Theorems and atoms

Read beside the atom's statement on `claude/inquiry-uniform-fibres`, not beside its certificate.

| Here | Atom | Difference |
|---|---|---|
| Half of the remainders are squares, only one sign | `nt.reciprocity.half` | none that matters |
| The sign as a power | `nt.reciprocity.euler-criterion` | none; the proof here goes through the shuffle |
| Squares and shuffles | `nt.reciprocity.zolotarev`, `nt.mutual.shuffle` | none |
| The sign of $-1$ and of $2$ | `nt.reciprocity.minus-one`, `nt.reciprocity.two`, `nt.mutual.perfect-shuffle` | here for every odd $n$ at once; the same count $\frac{n^2-1}8$ |
| The law of reciprocity | `nt.reciprocity.reciprocity` with `proof-dealing-cards`, `nt.reciprocity.jacobi` | the same three layouts; the second has the formula for odd numbers without a common factor, as here |
| Signs for numbers that are not primes | `nt.reciprocity.jacobi-symbol`, `nt.reciprocity.false-jacobi-square` | there defined by the prime factors, here by the shuffle; the task `blocks` shows that it is the same |
| The columns | `nt.mutual.euler-form` | there also: opposite remainders for $4a$ give the same answer |
| A test with a coin | none found by a search | |
| Every prime can be deceived by a product | `nt.reciprocity.false-root-modulo-every-prime` | same idea |
| Nobody deceives every prime | `nt.reciprocity.local-global-square`, `x.nt.mutual.deceiver` | none |
| Infinitely many primes find it out | `nt.frobenius.density` | there half of the primes, by analysis; here only infinitely many, by the law |
| $g^2 = p^*$ | `nt.reciprocity.gauss-sum-square` | there over any suitable field, here with complex numbers |
| A prime turns the polygon | `nt.frobenius.quadratic` | same idea; here without Galois groups |
| $x^3-3x+1$ | none found by a search | |
| Primes that end in nine | `x.nt.mutual.ending-nine` | none |
| Factors of $2^p-1$ | `x.nt.reciprocity.mersenne` | none |
| Fibonacci numbers | `x.nt.frobenius.fibonacci` | none |
| The first nonsquare | `nt.reciprocity.least-nonresidue` | none |

## On trust

Nothing. That no list of remainders decides for $x^3-2$ is proved in `nt.dedekind-zeta.no-list`, and Gauss's rule with $u^2+27v^2$ in `nt.finite-equations.two-is-a-cube`. Both have a certificate, and the text links them.

Told as history, with the source in the text, and no argument leans on it: Ankeny, the first nonsquare under a general Riemann hypothesis ([Quadratic residue](https://en.wikipedia.org/wiki/Quadratic_residue)).

Quoted besides: that there is a prime with every possible remainder (not used), that the symmetries of the zeros of $x^3-2$ are all shuffles of three things, and what stands under "Still open".

## Checked, and not

`check.mjs` tests the numbers in the text and what the pieces say. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and the pieces were used by a script at both sizes. The writer read the text once more from the first line to the last. Nobody has reviewed the mathematics independently, and no Lean certificate was written for it. Safari, Firefox and a real phone were not tried.
