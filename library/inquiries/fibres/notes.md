# Notes on "Equally often"

Written by Opus 5.6, 28 December 2026. Design: `fibres`.

## Sources

Opened on 28 December 2026.

| Sentence | Source |
|---|---|
| Erdős 1965, more than a third without sums; no larger share, 2014 | [Eberhard, Green, Manners](https://arxiv.org/abs/1301.4579), Annals 180 (2014): found by **search** with its abstract |
| $\frac n3 + c\log\log n$, preprint of 12 February 2025 | [Bedert](https://arxiv.org/abs/2502.08624), abstract. Look again before this goes online: is it published, is there a better bound? |
| Bertrand 1889, three answers | [Bertrand paradox](https://en.wikipedia.org/wiki/Bertrand_paradox_(probability)). There also Jaynes 1973, who argued as we do that the circle must not matter |
| Buffon, 1733 and 1777 | [Buffon's needle problem](https://en.wikipedia.org/wiki/Buffon%27s_needle_problem) |
| Barbier 1860, bent wire and constant width | [Barbier](https://en.wikipedia.org/wiki/Joseph-%C3%89mile_Barbier): **search** |
| Freivalds, 1977 | [Freivalds' algorithm](https://en.wikipedia.org/wiki/Freivalds%27_algorithm) |
| Von Neumann's two tosses | [Fair coin](https://en.wikipedia.org/wiki/Fair_coin) |
| The two conditions of Coven and Meyerowitz, 1998 | [their paper](https://arxiv.org/abs/math/9802122): **search**. In December 2026 a search found papers on special cases and on generalised tilings (arXiv 2411.03854, 2611.13593), none that settles it |

The puzzle of the jailer and that of the last seat are told in many places. No source was looked for, and the text names none.

## Theorems

| Here | Atom | |
|---|---|---|
| Sets without sums | `ana.finfourier.sum-free` | same statement, same idea of proof |
| Carried piles, what equal piles demand | `grp.order.uniform-fibres` | the count for equal fibres is part 2 there |
| Rules that respect products | `grp.actions.orbit-stabiliser-bijection` is nearest | claim |
| At most half | `grp.cosets.lagrange` | follows from it, our proof needs less |
| Buffon's stick | `geo.integral.buffon` | same statement, also for all curves of finite length |
| No other way of measuring lines | `geo.integral.line-measure` | linked, statement read on 28 December 2026 |
| A circle's width for its length | `geo.curves.barbier` | same statement for borders of finitely many smooth pieces |
| The test of a calculator | `comb.boolean.linearity` | linked, statement read; only for rows of zeros and ones |
| Random chords | `geo.integral.false-bertrand` | same subject |

All other statements are in `mathematics.yaml`, without a certificate so far.

## Checked, and not

`check.mjs` tests by numbers: both dice for random weights, the piles modulo 13, the tables for $p = 2, 3, 5$, the circles up to $p = 19$, all choices of seven hours, both shuffles for three to five cards and $n! \nmid n^n$ up to 39, all paintings of the inner disc, the sum-free thirds for random lists, the jailer's plan, all plans for two, three and four squares, the chance of a missed mistake, the broken calculator for every $x$, the three rules for chords at four places of the small circle, the average number of crossings for three figures, and the problems. That the peel of thick slices is the sum of thin ones is argued and not calculated.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Nothing is taken on trust.
