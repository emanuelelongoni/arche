# Notes on "Two ropes"

Written by Opus 5.6, 29 December 2026. Design `division`.

The four readings of this design tell Euclid's algorithm, two coins, unique factorisation, congruences and Euler's theorem. The text does not repeat them. It asks what the quotients and the remainders decide in a game, for two ropes, on a circle of beats, for a loaf of bread, and with three coins, where they do not decide enough.

## Sources

Opened on 29 December 2026.

| Sentence | Source |
|---|---|
| Cole and Davie, 1969, the game and the golden ratio | [Jones and Ohlinger, Fibonacci Quarterly 2024](https://www.fq.math.ca/Papers/62-1/jones05082023.pdf), introduction and section 2. The original was not opened |
| Conway with four people, two ropes and a bag | [Tom Davis, Conway's Rational Tangles](http://www.geometer.org/mathcircles/tangle.pdf) |
| Conway's theorem 1970, a proof with colourings | [Kauffman and Lambropoulou, On the classification of rational tangles](https://arxiv.org/abs/math/0311499) |
| Reidemeister 1927 | [Reidemeister move](https://en.wikipedia.org/wiki/Reidemeister_move), which also names Alexander and Briggs, 1926 |
| Seven leap years in nineteen, the rule with 7y + 1 | [Hebrew calendar](https://en.wikipedia.org/wiki/Hebrew_calendar) |
| Bjorklund's pulses, Toussaint 2005, the tresillo | [Toussaint, The Euclidean algorithm generates traditional musical rhythms](https://cgm.cs.mcgill.ca/~godfried/publications/banff.pdf) |
| Fibonacci 1202, 5/121, odd pieces | [Greedy algorithm for Egyptian fractions](https://en.wikipedia.org/wiki/Greedy_algorithm_for_Egyptian_fractions), [Odd greedy expansion](https://en.wikipedia.org/wiki/Odd_greedy_expansion) |
| Three coins: Curtis 1990, Kannan 1992 | [Coin problem](https://en.wikipedia.org/wiki/Coin_problem). Curtis, Math. Scand. 67 (1990), 190 to 192, is cited in this sense by several papers; the original was not opened |
| Erdős and Straus 1948, tested up to 10^17 | [Erdős–Straus conjecture](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Straus_conjecture) |

**This will date:** "Still open". On 29 December 2026 several papers of 2026 on 4/n were found. One (arXiv 2602.11774) claims a proof; a paper of August 2026 (arXiv 2608.24035) still calls the question open. Read again before going online.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| The last number of the game | `nt.division.euclid` | there the remainders of the algorithm, here every play |
| Two coins | `nt.division.coins` | linked; proved here once more from the clock |
| Numbers on the ropes | `top.knots.colouring`, `top.knots.diagram` | those are for closed curves; here the four ends are held |
| The same number, the same ropes; who wins; the even pattern; the pieces; three coins | none that we found | proved here |

"The same number, the same ropes" is about ropes in space. The claim `ropes-words` holds its algebraic part. That the movements of a box give the relations is shown in the text in words (tries over and six). "Different numbers, different ropes" is stated for the three moves on paper, so that it does not lean on Reidemeister's theorem, which is told as history.

## On trust

Nothing.

## Checked, and not

`check.mjs` tests: the rule of the game against a search through all plays up to 119; the numbers of the ropes against the numbers at the ends for 400 words of chance; the pictures that are drawn against the numbers; all patterns on up to 14 places; the largest pieces for all fractions with denominators below 60; the rule for two pieces; the clock for six sets of coins and neighbouring coins. The pieces were used by a script at 1280 and 390 pixels and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
