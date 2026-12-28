# Notes on "Four numbers in a circle"

Written by Opus 5.6, 28 December 2026. Design `first-rings`.

One idea carries the text: an element of a ring is a machine that respects sums, and one asks what it forgets and what it does not reach. The readings on cancelling, on inverses and on the sum that stops are linked and not retold. That $x^3 = x$ for all $x$ makes a ring commutative is an older question of this inquiry and stays out.

## Sources

Opened on 28 December 2026. The papers of Moore, Myhill, Kervaire, Milnor and Wielandt themselves were not opened.

| Sentence | Source |
|---|---|
| Ducci; Ciamberlini and Marengoni 1937; the start $1, q, q^2, q^3$ | [MathWorld](https://mathworld.wolfram.com/DucciSequence.html), [Ducci sequence](https://en.wikipedia.org/wiki/Ducci_sequence) |
| Garden of Eden, Tukey, Moore 1962, Myhill 1963, small examples in Life | [Garden of Eden](https://en.wikipedia.org/wiki/Garden_of_Eden_(cellular_automaton)) |
| Müller and Babbage | [Difference engine](https://en.wikipedia.org/wiki/Difference_engine) |
| Bernoulli's sum of tenth powers and the half of a quarter of an hour | [Bernoulli number](https://en.wikipedia.org/wiki/Bernoulli_number); the number itself is calculated in `check.mjs` |
| Hamilton, the question of the children, 16 October 1843 | [History of quaternions](https://en.wikipedia.org/wiki/History_of_quaternions) |
| Dimensions 1, 2, 4, 8, Kervaire and Milnor 1958 | [Division algebra](https://en.wikipedia.org/wiki/Division_algebra) |
| Kaplansky's question on $ab = 1$, OpenAI's construction, Jaikin-Zapirain's note | [arXiv 2611.08268](https://arxiv.org/abs/2611.08268), the text itself |
| Something times something in group rings without elements of finite order | [arXiv 2610.17662](https://arxiv.org/abs/2610.17662), the abstract |

**This will date:** the two paragraphs under "Still open". Both constructions are preprints of October and November 2026 and were not peer-reviewed. Look again before the text goes online.

Without a source: that Babbage's and Müller's tables were used by sailors, and that $PQ - QP = c$ is the law of place and momentum (common knowledge).

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Cancelling and dividing in a finite ring | `ring.cancel.finite-sides` | here by counting the forgotten |
| The sum that stops | `ring.divisors.geometric-inverse` | the same sum |
| Bernoulli numbers | `ana.gamma.bernoulli` | there all $B_n$ and the formula, here the first five |
| $AB - BA = 1$ for tables | `lin.charpoly.commutator` | here also the clocks with $p$ hours |
| $PQ - QP = 1$ and sizes | `ring.lie.wintner` | there operators on normed spaces, here a ring with a size |
| Dimensions 1, 2 and 4 | `ring.noncomm.frobenius` | quoted; the commutative case is proved here |
| Splitting of real polynomials | `ana.complex.fundamental-algebra` | linked |

The game of differences, the pasts of a row, the count for Life and the odd dimensions have no entry that we found.

## On trust

Nothing. Kervaire and Milnor's theorem, Moore's and Myhill's theorems in general, Kaplansky's theorem in characteristic zero and the two constructions of 2026 are told as history, with who, when and source, and no argument leans on them.

## Checked, and not

`check.mjs` tests the numbers in the text and what the pieces say: the game for all starts with two and four small numbers, for 300 starts with eight, and starts without an end for eight other sizes; the pasts for each rule; the exchange of the two blocks in Life on 200 random surroundings; the formulas for sums; the sorted words against the machines themselves; the tables for $p = 2, 3, 5, 7$; the flat boxes. The pieces were used by a script at 1280 and 390 pixels, and the goals were reached and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
