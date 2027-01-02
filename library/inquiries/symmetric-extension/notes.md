# Notes on "Three presses"

Written by Opus 5.6, 1 and 2 January 2027. Design `symmetric-extension`. A first draft in the sense of docs/quality: no second session has lifted it yet.

The four readings of this design show which permutations keep the equations, when there are as many symmetries as the degree, the tensor product, and a change of the base. The text takes one movement, x to 1 - 1/x, and follows it through real numbers, letters and remainders. It proves the count "at most the degree" and "exactly the degree over what stays" in a few lines, because it uses them.

The sentence for a friend: a field is symmetric if it does not matter which root one has.

Turned down as an opening: the four roots of X^4 = 2 (the reading opens with them), 2cos 40 and squaring (the reading, and the task `angles` beside this design). The button x^2 - 2 comes only in the third chapter.

## Sources

| Sentence | Source |
|---|---|
| Three constants for rounds of five numbers; the question whether for large N only 0 and -2 occur; infinitely many N | [Flynn, Poonen, Schaefer, Cycles of quadratic polynomials and rational points on a genus 2 curve](https://people.maths.ox.ac.uk/flynn/arts/art11.pdf), dated 20 September 1996, read: introduction, the question in section 4, table 2 |
| Nobody knows whether n^2 + 1 is prime infinitely often | [Landau's problems](https://en.wikipedia.org/wiki/Landau%27s_problems), opened on 2 January 2027: "As of 2026, all four problems are unresolved" |

The family t^3 - s t^2 + (s - 3) t + 1 is known from Daniel Shanks, "The simplest cubic fields", 1974, with other signs. The text does not say so, because we have seen only the abstract.

**This will date:** both points of "Still open". On 2 January 2027 a search found no announcement on primes n^2 + 1, and nothing in the list of contents of openai/math. Rounds of six *rational* numbers under x^2 + c are excluded by Stoll (2008) under a conjecture; a preprint of 29 December 2026 removes the condition. The text does not speak of this (`polynomial-choices` tells rounds of rational numbers).

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| A root may be replaced by another one | `fld.embeddings.one-root` | linked |
| Square of the product of differences | `fld.galois.cubic` | linked; the formula for the two other roots is proved here |
| One button for all | none that we found; near `fld.galois.theorem-90` | proved here |
| As many symmetries as the degree | `fld.galois.*` (Artin) | proved here for one generator |
| At most the degree | `fld.symmetry.torsor`, `fld.embeddings.count` | proved here |
| Degrees multiply | `fld.extensions.product-basis` | linked |
| Cross-ratio | `geo.infinity.cross-ratio` | linked |
| Larger field with the roots | `ring.splitting.family` | linked |
| p-th powers respect sums | `ring.characteristic.additive-power` | linked |

## On trust

Nothing. That only three constants occur for rounds of five is told as history with its source, and no argument uses it. The numbers 39,116, 66, 356,636 and 180 were counted by a program; `check.mjs` repeats the count up to 100.

## Checked, and not

`check.mjs` tests: the round, the family and its roots, the orders of all buttons with numbers from -6 to 6, the numbers u_n, the four stars, rings of equal sums up to 12, the formula for the other roots and the button 1 - 1/z for every equation up to 30, the names 0 and 6 and the names 1 and -5, the six cross-ratios, the rules for primes up to 700 with s = 1, 0, -1, rounds of squares for 17 values of t, the round of five, the tangent formula, and the values of s with a factor up to 3,000. Nobody has reviewed the mathematics independently, and no claim has a certificate. Chromium only.
