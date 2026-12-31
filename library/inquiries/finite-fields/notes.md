# Notes on "Arithmetic for few"

Written by Opus 5.6, 29 and 30 December 2026.

## Sources

Opened on 29 December 2026. The original papers of Costas, Gilbert, Singer and Wedderburn were not opened.

| Sentence | Source |
|---|---|
| Costas and Gilbert 1965, sonar, the construction with one walker | [Costas array](https://en.wikipedia.org/wiki/Costas_array) |
| No signal with 32 or 33 tones is known | Drakakis, [Open problems in Costas arrays](https://arxiv.org/abs/1102.5727), 2011 |
| Round tables only for powers of a prime, checked up to $2 \cdot 10^{10}$ | Gordon, [On difference sets with small λ](https://arxiv.org/abs/2007.07292), 2020, abstract. The result there is for all abelian groups |
| Wedderburn 1905 | [Wedderburn's little theorem](https://en.wikipedia.org/wiki/Wedderburn%27s_little_theorem) |
| Singer 1938 | The entry of his paper at [Crossref](https://doi.org/10.1090/S0002-9947-1938-1501951-4). The construction: [Difference set](https://en.wikipedia.org/wiki/Difference_set) |

The proofs are standard. That the largest gap of a round ruler gives a short straight one is known from Golomb rulers. The best lengths 6, 11 and 17 were found again by the search in `check.mjs`.

## On trust

Nothing in the main line. Reported without proof, with a link: the theorem of Bruck and Ryser, Wedderburn's theorem, the law of reciprocity for the last digits, the lemma of Gauss in the task `seventh` (atom `ring.content.criterion`), and the section "Still open". The estimate for the number of irreducible polynomials is derived in the text, and the exact formula is linked.

## Theorems

These atoms say something near to a claim of the text. Whether a certificate exists was not looked at for each.

| Claim | Atom |
|---|---|
| Only powers of a prime | `ring.multiple.field-size` |
| Remainders modulo an irreducible polynomial | `ring.splitting.quotient` |
| The account of irreducible polynomials | `nt.functions.irreducible-count` |
| One world for each power | `fld.power.one-field` |
| The walk | `grp.abelian.finite-subgroup-of-field-cyclic` |
| A round ruler | `comb.designs.difference-sets` |
| The golden ratio and Fibonacci (there only that $p$ divides $F_{p-1}$ or $F_{p+1}$, here the way back to $0, 1$) | `x.nt.frobenius.fibonacci` |
| $x^q = x$ | `fld.finite.quoted-power-identity` |
| Worlds in worlds | `fld.finite.divisors`, `fld.power.returning` |
| Rings and irreducible polynomials | `fld.power.orbit-polynomial` |
| Quaternions (there over a prime field, here over every finite field with an odd number of elements) | `fld.power.eg-no-finite-quaternions` |
| Every finite division ring is commutative | `ring.witt.wedderburn` |

## Neighbours

The six readings of the inquiry have the same subject. "Eight elements" takes all solutions of $x^q = x$ and finds a field; here one begins with an irreducible polynomial and has to know that there is one. "Beads on a ring" counts necklaces, "Steps that return" follows $x \mapsto x^p$; here both serve to see small worlds in a large one, and the text links to the first. "The price of a root" (inquiry adjoin) makes one field to order in a chapter. "A secret in shares" uses finite fields against errors, and the treatise on the horizon and "Nine players" have projective and affine planes. "Five cards" finds three places on a ring of seven whose differences are all different, as the zeros of a linear rule, and proves that they make a plane. Here this is done for every power of a prime, and the rule comes back in the task `rule` with a link. The slide rule with the list $Z$, the signals and the straight rulers are in none of them.

## Checked, and not

`check.mjs` tests the pieces and the numbers in the text, and goes through all tables for four signs. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and every piece was used at both widths. Safari, Firefox and a real phone were not tried. No proof has a certificate, and nobody outside this work has reviewed the mathematics.
