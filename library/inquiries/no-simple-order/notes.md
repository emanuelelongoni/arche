# Notes on "Only a number"

Written by Opus 5.6, 2 January 2027. Design: `no-simple-order`.

"Simple" means simple and not commutative from the second paragraph on. The text says so, and `mathematics.yaml` repeats it in every claim.

## Sources

Opened in December 2026 or January 2027, unless marked "search" or "memory".

| Sentence | Source |
|---|---|
| Sylow 1872, Burnside 1904 and 1911, Feit and Thompson 1963, 255 pages | memory |
| 2328 groups with 128 elements | memory |
| Dornhoff, *Simple groups are scarce*, 1968 | Proc. Amer. Math. Soc. 19, 692 to 696, as cited by Erdős; the paper itself was not opened |
| The way to split the numbers | [Erdős 1974](https://www.renyi.hu/~p_erdos/1974-27.pdf), pages 197 and 198. He uses a theorem of de Bruijn where the text multiplies out a product. |
| How fast the share falls | [Li 2026](https://arxiv.org/abs/2606.24872), a preprint; its author says that a Lean proof exists, which we have not run |
| 56 simple groups below a million, not commutative | memory |
| Schottenfels 1900 | search: Annals of Mathematics (2) 1, pages 147 to 152 |
| The only coincidences among the sizes | search: [Groupprops](https://groupprops.subwiki.org/wiki/There_are_at_most_two_finite_simple_groups_of_any_order); the number 4 585 351 680 is that of the groups with $q = 3$ and three, calculated again |
| The Monster, Griess and Thompson's formula | [Wikipedia](https://en.wikipedia.org/wiki/Monster_group) |
| Brauer and Fowler 1955 | memory; the theorem is in the library |
| Three and four different primes | [Zhang and Shi 2020](https://link.springer.com/article/10.1007/s41980-019-00350-z), section 1; the finite list in [Keller and others](https://arxiv.org/abs/2407.06595), Lemma 1.4; [OEIS A364004](https://oeis.org/A364004) |
| Squares | Newman, Shanks and Williams, Acta Arithmetica 38 (1980), not opened; [Wikipedia](https://en.wikipedia.org/wiki/Newman%E2%80%93Shanks%E2%80%93Williams_prime), OEIS A088165 |
| What a check by Lean does not settle | [Buzzard, 12 November 2026](https://xenaproject.wordpress.com/2026/11/12/and-the-proof-is-checked-in-lean/) |
| The proof by Axiom, 27 October 2026 | [their proof map](https://cfsg.axiommath.ai/), [their page](https://axiommath.ai/research/the-enormous-theorem-formalized/) and [the code](https://github.com/AxiomMath/CFSG) |

**Look again before this goes online:** "Still open", all three paragraphs, above all whether somebody has repeated the check of the proof by Axiom or read its definitions; and the manuscript by Li.

## Theorems

| Here | Atom | |
|---|---|---|
| A large prime | `grp.sylow.index-below-p` | proved again |
| Half of it, twice an odd number | `grp.extensions.normal-two-complement-for-cyclic-sylow`, `grp.classification.twice-odd-index-two` | proved again |
| The smallest prime | `grp.extensions.cyclic-sylow-smallest-prime` | linked, used in one task |
| Three primes | `grp.sylow.order-pqr` | proved again |
| Few things | `grp.sylow.simple-embeds-in-alternating`, `grp.classification.simple-order-filters` | proved again |
| Two primes, one of them once | contained in `grp.solvable.burnside-paqb` | proved by overlaps, without characters |
| None below 60; only 60 and 168 up to 200 | `grp.sylow.no-simple-below-60`, `grp.classification.simple-up-to-200` | linked |
| Two thirds at one stroke | `nt.elementary-primes.smooth` | linked |
| The same number twice | `grp.linear.same-order-not-isomorphic`, `grp.linear.psl-simple` | linked, one half proved in another way |
| A common part of 25 elements | `grp.sylow.sylow-intersection-normaliser` | linked, used in one task |
| The middle; the number from its parts | `grp.zoo.dn-two-involutions`, `grp.small-simple.order-formula` | proved again for two classes |
| Endless | `grp.permutations.finitary-alternating-group-simple` | proved again |
| The rest | no atom found | `mathematics.yaml` |

History only, and no argument leans on it: Feit and Thompson, the list of all simple groups with what follows from it (56 below a million, never three with the same number), the Monster, and that the groups of tables with four rows are simple, and the exact speed of the curve.

Told in readings and therefore only linked: the first sieve step by step, the one group with 60 elements, the one with 168, 144 and 180 by hand, Burnside's two primes, Brauer and Fowler.

## Checked, and not

`check.mjs` tests: the first test on all numbers up to 200 and the counts up to a million, every later reason on the 22 numbers, the orders of all elements of $L$ by going through all tables with determinant 1, the orders among the even permutations of eight things, all 150 pairs with their middles, the sums of class sizes, and the estimates for a few values.

The counts of the piece `share` are computed, not proved. In the piece `bag` the draws are made with the shares of the two groups, not with the groups themselves.

No certificate, no independent review. Chromium only.
