# Notes on "Carried along"

Written by Opus 5.6, 2 January 2027. Design: `complements`.

## Sources

Opened on 2 January 2027, unless marked "search" or "memory". Of papers the abstract was read.

| Sentence | Source |
|---|---|
| Siteswap, Paul Klimek 1981 | [Wikipedia](https://en.wikipedia.org/wiki/Siteswap) |
| Bob Hummer 1946 | [arXiv 2308.02684](https://arxiv.org/abs/2308.02684) |
| Hall 1952; Buhler, Eisenbud, Graham, Wright 1994; Ehrenborg, Readdy 1996 | memory |
| Lehmer 1949 (told 1951), Hull and Dobell 1962 | memory |
| Dead ends | [arXiv math/0309344](https://arxiv.org/abs/math/0309344), title and authors |
| Prime tricks | [arXiv 1508.05296](https://arxiv.org/abs/1508.05296), [2603.17284](https://arxiv.org/abs/2603.17284) |
| Graham's order | [arXiv 2612.02209](https://arxiv.org/abs/2612.02209); search: 2602.15797, 2610.34424 |

**Look again before this goes online:** "Still open", both paragraphs.

## Theorems

| Here | Atom | |
|---|---|---|
| Carried along | `grp.products.multiplication-from-semidirect` | same statement, proved again |
| Remember by a rule | `grp.products.split-iff-section` | same statement, proved again |
| Complements of the even rearrangements | `grp.products.eg-complements-of-an-in-sn` | try evenodd |
| The lamplighter's group, and a part that needs infinitely many | `grp.wreath.eg-lamplighter` | try finitely |
| $p$ divides $x^p - x$ | Fermat's theorem, in the cluster `cosets` | another proof, by counting tricks |
| Coprime moduli | `grp.products.crt` | used in try together |
| The rest | no atom found | `mathematics.yaml` |

History only, and no argument leans on it: Hall's theorem for rows of any length, "Still open".

## Checked, and not

`check.mjs` tests by brute force: the rule for rows of three numbers up to 8, the balls in the air, Hall's theorem for short rows, the number of tricks and the cards both ways, two tricks one after the other, the exchanges, all states of packets of 2, 4 and 6 cards, the law on a single ring for all moduli up to 48, and the lamplighter's way home against a search of all states up to 13 moves from home.

No certificate, no independent review. Chromium only.
