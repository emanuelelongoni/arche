# Notes on "Five days"

Written by Opus 5.6, 28 December 2026. Design: `coset-actions`.

## Sources

Opened on 28 December 2026, unless marked.

| Sentence | Source |
|---|---|
| Sylvester 1844, *synthemes* and *totals* | [his paper](https://zenodo.org/record/1431037), as search result |
| Two perfect shuffles of twelve cards: $7680$ orders | our calculation. The group is described by Diaconis, Graham and Kantor 1983, seen as search result (arXiv 1908.05128, 2304.01037) |
| Moulin: when a fair rule with one winner exists; the correction | [errata of Brandt, Conitzer and Endriss](https://staff.fnwi.uva.nl/u.endriss/pubs/errata/BrandtEtAlMAS2013-errata.txt). That the stricter condition concerns the primes up to $m$: core.ac.uk 287660569, as search result; the text claims and proves only that it is necessary |
| Kac 1966; Gordon, Webb and Wolpert 1992 | [Hearing the shape of a drum](https://en.wikipedia.org/wiki/Hearing_the_shape_of_a_drum), and the atom |
| No drums with smooth border known | [project description of the European Research Council](https://cordis.europa.eu/project/id/885707) |
| Corners can be heard | [arXiv 2012.06465](https://arxiv.org/abs/2012.06465), Theorem 1.1: a simply connected domain with piecewise smooth Lipschitz boundary and at least one corner does not have the tones of a bounded domain with smooth boundary |
| $95\,040$ orders by reversal and turned shuffle; Mathieu's group | our calculation; [arXiv 2611.03074](https://arxiv.org/abs/2611.03074), as search result. The year 1861 is from memory |
| Sims 1970 | [Schreier–Sims algorithm](https://en.wikipedia.org/wiki/Schreier%E2%80%93Sims_algorithm) |
| Positions of the cube of Rubik | from memory |
| Same group up to names: exponentially many steps | [arXiv 1904.10454](https://arxiv.org/abs/1904.10454), abstract. A search on 28 December found nothing faster for all groups |

Not told, because it is news of 2026 that settles the question which stood here first: Freedman and Lee, arXiv 2607.23423, a finite graph whose symmetries reach every point, without a symmetry, other than the identity, whose cycles all have the same length (a fixed point counts as a cycle of length one).

## Theorems

| Here | Atom | |
|---|---|---|
| Fifteen days, six schedules | `grp.small-simple.synthemes` | proved in the text |
| When two subgroups give the same action | `grp.actions.coset-actions-isomorphic-iff-conjugate` | linked |
| The normal subgroups for five or more things | `grp.permutations.normal-subgroups-of-sn` | linked |
| Subgroups of index $n$ | `grp.permutations.index-n-subgroups` | linked for $n = 6$; the case $n \ne 6$ is proved in the text |
| The two drums, and why they sound the same | `geo.drums.false-hear`, `geo.drums.transplant` | linked; the text proves the part on points and triples |
| The method of Schreier and Sims | `grp.permutation-groups.schreier-sims`, `grp.free.schreier-lemma` | linked; the lemma is proved in the text |

The older questions are not answered here: `table-of-marks` (the counts for all subgroups; the text only shows that the counts for single elements are not enough, with seven things and not with the group of four elements which it asks for), and `figures-from-a-group` (figures from two subgroups; the seven triples are given here as a list, without cosets).

## On trust

Nothing. Told as history: Sylvester, Moulin, Kac, Mathieu, Sims, the cube of Rubik.

## Checked, and not

`check.mjs` tests by numbers: days, schedules and what all $720$ moves do to them; the shuffles, the kept schedule, all orders reached; the count of couples for $n$ below $40$; fair rules by going through all situations for up to three proposals and seven voters and four proposals and three voters; the undecided lists of the piece; the drums with all $168$ moves; the sizes of the four packs, and the test of all $720$ orders of six couples; the eight ways.

Each piece was used by a script at 1280 and 390 pixels and brought to its goal by hand-written steps, in Chromium only.

Read again before this goes online: "Still open".
