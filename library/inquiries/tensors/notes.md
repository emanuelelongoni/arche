# Notes on "A place for two"

Written by Opus 5.6, 2 January 2027. This is a first draft: no second session has lifted it yet.

## Sources

| Sentence | Source |
|---|---|
| Capacity of the ring of seven letters: 134,753 words, and the names | [arXiv 2607.21517](https://arxiv.org/abs/2607.21517), abstract read through a summary |
| 367 words, the bound 3.3177 | Polak and Schrijver, [arXiv 1808.07438](https://arxiv.org/abs/1808.07438), through a search; both numbers recalculated in `check.mjs` from 367 and from Lovász' formula |
| The manuscript of December 2026 | [arXiv 2612.33533](https://arxiv.org/abs/2612.33533), read through a summary. According to a search its bound depends on an estimate, so the text only says that it is announced |
| No method is known to find such a number in general; Lovász 1979 | [Shannon capacity of a graph](https://en.wikipedia.org/wiki/Shannon_capacity_of_a_graph), Wikipedia, read through a summary |
| Penrose's number of a net | [arXiv 1009.2446](https://arxiv.org/abs/1009.2446) and [arXiv 1708.00006](https://arxiv.org/abs/1708.00006), through a search. It is proved here |

From memory: Wootters, Zurek and Dieks 1982; Bennett and five others 1993; Spearman 1904; Harshman 1970 with the credit to Jennrich; Kruskal 1977; the title and year of Penrose's paper; Tait 1880; Appel and Haken 1976; Lucas 1878; what Shannon knew in 1956. Look at "Still open" again before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| Every bilinear map is linear on the place for two, and there is one such place | `lin.bilinear.exists`, `lin.bilinear.only-one` | linked and used |
| A basis of the place for two | `lin.multilinear.tensor-basis` | linked and used |
| No copy of a quantum state | `ana.quantum.no-cloning` | linked; the law here holds over every field |
| Teleportation | `ana.quantum.teleportation` | linked; the general step is calculated here |
| The trace, and the trace of a projection | `lin.bilinear.trace` | linked and used |
| Binomial coefficients digit by digit | `nt.modular.lucas` | linked; the form with tables is proved here |
| Products of maps | `lin.bilinear.maps` | linked and used |

The theorem of the four colours is told as history with a link. Nothing leans on it. That long words cannot pass the square root of five is proved here in full.

`mathematics.yaml` lists what no atom was found to hold.

## Not told here

The readings of the design tell the construction, the rank, maps as tensors, the polynomial of a sum of roots, and Dehn's cube and tetrahedron. Two people who have each chosen a root in secret stand in the reading `dev.fld.symmetry.tensor.one-coordinate-each`. Fast multiplication and boxes of numbers stand in `rank`, sets without three in a row in `polynomial-choices`, the rectangle with a whole side in three other inquiries, the pendulum in `same-everywhere`.

## Checked, and not

`check.mjs` tests by numbers: the two values for one toss; the tables of the three tests, and that on the steps of the sliders only one place fits; the sums over all permutations of up to six strings; Pascal's triangle by digits for the primes 2, 3 and 5; the sums over subsets for six elements and the way back; for four nets all colourings, Penrose's number and the sum over loops; the largest sets of safe words with two letters for five and six letters, and the sets for five and seven; the umbrella; the numbers in "Still open"; the clocks up to eight hours; the formulas for cubes and fourth powers. This proves none of the general statements.

The pieces were opened in Chromium at 1280 and 390 pixels, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
