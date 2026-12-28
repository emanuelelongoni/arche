# Notes on "Every drawing has a twin"

Written by Opus 5.6, 27 December 2026. Design: `constructible`.

## Sources

Opened on 27 December 2026. No original paper or book of the persons named was opened. What is said of them comes from the texts named here.

| Sentence | Source |
|---|---|
| A famous argument with a photograph, about the centre of a circle, has a gap; the points that somebody else puts down | [Shen, Hilbert's Error?](https://arxiv.org/abs/1801.04742). It speaks of the centre of a circle, not of the middle of a segment, and quotes the argument as published by Cauer after Hilbert |
| Leslie credits the circle to Carlyle, edition of 1817 | [Carlyle circle](https://en.wikipedia.org/wiki/Carlyle_circle) |
| Wantzel 1837, first proofs for the cube and the angle | [MacTutor, Wantzel](https://mathshistory.st-andrews.ac.uk/Biographies/Wantzel/) |
| Gauss's diary, 30 March 1796 | [Gauss's diary](https://en.wikipedia.org/wiki/Gauss%27s_diary), [MacTutor, 30 March](https://mathshistory.st-andrews.ac.uk/Miscellaneous/messages/03-30/). As a student: [MacTutor, Gauss](https://mathshistory.st-andrews.ac.uk/Biographies/Gauss/) |
| The theorem on polygons is of Gauss and Wantzel; the known primes | [Constructible polygon](https://en.wikipedia.org/wiki/Constructible_polygon) |
| Beloch 1936 | [Hull, Solving cubics with creases](https://www.bamo.org/sfmtc-stuff/cubic.pdf) |
| Poncelet 1822, Steiner 1833 | [Poncelet–Steiner theorem](https://en.wikipedia.org/wiki/Poncelet%E2%80%93Steiner_theorem) |
| $2^{2^k}+1$ is not a prime for $5 \le k \le 32$ | [Fermat number](https://en.wikipedia.org/wiki/Fermat_number) |
| Infinitely many primes with only $2$ and $3$ in $p-1$ expected, not proved | [Pierpont prime](https://en.wikipedia.org/wiki/Pierpont_prime) |
| The marked ruler: $11$ corners possible, $23$ impossible, $25, 31, 41, 61$ open | [Benjamin and Snyder, abstract](https://doi.org/10.1017/S0305004113000753) for $11$; [Neusis construction](https://en.wikipedia.org/wiki/Neusis_construction) for the rest |

"Archimedes is said to have" is the usual attribution, taken from [Angle trisection](https://en.wikipedia.org/wiki/Angle_trisection). The open questions should be looked at again before this goes online.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`. "Same" means: the statement was read beside ours by the writer. No certificate was compared.

| Here | Atom | Compared |
|---|---|---|
| A ruler alone cannot halve | `geo.constructions.ruler-only` (a), `geo.constructions.invariant` | same world; the atom makes "for every position" precise with open sets |
| The figure with the parallel, read backwards | `geo.constructions.parallel` | the backward reading is the same |
| Carlyle's circle | `geo.constructions.carlyle` | same |
| Two circles need one square root | `fld.reach.one-root` | same |
| What can be reached | `fld.draw.criterion` | same |
| Equations cannot tell twins apart; cubic equations | none looked for by name | our proof with the third solution uses no degrees |
| The degree is a power of two | `fld.draw.required` | same; our proof multiplies by twins instead of counting degrees of fields |
| The cube; whole degrees | `fld.draw.order`, `x.fld.reach.small-angles` | same |
| The alley | `fld.reach.eg-ladders`, `fld.reach.quartic-test` (b) | the test is general, ours is done for one equation |
| If some $\theta$ is a fraction | `fld.reach.quartic-test` (a) | same; our proof uses reachable complex numbers and no Galois theory |
| The equation of a corner | `ring.roots.cyclotomic-prime-power` | same, there also for powers of $p$, which we need for $p^2$ |
| $17$ corners | `geo.constructions.seventeen` | same numbers; the atom uses a fourth circle, and we use $D = \frac{C-1}{C+1}$ |
| Which polygons can be drawn | `geo.constructions.gauss-wantzel` | same |
| A fold solves cubic equations | `geo.constructions.origami` | same; our derivation uses the two middles |
| Nothing beyond three | `fld.reach.fold-degree` | ours is about the place $P'$, the atom about the slope |
| Which polygons can be folded | `fld.reach.fold-polygons` | ours only for prime numbers |
| The trisection of Archimedes | `geo.constructions.marked-ruler` | ours for $\alpha < 90°$ |
| One coin is enough | `geo.constructions.poncelet-steiner` | same; other axes, and the root from the line at $\frac{a-1}{a+1}$ |
| What a stick cannot do | `fld.reach.totally-real` | same |

Quoted in the text without a proof: the theorem of Gauss on whole coefficients (in the task `eisenstein`), that some number $g$ runs through all remainders (linked), and, marked *On trust*, that $\pi$ solves no equation with fractions.

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `nt.transc.values`.

## Checked, and not

`check.mjs` tests by numbers: the figure with the parallel in both directions, the world with $\sqrt2$, calculating with parallels, Carlyle's circle, pentagon and star, the cubic equations and that no whole number solves them, the alley, the three ways to make pairs with their cubic equation, all counts for $17$ and $13$ corners, the eight stars, the fold, Archimedes, coin and stick, and the closing problems. Each piece was used by a script at 1280 and 390 pixels and brought to its goal by hand-written steps, and every chapter was opened with all answers unfolded, in Chromium only.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
