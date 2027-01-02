# Notes on "Distances without names"

Written by Opus 5.6, 2 January 2027. Design: `fourier-transform` (on the base branch `claude/inquiry-uniform-fibres`).

## Sources

Opened on 2 January 2027.

| Sentence | Source | Read |
|---|---|---|
| Babinet | [Babinet's principle](https://en.wikipedia.org/wiki/Babinet%27s_principle) | page |
| Gabor 1948 | [Holography](https://en.wikipedia.org/wiki/Holography) | page. The Nobel Prize of 1971 is common knowledge |
| n points, n + 1 shadows: Rényi 1952 | [Alpers, Larman 1406.0781](https://arxiv.org/abs/1406.0781) | introduction as a search gave it. The proof in the text is the usual one |
| Cormack and Hounsfield, Nobel Prize 1979 | [nobelprize.org](https://www.nobelprize.org/prizes/medicine/1979/summary/) | not opened, common knowledge, as is Radon 1917 |
| Twelve talks between 60 and 108 kilohertz | common knowledge (the basic group of telephone systems), not opened | |
| Shechtman, April 1982, printed two years later, Nobel Prize 2011 | [Quasicrystal](https://en.wikipedia.org/wiki/Quasicrystal) | page |
| The integrals with seven factors | [Borwein integral](https://en.wikipedia.org/wiki/Borwein_integral) | page. The explanation with darts is arranged by us |
| No perfect ruler with five marks | [Golomb ruler](https://en.wikipedia.org/wiki/Golomb_ruler) | page states it. The proof by a negative strength is ours to write, not claimed as new |
| Twins among rulers, a fast method in December 2026 | [Turnpike Problem](https://mathworld.wolfram.com/TurnpikeProblem.html) | page. The paper itself (R.-D. Buhai) not opened |
| Bounds for the number of twins | [DIMACS TR 2002-37](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/2002/2002-37.html) | abstract as a search gave it |
| Fuglede: the plane, July 2026 | [arXiv 2607.15632](https://arxiv.org/abs/2607.15632) | abstract. A preprint |
| Fuglede on the line | [Fuglede's Conjecture](https://mathworld.wolfram.com/FugledesConjecture.html) | page |

The pair of rulers with 17 as the largest distance and the sets U and V are well known examples; both are recalculated in `check.mjs`.

## Theorems

| In the text | Atom | Comparison |
|---|---|---|
| The way back | `ana.transform.inversion` | linked; for Schwartz functions there. The text has continuous bounded functions, so its law is a claim of its own |
| A signal with bounded frequencies is known from its values at the whole numbers | `ana.transform.sampling` | linked |
| Equal spread of the multiples | `nt.approx.equidistribution` | linked; for intervals there, for means of a continuous function here. The step is part of the claim `golden-row` |
| A continuous function on the ring and its shares | `ana.fourier.unique` | linked |
| Transforms are continuous and tend to 0; not all such functions are transforms | `ana.transform.integrable`, `ana.transform.false-onto` | linked |
| The sum of strengths | `ana.transform.plancherel` | linked |

Everything else that no atom was found to hold is in `mathematics.yaml`.

Nothing is marked *On trust*. "Still open" is history with sources.

Left to others on purpose: going there four times, and the sum over the whole numbers (readings of this design); narrow and wide with a number (`uncertainty`); waves on a ring (`fourier-series`, `fourier-converge`).

## Sentences that date

"Still open": both parts. Look also whether the preprint on the plane has been confirmed.

## Checked, and not

`check.mjs` recalculates the rulers and their strengths, the slit, the hair, the disc, the shadows of polygons in all directions in small steps, a ghost, the golden row with 60,000 points, the integrals up to four factors, and the strength that would be negative for 5 to 199 antennas. No one but the writer has read the proofs, and no claim has a certificate yet.
