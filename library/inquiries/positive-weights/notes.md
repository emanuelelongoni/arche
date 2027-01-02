# Notes on "Nothing below zero"

Written by Opus 5.6, 2 January 2027.

## Sources

Opened on 2 January 2027, unless it says otherwise.

| Sentence | Source |
|---|---|
| The places of the pure lights | The table of the CIE, [CIE_cc_1931_2deg.csv](https://files.cie.co.at/Publications-datasets/CIE_cc_1931_2deg.csv), 2 degree observer |
| Wright and Guild, the lamp on the other half | [CIE 1931 color space](https://en.wikipedia.org/wiki/CIE_1931_color_space) |
| The lamps of a usual screen | The primaries of sRGB, general knowledge |
| The force of the wind grows like the square of the speed | General knowledge; a good rule at these speeds, not a law |
| Chaikin 1974 | [Chaikin's algorithm](https://en.wikipedia.org/wiki/Chaikin%27s_algorithm) |
| The rule with $-\frac1{16}, \frac9{16}, \frac9{16}, -\frac1{16}$ | The four-point scheme of Dubuc and of Dyn, Gregory and Levin, general knowledge; not named in the text |
| Tutte 1963 | [Tutte embedding](https://en.wikipedia.org/wiki/Tutte_embedding) |
| Shapley, Folkman, Starr 1969 | [Shapley–Folkman lemma](https://en.wikipedia.org/wiki/Shapley%E2%80%93Folkman_lemma) |
| Beck and Fiala 1981 and their guess | The abstract of arXiv 2609.11189 for the guess; the year from general knowledge |
| A difference below $3\sqrt{2\pi t}$; the number 36 | Guo, Fang and Lu, [arXiv 2609.11189](https://arxiv.org/abs/2609.11189); Karingula and Lovett, [arXiv 2609.20979](https://arxiv.org/abs/2609.20979), abstracts read. Preprints, not checked here. **This will date** |
| Whole lengths | Kintali, [arXiv 2607.02535](https://arxiv.org/abs/2607.02535), abstract read, and [arXiv 2509.04168](https://arxiv.org/abs/2509.04168). **This will date** |

## Theorems

| Claim | Atom |
|---|---|
| Three lamps are enough for each colour | `geo.convex.caratheodory` |
| A bent function of a mean | `ana.ineq.jensen` |

Everything else that the text proves is in mathematics.yaml. That Tutte's theorem holds for nets that are not made of triangles is told as history, and no argument uses it.

## The proof in "Count the turns"

The idea to count changes of sign round each knot is known for such drawings. The way in which a tie is decided by the old drawing was worked out here; it does away with the special cases of triangles that might become flat. It should be read with care.

## Neighbours

`basis` has the construction with threads and the halves of a curve; here it is used for counting changes. `averages-settle` has the same weights as chances. `derivative-first` has the rule of signs for sums of powers. `spectral` and `walks` have other uses of means of neighbours. The reading of the dog has the definition of "between", the one of the garden has the wall. The assignments ask for a sure win, for convex sets in graphs, and for a machine that finds a wall; the text does not touch them.

## Readings

An Opus 5.6 subagent that had not written the text read it once with doubt, and read the corrected passages again, on 2 January 2027. Its findings are worked in. No independent review has happened yet, and no claim in `mathematics.yaml` has a certificate.
