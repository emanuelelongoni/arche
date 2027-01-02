# Notes on "So many small steps"

Written by Opus 5.6, 2 January 2027. This is a first draft: no second session has lifted it yet.

## Sources

| Sentence | Source |
|---|---|
| The circle found by accident | item 149 of [HAKMEM](https://www.inwap.com/pdp10/hbaker/hakmem/hacks.html), 1972, read through a summary |
| Paul, ions, a share of the Nobel Prize in 1989 | [Quadrupole ion trap](https://en.wikipedia.org/wiki/Quadrupole_ion_trap), read through a summary |
| Four groups | Baake and Sumner, [arXiv 2311.02596](https://arxiv.org/abs/2311.02596), abstract opened |
| The question in quantum physics is hard | Cubitt, Eisert and Wolf, [arXiv 0908.2128](https://arxiv.org/abs/0908.2128), abstract opened |

From memory: Kingman's paper of 1962 and that the condition for two groups is attributed there to Kendall; that one changes the speeds and then the places when one calculates planets; magnets in accelerators; that banks and biologists ask the question of the two counts. Look at "Still open" again before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| The only motion with a linear law, the exponential of a sum if the two commute | `ana.ode.exponential` | linked and used |
| The determinant | `ana.ode.determinant` | linked; proved here for two rows from the tiny steps |
| The exponential of a sum in general | `ana.ode.false-sum` | linked |
| Steps in turn, and steps backwards, for unbounded laws | `ana.semigroups.products` | linked; for tables proved here |
| Heat | `ana.semigroups.heat` | linked |
| Complex logarithms | `ana.ode.logarithm` | linked |
| A basis for symmetric tables | `lin.spectral.real-spectral` | linked and used |

That all derivatives of $e^{-1/x^2}$ at 0 are 0 is linked to Wikipedia and told in `derivative-first`.

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers: the ways of three, four and six dogs and the four dogs from any places; tiny steps, determinants and steps in turn for random tables; the circle; Pascal's triangle; slopes from values; the moves of the chair; going round for random tables; the area; the saddle for many times; two counts; the steps in the rod. This proves none of the general statements.

The pieces were opened in Chromium at 1280 and 390 pixels, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
