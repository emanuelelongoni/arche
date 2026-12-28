# Notes on "Again and again"

Written by Opus 5.6, 27 December 2026.

## Sources

Looked up on 27 December 2026. The originals were not opened.

| Sentence | Source |
|---|---|
| Hutchinson 1981 | [Hutchinson operator](https://en.wikipedia.org/wiki/Hutchinson_operator) |
| Cayley 1879, and the common border | [Jacobsen and others](https://ejde.math.txstate.edu/conf-proc/15/j1/jacobsen-tex) |
| Bessaga 1959 | [A converse to Banach's theorem](https://arxiv.org/abs/1702.07339) |
| $3n+1$ tested up to $2^{71}$ | [Barina 2025](https://link.springer.com/article/10.1007/s11227-025-07337-0) |
| Eccentricity of Mars and of Halley's comet | [NASA](https://nssdc.gsfc.nasa.gov/planetary/factsheet/marsfact.html), [Wikipedia](https://en.wikipedia.org/wiki/Halley%27s_Comet) |

Without a source: the first ranking of web pages, and that the walk of chance comes near every point.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`, each with a certificate. Their statements were read.

| Here | Atom | |
|---|---|---|
| Banach's theorem, with the estimate | `ana.contract.banach` | same |
| The mean value theorem | `ana.deriv.mean-value` | same |
| Newton's method | `ana.deriv.newton` | same, and there also that the walk arrives |
| Closer, but no fixed point | `ana.contract.false-weak` | the claim that it always has one, refuted |
| When there is no room to escape | `ana.contract.compact-weak` | that there is exactly one fixed point, in any compact space. That every walk converges to it is not in the atom |
| Two steps at a time | `ana.contract.power` | the fixed point. That every walk with the map converges to it is not in the atom |
| There are no gaps | `ana.contract.sup-norm` | same, for more general spaces |
| One future | `ana.contract.picard` | the atom has the condition on a ball and a short time; ours has it for all $y$ and gets the whole of $[0, b]$ |
| Hutchinson's theorem | `top.dynamics.hutchinson` | that there is exactly one such set. That the walk of sets converges to it is not in the atom |
| Each start goes to the nearer zero | `ana.complex-dynamics.newton` | same |

Without an atom, as far as a search shows: where a walk can settle, what the slope says, the estimate from the last step, the bound on the sum of all mistakes, the change of the fixed point with the step, the rate of the repeated sine, the pair that is born at $r = 3$ (calculated in an example of the library), the estimate for collages, the doubled angle in Newton's method for $x^2 + 1$, and the four problems at the end. Kepler's equation is an exercise in the library.

## On trust

Still without a proof in the text or in the library:

1. Bessaga's theorem on a distance for the step $3n+1$.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `top.dynamics.tent`, `ana.conformal.montel`, `ana.complex.identity`, `ana.complex-dynamics.newton`, `ana.deriv.taylor`.

New in the text on 28 December 2026: that the dust comes near every point, and that the three sets for $z^3 = 1$ have one border, with `ana.conformal.montel` and `ana.complex.identity`.

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and the pieces were used by a script. Which claims have a certificate, and for what scope, is written in `mathematics.yaml`. The independent review by GPT-6.3 Astra, with its findings and the answers, is in the comments on pull request 2177. Safari, Firefox and a real phone were not tried.
