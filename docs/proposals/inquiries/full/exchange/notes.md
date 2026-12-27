# Notes on "Which one first?" (unfinished)

Written by Opus 5.6, 27 December 2026. **State: the text is a complete first draft (about 9,600 words, 8 chapters). It has not been read again, and nothing in it is checked by numbers. The pieces, `math.js`, `pieces.js`, `style.css` and `check.mjs` do not exist yet.**

## Still to do

1. Eight pieces, as the text places them:
   - `urn`: step by step, ten in and one out; three rules (the lowest, the highest, the lowest above 7); the count, and which numbers are left.
   - `evening`: 1024 players as on average, after n = 0 to 10 rounds; winners with 1 euro, the rest with the loss 2^n − 1; the total is always 0.
   - `contrast`: a soft grey picture and its curve; each press is x² / (x² + (1 − x)²).
   - `shore`: the round lake with 2^j lighthouses, the small lake inside the large one, the lines through C; the light is always π²/4.
   - `stick`: the pieces 1/m^k on a stick of length 1, sorted by m, by k, or by the root.
   - `corner`: the square with the point (a, b) as a `grip`; the volume of the rest, nearly π/4 − θ(a, b).
   - `speed`: a place with a small fast wave, and the speed under it.
   - `crowd`: N, J and h; the chances of m as hills, and the curve of the magnetisation.
2. `check.mjs`: every number and claim in the text.
3. Read the text from the first line to the last and try to break each sentence. Then check, build, look, use.
4. In `../measure`: the height of the piece with the dots goes from 695 to 749 pixels on the phone. Not mended yet.
5. Compare the theorems with their atoms, finish this file, open the pull request.

## Sources, opened on 27 December 2026

| Sentence | Source |
|---|---|
| The urn, Littlewood 1953 | [Ross–Littlewood paradox](https://en.wikipedia.org/wiki/Ross%E2%80%93Littlewood_paradox) |
| Cauchy 1821, Abel 1826, Weierstrass, Seidel, Stokes | [Uniform convergence](https://en.wikipedia.org/wiki/Uniform_convergence) |
| Tannery | [Tannery's theorem](https://en.wikipedia.org/wiki/Tannery%27s_theorem) |
| Mengoli 1650, Euler 1734 | [Basel problem](https://en.wikipedia.org/wiki/Basel_problem) |
| The lake | [Wästlund 2010](https://www.math.chalmers.se/~wastlund/Cosmic.pdf), first page read |
| Euler 1737, after a letter from Goldbach | [Goldbach–Euler theorem](https://en.wikipedia.org/wiki/Goldbach%E2%80%93Euler_theorem) |
| Euler and Clairaut 1740, Lindelöf 1867, Schwarz six years later | [Symmetry of second derivatives](https://en.wikipedia.org/wiki/Symmetry_of_second_derivatives) |
| Gough 1805, and the warm rubber band | [Rubber elasticity](https://en.wikipedia.org/wiki/Rubber_elasticity) |
| 770 degrees for iron | [Curie temperature](https://en.wikipedia.org/wiki/Curie_temperature) |
| Johann Bernoulli 1697 | [Sophomore's dream](https://en.wikipedia.org/wiki/Sophomore%27s_dream) |
| The quantum Heisenberg ferromagnet is open | [Correggi and Giuliani 2012](https://arxiv.org/abs/1207.4050), introduction read |
| The loss without friction: no proof | [Survey on dyadic models](https://arxiv.org/abs/2209.10203) |
| The calculation of 2025 | [Iyer, Drivas, Eyink, Sreenivasan](https://arxiv.org/abs/2504.13298), abstract read |

To check: that nobody has proved the ferromagnet since 2012, and the sentence on experiments with turbulence.

## Atoms to compare

`ana.exchange.limits`, `ana.exchange.termwise-limit`, `ana.exchange.double-sum`, `ana.exchange.derivative`, `ana.series.basel` (its proof is the lake in trigonometry), `ana.linearise.symmetric`, `ana.linearise.false-mixed`, `top.compact.dini`, `prob.ising.curie-weiss`. No atom was searched for yet: the law of the corner as an equivalence, the perfect powers, the chance of no common divisor.
