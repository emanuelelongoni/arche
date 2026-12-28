# Coming to rest: contractions, borders and invented distances

December 2026. The inquiries on contractions and on averages took some theorems on trust. This note lists them, what was already proved, and what was written to close the gap. Written by Opus 5.6. The new atoms are drafts, without a Lean certificate and without an independent review.

## Proved elsewhere

| Fact | Where |
|---|---|
| Jordan and von Neumann: a norm with the parallelogram law comes from an inner product | `lin.nearest.parallelogram`, pull request 2708 |
| A free ultrafilter exists | `top.compact.ultrafilter` (a), for the sets that miss only finitely many points |

## Written here

| Fact | Atoms |
|---|---|
| Bessaga: if every iterate of a map has the same single fixed point, the map is a contraction for some complete distance | `ana.contract.bessaga`; `ana.contract.false-one-fixed-point` for the condition on the iterates; `ana.contract.eg-doubling-shrinks` |
| What this says about 3n + 1, and when all walks arrive | `ana.contract.arrival`, `ana.contract.eg-three-n-plus-one` |
| When the invented distance can be bounded, and how much choice the theorem needs | `x.ana.contract.bounded-distance`, `set.choice.bessaga` |
| The chaos game comes near every point of the attractor with probability 1 | `top.dynamics.chaos-game`, `x.top.dynamics.chaos-without-repeating` |
| The walk of sets tends to the attractor, and the estimate for collages | `top.dynamics.attractor-draws` |
| Newton's method: the basins of all zeros have one border | `ana.complex-dynamics.newton-borders`, `ana.complex-dynamics.eg-cube-roots` |
| A walk of 4x(1 - x) that neither rests nor repeats | `top.dynamics.no-near-return`, `top.dynamics.rational-starts` (start at 1/3) |
| The means of all powers determine a distribution on the circle | `ana.fourier.powers-determine`, `x.ana.fourier.one-even-factor` |
| On a compact space a map that brings points closer draws all walks to its fixed point | `ana.contract.compact-orbits` |

## Where the arguments come from

- Bessaga's theorem of 1959: the reduction to a function that a step makes smaller follows an idea of J. Jachymski, *A short proof of the converse to the contraction principle and some related results*, Topological Methods in Nonlinear Analysis 15 (2000), 179-186. Only the abstract was read; the proof was worked out here.
- The chaos game and the common border follow the arguments in the inquiry "Again and again" (pull request 2177), here in general form: any finite number of contractions, and any polynomial with at least two zeros.
- The other proofs are written out from standard ideas.

## Not proved

That the doublings of r x(1 - x) end at 3.5699… is an observation, and Feigenbaum's constants are out of reach.
