# Notes on "The hat in the river"

Written by Opus 5.6, 29 December 2026. Design: `before-forces` (on the base branch `claude/inquiry-uniform-fibres`).

## Sources

Opened on 28 and 29 December 2026.

| Sentence | Source | Read |
|---|---|---|
| Best times of men over 2000 m | [List of world best times in rowing](https://en.wikipedia.org/wiki/List_of_world_best_times_in_rowing) | page. The time of the eight is of 30 August 2026. Look again before the text goes online |
| McMahon 1971, the power 1/9 | [Rowing: A Similarity Analysis](https://scilit.com/publications/87639852f50bfc5e04ace7f86b5704a7), Science 173, 349 to 351 | bibliographic page and abstract as a search gave them |
| Walking turns into running near v²/(gl) = 0.5 | [Froude number](https://en.wikipedia.org/wiki/Froude_number) | section on walking |
| First tank for ship models, 1872 | [William Froude](https://en.wikipedia.org/wiki/William_Froude) | page |
| Bernoulli 1728 | [Parallelogram of force](https://en.wikipedia.org/wiki/Parallelogram_of_force) | page. The list of demands and the proof in the text are arranged by us |
| Stevin 1586 | [Simon Stevin](https://en.wikipedia.org/wiki/Simon_Stevin) | page: the book on weighing is of 1586 |
| Mach on Archimedes' proof | common knowledge (The Science of Mechanics), not opened | search |
| Fizeau 1851, Fresnel's share 0.43 | [Fizeau experiment](https://en.wikipedia.org/wiki/Fizeau_experiment) | page |
| Ignatowski 1910 | [arXiv 1205.0221](https://arxiv.org/abs/1205.0221), [arXiv 2504.04617](https://arxiv.org/abs/2504.04617) | as a search gave their introductions |
| Largest number of collisions: 4 for three equal balls, a bound for all n (1998), exponential in space | [Burago and Ivanov, 1809.02800](https://arxiv.org/abs/1809.02800) | introduction, version 2 |
| The same for discs in the plane | [Qiu, 2610.14282](https://arxiv.org/abs/2610.14282) | abstract. A preprint |

The river, the walkers, the messenger and the goose are old puzzles, told in our own words with our own numbers.

## Theorems

| In the text | Atom | Comparison |
|---|---|---|
| Two balls without loss | `phys.observers.elastic` | not on this branch yet, so not linked; the text proves it |
| Energy for everyone gives momentum | `phys.observers.energy-momentum` | the same |
| Quantities enter in products of powers | `phys.observers.one-constant`, `phys.observers.pi` | not on this branch yet; the leg is a case of it |
| Velocities one after the other | `geo.spacetime.velocities`, `geo.spacetime.lorentz` | linked. There the speed of light is given, here the constant is left open |

Everything else that no atom was found to hold is in `mathematics.yaml`.

Nothing is marked *On trust*. "Still open" is history with sources.

Left to others on purpose: the swing (`same-everywhere` and the reading), the ship below decks, the fall, the ball on the ball, and the digits of pi (readings of this design).

## Sentences that date

"Still open": four equal balls in space, the preprint on discs. The rowing times.

## Checked, and not

`check.mjs` tries the best speed in the rain with random numbers, finds the only way for D in the piece, counts the independent checks for ten random roads, lets ants really turn round on a ring, counts the collisions of three balls with random masses by simulation, multiplies changes of observer, and recalculates the numbers. No one but the writer has read the proofs, and no claim has a certificate yet.
