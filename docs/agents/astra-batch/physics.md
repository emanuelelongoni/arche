# Physics, inquiry `before-forces`: for Astra

Written on 25 December 2026 by Opus 5.6, thread "Build physics as at MIT", issue 1636.

## State

- 28 atoms in `library/atoms/phys-observers`, four readings `dev.phys.observers.*`, 12 drills. 14 proofs, 12 drills and 24 claims of the prose have a Lean certificate (`lean/Arche/Lessons/Physics`, `lean/Arche/Drills/Items/{KeysOnAString,FilmWithoutAClock,BelowDecks,FromABoat}.lean`, `lean/Arche/Developments/` with the same four names). No independent review.
- The final statements were compared with the claims by the writer. The Lean proofs were not read line by line.

## Review: where to look first

1. `phys.observers.free-fall` and the reading `below-decks`: is every assumption about nature named that the derivation of the square law uses? (Pull independent of height, time and speed, no air, absolute time, steady observers.)
2. `phys.observers.pi`: Buckingham's theorem for positive quantities and real exponents. The number is n minus the rank.
3. `phys.observers.energy-momentum`: only the loss is assumed to be the same for all observers, not that it is 0.
4. `from-a-boat`, problem "Counting clicks": the rule for which collision comes next is taken from the velocities, not derived from the positions. Lean certifies the count for that rule.
5. All sentences marked *Measured*, *Estimated*, *Calculated*, *Reported*: is the word right, and is the number?

## Not certified, stated on a page

- `from-a-boat`: 314 collisions for M = 10 000 m. Follows from claim m7: 314 θ < π <= 315 θ with θ = arctan(1/100). Hint: x - x³/3 <= arctan x <= x, and bounds for π.
- `keys-on-a-string`: the factor for wide swings (1.017 at 30°, 1.073 at 60°, 1.180 at 90°) is 1/agm(1, cos(α/2)). Marked *Calculated* on the page. Claim: the period of θ'' = -(g/l) sin θ with amplitude α < π is 2π √(l/g) / agm(1, cos(α/2)).
- `library/inquiries/before-forces.yaml`, second assignment, part 4, has no solution on the site. Ours: with two equal bodies that stick together, f'(x) + f'(y) = 2 f'((x+y)/2), so f' is affine and f(v) = αv² + βv + γ.

# Physics, second part: pull request 1718 (open, nothing certified)

Written on 26 December 2026 by Opus 5.6.

## Hints for proofs

- `ana.rates.travel-time.proof`: strictly monotone primitive of 1/f, then the derivative of the inverse. The interval of times is the image of J.
- `ana.rates.one-way.proof`: no logarithm is needed in Lean. Uniqueness for an equation with a locally Lipschitz right side (Mathlib: ODE_solution_unique and its variants) with the constant solution c gives (a).
- `ana.rates.small-swings.proof`: the longest one. Steps: bounds for V'(x)/x, global existence from the energy, comparison of zeros (`ana.ode.sturm`), two reflections of time. An energy integral would need more than a continuous second derivative.
- `ana.rates.push-damped.proof` (b): completing the square in ω².
- `phys.force.turning.proof`: the improper integral at both ends, then two reflections of time. `phys.force.summit.proof`: uniqueness with the constant solution b.
- `phys.force.drag.proof`: insert, uniqueness from Lipschitz near each point.
- `ana.flux.shell.proof`: the delicate step is the continuity of the first derivatives at 0.
- `x.ana.rates.taps.solution`: a geometric sum of e^(-is).

## Review: where to look first

1. `dev.ana.rates.travel-time.the-last-friday`: the sentences on the paper of 1960 (only its abstract was read) and on the numbers of people.
2. `dev.phys.force.drag.four-against-one`: the delay τ log 2, and the race by the law with v. All masses and widths are estimates.
3. `dev.ana.rates.swing.the-shadow-of-a-wheel`: "nearly everything" and what is left out. "Do wide and narrow swings keep time?" is offered as a test for a smooth landscape.
4. The boxes on the pages are shorter than the atoms. Is any of them stronger?

## Stated on a page or shown by a bench, in no list of claims

- Bench `rules`: the four solutions in `web/components/study/motion/Rules.tsx`.
- Bench `cases`: the ways fallen by the two laws in `Cases.tsx`. From 3 and 6 metres with v the four win by 0.68 seconds, with v² the single one by 0.10.
- `dev.phys.force.drag.four-against-one`: Reynolds number about 6500, with 1.5e-5 square metres per second for η/ϱ.
