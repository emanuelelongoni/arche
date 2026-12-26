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
