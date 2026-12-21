# Characteristic by the first vanishing multiple

Original atoms for #421. See the R index for pages and corrected print claims.
The module `Arche.Lessons.Rings.Characteristic` uses `HasChar R c`: the
natural number c maps to zero, and each positive k mapping to zero satisfies
0 < c ≤ k. This records the least positive return or its absence without
assuming the integer divisibility criterion.

| R unit | Lean declarations in Arche.RingCharacteristic |
|---|---|
| n1.multiples-through-one | multiples, illustrations |
| n1.characteristic | wellDefined |
| e1.52 | exampleValues |
| t1.53 | division |
| t1.54.finite, t1.54.domain | finitePositive, domain |
| x1.25 | middle, once, additive |

The marked subset identity uses `Nat.add_one_mul_choose_eq` with the two
positive indices expressed as successors. The power proof then applies the
binomial theorem and discards every interior term before iterating.
Run `lake env lean Arche/Lessons/Rings/Characteristic.lean` inside the Lean project.
