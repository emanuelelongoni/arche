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
| x1.25 | marked, middle, once, additive |

The local lemma `marked` counts incidences in two orders using
`Finset.card_powersetCard` and a bijection removing or reinserting the mark. The power proof then applies the
binomial theorem via Mathlib `add_pow` and discards every interior term before iterating.
Both the general proof and the exercise solution use the same induction in `additive`.
Run `lake env lean Arche/Lessons/Rings/Characteristic.lean` inside the Lean project.
