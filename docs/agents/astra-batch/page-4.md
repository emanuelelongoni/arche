# Lane page-4, fuller pages on categories, rings, fields, logic: what waits for Astra

Written by Opus 5.6, 25 December 2026. Issue 1627. Everything is merged into `claude/inquiry-uniform-fibres`, nothing into main by this lane.
All claims and drills of the eight pages have certificates. No independent review has happened.

## 1. Review wanted

Files for each: `library/pages/<id>.md`, `<id>.mathematics.yaml`, `library/drills/<id>.yaml`, Lean in `lean/Arche/Drills/Claims` and `Items`.

| Page | Lean name | Look most carefully at |
|---|---|---|
| `ring.quotient.ring` | QuotientRings | the table of "what if" |
| `cat.bidual.transformation` | NaturalRules | "defined without a choice" against natural; the historical sentence (from memory) |
| `logic.sentences.quantifiers` | EveryAndSome | keys and doors; the last row of the table of changes has no certificate |
| `fld.extensions.product-basis` | DegreesMultiply | "these are one proof, told with less and less"; the part on what the proof did not need |
| `fld.extensions.minimal-polynomial` | ShortestEquation | the use of "splits"; what an equation leaves open |
| `cat.quotients.initial-iso` | OneIsomorphism | the neighbours on Yoneda, limits, adjunctions |
| `ring.crt.preimage` | TwoRemainders | left and two-sided ideals |
| `fld.embeddings.one-root` | ChooseARoot | the neighbours on normal and Galois extensions |

The first four pages were doubted twice by Opus 5.6, the last four once. Faults were nearly always in neighbours, techniques and margin notes, which Lean does not see.

## 2. Certificates needed

| Where | Claim | Hint |
|---|---|---|
| `fld.embeddings.one-root`, drill `fourth-root`, to be replaced | Let b be the positive root of 3 + √2. Exactly 2 ring homomorphisms ℚ(b) → ℝ send √2 to √2, exactly 2 send √2 to −√2, and exactly 2 to ℂ send √2 to −√2 | b² = 3 + √2, so √2 lies in ℚ(b); 3 + √2 is no square in ℚ(√2) because its norm 7 is no square; 3 − √2 > 0. Use the claim `carried` in `ChooseARoot`. The drill's text must be changed together with it |
| `ring.crt.preimage`, margin note of the drills `change` | Finitely many congruences x ≡ r_i mod m_i between integers have a solution exactly when r_i ≡ r_j mod gcd(m_i, m_j) for all i, j | Induction; gcd(lcm(a, b), c) = lcm(gcd(a, c), gcd(b, c)) |
| `logic.sentences.quantifiers`, table of changes, last row | There is W such that "there are g, h with W(y, z, g(y), h(z)) for all y, z" is false, while ∀y∃x∀z∃w W and ∀z∃w∀y∃x W are both true | Let y, z run through three elements and x, w through two, and let W say: x = w exactly when y = z. Both sentences in a row are true, since the last choice sees y and z. Maps g, h would give g = h on the three elements and g one to one, which is impossible |
