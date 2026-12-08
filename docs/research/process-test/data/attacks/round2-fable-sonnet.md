# Attack round 2 (changed units), by the Sonnet attacker (arm Fable-Sonnet)

The Frattini case re-derives correctly and round-1 objection 1 is resolved. Two nits.

1. Introduction, first paragraph, severity **nit** (round-1 objection 2 only partly resolved). The new text reads "two distinct elements of order 2, for example (1 2) and (1 3), generate S_3". Read on its own, this is a general claim, and it is false: in S_4, the distinct involutions (1 2) and (3 4) generate V_4. The check record defends the wording with "any two distinct elements of order 2 of S_3 generate it"; that is true only inside S_3, and the sentence does not say it is inside S_3. Proposed fix: "the subgroups <(1 2)> and <(1 3)> of S_3, each nilpotent of order 2, generate S_3, which is not nilpotent", or "two elements of order 2 of S_3, such as (1 2) and (1 3), generate S_3".

2. `grp.nilpotent.frattini-in-fitting.proof-pull-back-through-phi`, closing sentences of the Frattini case, severity **nit**. The text says the special case "X/Φ(X) nilpotent implies X nilpotent" "would not be enough, because Φ(G) need not lie in Φ(X)", and gives G = C_4, X = Φ(G). The example shows only that Φ(G) ≤ Φ(X) can fail; it does not show the special case failing, and the special case is true for every finite X. The point is that its hypothesis cannot be derived from X/Φ(G) nilpotent without Φ(G) ≤ Φ(X). Proposed fix: "the special case would not apply: from X/Φ(G) nilpotent we get X/Φ(X) nilpotent only if Φ(G) ≤ Φ(X), and this can fail (G = C_4, X = Φ(G), Φ(X) = 1)". Alternatively, drop the sentence.

Count: error 0, gap 0, unclear 0, nit 2.
