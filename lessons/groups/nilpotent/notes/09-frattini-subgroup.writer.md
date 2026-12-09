# Writer's doubts: `09-frattini-subgroup`

Written by the writer of the lesson on 9 December 2026, before any attack. These are the units the writer was least sure of; nothing here has been checked.

## Least sure of

- `grp.nilpotent.false-frattini-monotone` and `grp.nilpotent.false-frattini-of-quotient-equality`: the claims that no witness has order below 20 rest on a script check of the nine non-nilpotent groups of order below 20, on an argument that nilpotent groups are never witnesses, and on the classification that those nine are all such groups, which is cited and not checked.
- `grp.nilpotent.false-frattini-of-quotient-equality`: the nilpotent case matches Φ(G/N) with the product of the Φ(P_i/N_i) factor by factor, without tracking the isomorphisms.
- `grp.nilpotent.frattini-of-normal-subgroup`: the remark that part 1 holds for any group with a finite subgroup H goes beyond the plan.
- "Where else" pointers to lessons not yet written describe those proofs from the blueprint's idea lines only.
- `x.grp.nilpotent.frattini-subgroup.04`: the solution takes as known that a vector of an infinite-dimensional space extends to a basis.

## Departures from the plan

- Two planned false statements already exist in `grp.pgroups`. Both plan ids are kept; each unit cites the p-groups unit and adds new content (`false-frattini-monotone`: 20 is the least order of a witness; `false-minimal-generating-sets-same-size`: a C_30 witness and the true statement about G and G/Φ(G)).
- Proofs added: `frattini-subgroup-definition.proof-automorphisms-permute-maximal-subgroups`, `generators-modulo-frattini.proof-supplement-the-frattini-subgroup`, `frattini-supplement.proof-discard-the-generators-of-phi`, `frattini-of-product.proof-no-proper-supplement-in-the-product`.
- The quotient theorem is stated for all groups, the supplement theorem for finite groups; nothing is claimed about Φ(G × H) ⊇ Φ(G) × Φ(H) for infinite groups.
- The explore exercise covers orders 12 and 18, not 12 and 24. No level-4 exercise.
- Four of the plan's five technique ids are not in the registry; registry ids are used, and `tech.put-it-inside-a-maximal-subgroup` is proposed.

## Ids

- Wanted but not citable: a `grp.foundations` unit for Zorn's lemma, a zoo anchor for the additive group Q, and a unit saying that a finite abelian group of square-free exponent is a product of groups of prime order.
