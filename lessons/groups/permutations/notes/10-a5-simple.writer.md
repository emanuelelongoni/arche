# Writer's doubts: `10-a5-simple`

Written by the writer of the lesson on 9 December 2026, before any attack. These are the units the writer was least sure of; nothing here has been checked.

## Least sure of

- `x.grp.permutations.a5-simple.16` (level 4: a subgroup of order 12 in A_5 fixes a point): the script confirms every product and the conclusion by enumeration, but the logic of Step 2 is the writer's own argument.
- `x.grp.permutations.a5-simple.18`: the remark that every element of A_n (n ≥ 5) is a commutator, attributed to Ore, is from memory.
- `x.grp.permutations.a5-simple.11`: the "Where else" remarks are standard facts stated without proof and unchecked.
- `grp.permutations.orders-in-a-quotient` and `grp.permutations.normal-subgroup-containing-a-3-cycle` are `check=none`; the script tests instances only.
- `x.grp.permutations.a5-simple.17`: that Proof A works for A_7 rests on script arithmetic over class sizes; the exercise is `check=none`.
- The script prints a second line for a few units, so it is not strictly one line per unit.

## Departures from the plan

- The blueprint's technique ids for this lesson are not in the registry; registry ids are tagged, plus `tech.intersect-two-normal-subgroups` and the new proposal `tech.catch-elements-of-coprime-order`.
- `grp.permutations.orders-in-a-quotient` is stated for a normal subgroup of finite index and an element of finite order, and has a second proof in a different packaging of the same idea.
- `grp.permutations.normal-subgroup-containing-a-3-cycle` is proved for n ≥ 5 only.
- In `a5-simple.proof-orders-in-the-quotient`, |N| = 4 is excluded by the lemma with p = 2 and |N| = 2 by an explicit conjugator.
- New pair, six examples and the false statement `false-coprime-order-lies-in-any-subgroup`.
- Only order 30 is proved absent among subgroups of A_5; orders 15 and 20 are asserted by enumeration.

## Ids

- `grp.cosets.coprime-orders-meet-trivially` resolves, but the gate's banned-word check warns on every line that cites it; the fact is stated in words.
- Request: add `x.grp.permutations.a5-simple.15` as an instance of the proposal `tech.intersect-two-normal-subgroups`.
