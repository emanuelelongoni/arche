# Attack round 2 (changed units), by the Opus attacker (arm Fable-Opus)

No mathematical error in the three changed units; the first objection is resolved. Two objections.

1. `grp.nilpotent.fitting-subgroup.proof-nilpotent-normal-subgroup-of-largest-order` (the paragraph "Comparing the two proofs of the theorem on F(G)"). Severity: **unclear**. The paragraph says "parts 3 and 4 rest on part 1, so they depend on finiteness through it." That is true of Proof A's argument. Read as a claim about the parts themselves, it contradicts the fixed remark under the statement, which shows that part 3 and the direction "G nilpotent implies F(G) = G" hold in every group. Only "F(G) = G implies G nilpotent" really depends on part 1. The Check record's answer repeats the ambiguous wording. Proposed fix: "In Proof A the arguments for parts 3 and 4 use part 1, so they too use finiteness. Part 3 itself, and the direction 'G nilpotent implies F(G) = G' of part 4, need no finiteness, as the remark under the statement shows by another argument; only 'F(G) = G implies G nilpotent' depends on part 1." Change the Check record to match.

2. `grp.nilpotent.fitting-subgroup` (the remark under the statement). Severity: **nit**. The remark says "parts 2 and 3 still hold" for infinite G. Part 2 includes "O_p(G) for every prime p", but the lesson defines O_p(G) only for finite G. Proposed fix: "parts 2 (with O_p(G) defined by the same formula) and 3 still hold".

Count: 0 error, 0 gap, 1 unclear, 1 nit.
