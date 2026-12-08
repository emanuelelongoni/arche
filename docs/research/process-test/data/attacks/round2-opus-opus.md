# Attack round 2 (changed units), by the Opus attacker (arm Opus-Opus)

All four round-1 objections are resolved and the fixes contain no mathematical error. Two nits.

1. **grp.nilpotent.false-fitting-quotient-is-nilpotent** — nit. The last sentence of "No smaller group is a witness" says "This uses only theorems of this lesson". That is literally false: the paragraph also cites the earlier units [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]] and [[grp.solvable.closure-properties]]. It also disagrees with the Check record, which says "this lesson and earlier units". Proposed fix: "This uses only this lesson and earlier units, not the theorem of the next lesson that C_G(F(G)) ≤ F(G) for every finite solvable group."

2. **Front matter, `assumes` entry grp.solvable.closure-properties (reason edited by the fix)** — nit. The reason leaves out two uses: the solution of Exercise 3 cites this unit for closure under extensions, and Exercise 14 cites it for closure under quotients. Proposed fix: "Proof A for solvable groups uses that subgroups of solvable groups are solvable; the false statement on G/F(G) and Exercise 14 that their quotients are; Exercises 3, 14 and 15 use extensions."

Count: 0 error, 0 gap, 0 unclear, 2 nit.
