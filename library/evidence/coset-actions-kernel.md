# Coset actions, the kernel: new atoms in `actions`

Original writing by Fable, commissioned as level-0 work for the inquiry "coset actions" (issue 583), for its spine development on the kernel of the action on cosets. The map of the inquiry numbers them N01 to N06. Before each was written the catalogue was searched by ID and by body for the same mathematics; the map records the searches, and each of the three statements was found only as a sentence inside a comparison, a proof or a solution.

| Item | Atoms |
|---|---|
| N01, N02: the kernel of a transitive action is the core of a point stabiliser | `grp.actions.kernel-of-transitive-action` and its proof `grp.actions.kernel-of-transitive-action.proof-conjugate-one-stabiliser-round-the-orbit` |
| N03, N04: normality read on the coset space | `grp.actions.normality-on-the-coset-space` and its proof `grp.actions.normality-on-the-coset-space.proof-once-round-the-four-conditions` |
| N05, N06: faithful actions and subgroups with trivial core | `grp.actions.faithful-transitive-iff-trivial-core` and its proof `grp.actions.faithful-transitive-iff-trivial-core.proof-points-to-stabilisers-subgroups-to-cosets` |

The arguments are standard. Points where the atoms differ from the map's specification, recorded so that a reviewer can check them:

- N01 states the clause for an action that is not transitive with the inclusion it implies (the kernel lies in the core of each point stabiliser) and with the action of $S_3$ on four points that makes the inclusion strict. The example is a step of the proof, before its closing square.
- N04 goes round the four conditions in the order (a), (d), (c), (b), (a), reading each on the stabilisers $aHa^{-1}$. It does not use `grp.actions.kernel-of-left-coset-action`, which the map proposed for the step from (a) to (c).
- N03 and N04 were written without the atoms Q05 and Q06 that the map of issue 582 proposes and that do not exist yet. If Q05 is written, N03 is its special case for the action on $G/H$ and should be related to it, or dropped if Q05 takes the condition that every element of $H$ fixes every coset.
- N05 fixes $n$ as a whole number at least $1$, allows repeated subgroups and $H_i = G$, and carries the example of $C_6$ on five points; the example is proved as the last step of N06.

## Evidence

Each of the three statements has a Lean certificate, written by GPT-6.3 Astra and reviewed by Opus 5.6 (who added one clause to the third, that the action on the cosets of the trivial subgroup is left multiplication), linked from the statement and from its proof with its scope. There is no Sage or GAP replay.

| Atoms | Declaration |
|---|---|
| N01, N02 | `Arche.Lessons.Actions.KernelStabilizers.transitive` |
| N03, N04 | `Arche.Lessons.Actions.CosetKernel.cycle` |
| N05, N06 | `Arche.Lessons.Actions.FaithfulDegrees.certificate` |
