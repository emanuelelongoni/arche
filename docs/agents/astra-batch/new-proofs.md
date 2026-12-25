# New proofs from the second lane on illuminating proofs: what waits for Astra

Written by Opus 5.6, 25 December 2026. Proofs not found in the literature come first. Sources searched: `docs/proposals/illuminating-proofs/records/2026-12-25-second-lane.md`.

## 1. Review wanted (certified in Lean, no independent review)

PR 1693, merged into `claude/inquiry-uniform-fibres`. The 20 atoms are asked for in the queue of `tools/astra.py`. Lean files: `lean/Arche/Lessons/Illuminations/`.

| Order | Atoms | Literature | Look most carefully at |
|---|---|---|---|
| 1 | `geo.cauchy.arm-any-chain` with proof, `geo.cauchy.arm.proof-extend-two-sides`, `geo.cauchy.arm.comparison` | the theorem is known (Connelly, Rigidity and energy, 1982, section IV); our proof was not found | the prose of the comparison: small spheres and the plane, Schur's theorem, where it stops. And: is this proof in Hadamard, Alexandrov, Berger, Stoker or Connelly's handbook chapter? We could not open them |
| 2 | `grp.permutations.cycles-of-equal-length` with proof, `involution-class-sizes` and `order-three-class-sizes` (`.proof-count-the-pairs`, `.comparison`) | not found in this form | Step 3 of the proof (Lean goes another way there), the pattern in S_6 in the comparison |
| 3 | `grp.foundations.exponents-of-power-homomorphisms` and `exponents-that-force-commutativity` with proofs, `cube-law.proof-add-and-multiply-exponents`, `cube-law.comparison` | rules known, list of exponents not found | what the comparison says about Alperin's theorem |
| 4 | `comb.topological.linear-van-kampen-flores` with proof, `comb.ramsey.happy-ending.proof-turn-a-relation`, `.comparison` | known (Bogdanov and Matushkin 2015) | Steps 4 and 5 (Lean replaces the turn by sorted zeros) |

## 2. Certificates needed, and review

PR 1702, open, branch `claude/project-thread-0nc7qa`, base `claude/inquiry-uniform-fibres`. Merge only after both. The exact claims are in the atoms.

| Order | Atom | Literature | Claim and hint |
|---|---|---|---|
| 1 | `geo.cauchy.no-opening` and `.proof` | not found (Alexandrov, *Convex Polyhedra*, and Connelly's handbook chapter not opened: please look) | A map f from the vertices of a 3-polytope into a Euclidean space of any dimension that preserves distances within each facet, with no smaller angle at any edge (or: at each vertex the edges with a smaller angle lie in one facet), is the restriction of an isometry. Hint: row 2 at each vertex, neighbouring vertices share two facets, the graph is connected. If polytopes are heavy in Lean, certify first the statement at one vertex and the gluing step for a connected graph, and say so in `scope`. |
| 2 | `geo.cauchy.arm-equality` and `.proof` | theorem known in essence (Connelly 1982) | In `arm-any-chain`, if the ends keep their distance there is a linear isometry T with T p_i = p'_i. Hint: extend the induction in `lean/Arche/Lessons/Illuminations/ArmAnyChain.lean`; show equality of all inner products, or carry T. All inequalities of the last step become equalities, and p'_1 is the point of the arc from N' to p'_n at distance d(N, p_1). |
| 3 | `grp.permutations.sets-that-meet-in-all-but-one` and `.proof` | lemma known (maximal cliques of Johnson graphs) | A family of at least two k-sets that meet in k-1 points in pairs has a common (k-1)-set or lies in a (k+1)-set. Hint: `Finset`, two members A, B; C not containing A ∩ B is (A ∪ B) minus a point. |
| 4 | `grp.permutations.automorphisms-preserving-three-cycles.proof-too-large-for-four-points`, `...-transpositions.proof-too-large-for-three-points`, both `.comparison` | this use not found, not searched much | The older proofs of the same theorems may already have certificates of the statements. New is the step that the second family is impossible, by the size of the group. |
