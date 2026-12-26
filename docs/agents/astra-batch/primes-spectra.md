# Readings on primes, spectra and local properties (issue 1632)

## Certificates wanted: PR 1696, branch claude/project-thread-x153nq, not merged
Three readings. The exact claims are in `library/developments/<id>/mathematics.yaml`, the drills in `library/drills/<id>.yaml`. File and theorem names are given there. Then add the imports to `lean/Arche/Drills.lean` and `lean/Arche/Developments.lean`, fill in scope and status, and run `tools/drills.py`. Patterns: `lean/Arche/Drills/Items/GlueThreeWays.lean` and `lean/Arche/Developments/GlueThreeWays/`.

### dev.ring.near.checking.bring-a-solution (6 drills, 6 claims; Lean name BringASolution)
- m1: fractions with squarefree denominators. Use `Rat.den`, `Squarefree`; for "not finitely generated" take a prime outside a common denominator. The atom ring.near.eg-squarefree may have a certificate already.
- m2: Z/12 near 2, 3, p > 3 and (0). `LocalizedModule`; show that the kernel of x -> x/1 is the multiples of 4, and so on.
- m3: x in N if so near every maximal ideal. Mathlib: `Submodule.mem_of_localization_maximal`; or the ideal {r : r x in N}.
- m4: functions N -> ZMod 2. The localisation at a prime has two elements (idempotents); finite support is not finitely generated.
- m5: arithmetic; for the equation y = 0 or x^2 + 11 y^2 >= 11.
- m6: the ideal of all r for which A z = r b has an integer solution.
- Drills: `ideals-of-sequences` and `a-map-from-nowhere` are the longest. In `which-may-be-checked`, true options for every commutative ring, false ones by the two examples over Z.

### dev.ring.near.fewest.hundred-columns (5 drills, 5 claims; HundredColumns)
- m1: the determinant modulo 2 is 1 (`Matrix.map_det`, `Int.cast` to ZMod 2), then Cramer.
- m2: choose columns that are a basis modulo 2, then m1's argument.
- m3: Nakayama in Mathlib: `Submodule.eq_bot_of_le_smul_of_le_jacobson_bot`; Q over the localisation at 2 as counterexample.
- m4: `IsLocalRing.isUnit_or_isUnit_of_add_one` or its version for finite sums.
- m5: Hadamard's lemma in one variable (smooth f with f(0) = 0 is x times a smooth function). Look for `dslope` and its smoothness; the hard part is smoothness of the integral mean.
- Drill `which-generate-the-ideal` needs m5.

### dev.ring.near.spread.is-fifty-possible (4 drills, 6 claims; IsFiftyPossible)
- m1, m3: rank by minors; search `lin.rank.minors` and the certificate of ring.near.rank.
- m2: a diagonal matrix; count non-zero entries (`Matrix.rank_diagonal`).
- m4: product of finitely many annihilators; the direct sum over primes as `DirectSum` or `Finsupp`-like.
- m5: right exactness of the tensor product; Z^2 modulo (3,1), (1,2) by the map (x, y) -> y - 2x modulo 5.
- m6: modulo 2 the matrix is J - I and its square is I.

### Once the keys are certified
Add these placement questions to `library/placement/rings.yaml` (it takes only certified keys):
- local/which-properties-can-checked-at: count-near-a-prime, which-may-be-checked
- local/when-generators-at-one-point: which-columns-span, least-number
- local/how-far-does-a-point-see: what-follows-from-seven, where-the-rank-drops

## Independent review wanted
1. PR 1696, all three readings in full: nobody but the writer has read them. Look first at the pauses, the takeaways and the notes beside the exercises.
2. PR 1680 (merged into the integration branch, certified in Lean, read by Opus 5.6 subagents as beginner and sceptic):
   - dev.ring.spec.touching.what-odd-primes-know
   - dev.ring.spec.radical.zero-everywhere
   - dev.ring.spec.pieces.two-islands
   - dev.ring.spec.glue.three-ways
   - dev.ring.gauss.directions.never-again
   The corrections made after those subagents were read only by the writer. In the last reading claim 6 is certified by Niven's theorem, not by the argument of the page.

## Noticed, not changed (atoms)
- x.ring.spec.glue-remainders.solution: the display of u and v is cut on a phone.
- x.ring.spec.extra-point.solution, step 4: "it touches" does not say what touches what.
