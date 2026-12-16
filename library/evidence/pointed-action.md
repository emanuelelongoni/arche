# Can you match the marked lamps?

M085 · [#247](https://github.com/emanuelelongoni/arche/issues/247) ·
[Study page](../study/pointed-action.html) · [Draft catalogue](../atoms/pointed-action) ·
[Certificate](../../lean/Arche/Lessons/Actions/Pointed.lean) · **Answers below**

## Three ways in

* Start with the lamp drawing. Try covering the circles, then imposing them.
  The two hints separate colour from number and invite you to hold one lamp
  still. Compare the rule against every command. The first stopping point
  is explaining why the matching need never be a move on the switchboard.
* [Begin with a transitive source](../study/pointed-action.html#maps).
  Use the group and action laws, left cosets, subgroups and inverse
  functions. The stabiliser subgroup property and left coset action are
  quoted. Use the guided pairing or choose *I know the coset bijection*.
  Both routes keep the mark visible. To revisit the undo test, open the
  [pairing problem](../study/orbit-stabiliser.html) from the guided route.
  Close its tab and choose *Resume my test*. The first hint here needs
  equivariance alone. The second asks for the effect of undoing a command.
* [Start with the three cosets](../study/pointed-action.html#cosets).
  Try the whole numbering problem before using either hint. The first
  recalls a starting point, the second tests one swap. The optional switch
  detour is about composing commands. It supplies no commutativity assumption.
  Compare your answer with the complete solution. Return to the lamps and
  check whether your first matching was forced.

These are original Archē tasks. Notes remain in the open page until reload.
Keyboard users can press Space on the route choice and Enter on disclosures
or links. Native disclosures still work without scripts, though Find can then
open answers. No assessment of readiness, persistence or independent transfer
follows from this visit. The coset exercise deliberately uses the same swap.

## Proof map

The [23 records](../clusters/pointed-action.json) use the prefix
`grp.pointed.`. Their source spans refer to the public HTML. Hints are in
each problem's task, with capabilities at the hint that uses them. In
`Arche.Pointed`, G, X and Y have independent universes. A chosen x and
reachability from x express the nonempty single-orbit convention.
`Maps` retains all functions satisfying the equivariance equation.
`stabilizer` is the subgroup in the given G. Indices 0, 1, 2 in Lean
stand for the printed numbers 1, 2, 3. False denotes red and true blue.

| Reading and draft argument | What to check in Lean |
| --- | --- |
| [Lamp solution](../atoms/pointed-action/grp.pointed.rows.solution.yaml) and [witness](../atoms/pointed-action/grp.pointed.rows.witness.yaml) | `Lamp` and its action keep colour fixed. `reach` uses identity or a swap. `rowTest` characterises each actual orbit. `readLight` lets the inverse restore a lamp. `rows` matches identical numbers, proves disjointness and equal stabilisers at 1. `obstruction` applies (2 3) to the proposed equation at R1, with no injectivity assumption. |
| [Commands](../atoms/pointed-action/grp.pointed.commands.proof.yaml) | `commands` reads both inverse equations, the permutation and the product in acting order at every point. Only this direction of the action comparison is needed. |
| [Pointed orbit](../atoms/pointed-action/grp.pointed.orbit.proof.yaml) | `pointedOrbit` uses [`orbitPairing`](../../lean/Arche/Lessons/Actions/OrbitStabiliser.lean) with its representative test, evaluates at 1 and translates an arbitrary representative. Its target is the orbit with the restricted action. If X is transitive, reachability says exactly that every point lies there. |
| [One image](../atoms/pointed-action/grp.pointed.image.proof.yaml) | `classify` forces every value in the injectivity proof. `evalFixes` proves necessity. `prescribe` uses `OrbitStabiliser.undo` on both sets. Lean chooses a name for each input, proves the rule for every name and checks the mark and a further command. The target can be empty. |
| [Marked](../atoms/pointed-action/grp.pointed.marked.proof.yaml) and [unmarked](../atoms/pointed-action/grp.pointed.unmarked.proof.yaml) | `withMarks` reverses inclusion by injectivity. Equality gives a map, surjectivity by target reachability and injectivity by undoing a collision. `moveMark` moves the fixing condition both ways. `eraseMarks` reaches g·y from a·y by ga⁻¹, uses the pointed result there, then quantifies over a. Conjugacy means that one a works for **every** h. |
| [Realise every value](../atoms/pointed-action/grp.pointed.realise.proof.yaml) and [combined task](../atoms/pointed-action/grp.pointed.test.solution.yaml) | `realise` reaches each left coset from the base, then compares it to the base by quotient equality. Combine the preceding results and `rows`. No count of subgroups or assumption of decidable conjugacy is involved. |
| [Three cosets](../atoms/pointed-action/grp.pointed.cosets.solution.yaml) and [bad mark](../atoms/pointed-action/grp.pointed.wrong-mark.witness.yaml) | `labels` turns `pointedOrbit` into a numbering via `reach`. `survives` tests all three labels. `threeCosets` forces the partner before composing the two numberings, checks the formula, uses reachability for uniqueness and excludes every function respecting the commands and both marks. The same theorem checks inequality and conjugacy. `onlyPartner` returns the fixed-label argument to the lamps. |

## Source and reuse

Read the following paths under `lessons/groups/` at the
[archived revision](../migration/revision.json) `376511c977fee306c899b705f2258dd47a11c44e`.
The manifest gives each file's SHA-256. The [crosswalk](../migration/crosswalk.json)
retains the original groupings. The [blueprint](../migration/source/blueprint/clusters.yaml)
locates permutation groups at 139–142, transitive actions at 165–182 and
low orders at 386–400. The [actions plan](../migration/source/groups/actions/plan.yaml)
at 120–141 calls the coset-map item `maps-between-coset-actions`.
The live name ends in `spaces`.

| Original occurrence and baseline unit | Disposition for this return |
| --- | --- |
| `permutations/01-cycles.md` 100–110, 121–131 · G.permutations.036, .031, .007 | [Symmetric group](../atoms/permutations/grp.permutations.symmetric-group.yaml), [permutation group](../atoms/permutations/grp.permutations.permutation-group.yaml) and [cycle](../atoms/permutations/grp.permutations.cycle.yaml). Retain right-to-left composition and evaluation, test the swap at the two marks. An arbitrary action need not be presented as a subgroup of permutations. |
| `classification/01-what-classifying-means.md` 137–143 and `classification/02-orders-up-to-7.md` 251–284, especially 262 and 268 · G.classification.001, .019 | [Classification problem](../atoms/classification/grp.classification.classification-problem.yaml) motivates the realisation check. [Order-six proof B](../atoms/classification/grp.classification.order-6.proof-coset-action.yaml) uses an action and a numbering to identify a group. Here the group stays fixed and both numberings are constructed. K in step 3 is a kernel. The exercise rebinds K as a point stabiliser. The full classification proof remains separate. |
| `actions/01-actions.md` 103–133, 163–172 and `actions/02-orbit-stabiliser.md` 101–122, 178–199, 223–238, 289–306 · G.actions.001, .016, .027, .030, .033, .037, .039 | Use [action laws](../atoms/actions/grp.actions.action.yaml), [the coset pairing](../atoms/actions/grp.actions.orbit-stabiliser.proof-coset-bijection.yaml), the [move of a stabiliser](../atoms/actions/grp.actions.stabilisers-conjugate.proof-move-the-condition.yaml) and [natural action](../atoms/actions/grp.actions.natural-action-s3.yaml). A new witness refutes the existing [same-orbit claim](../atoms/actions/grp.actions.false-equal-stabilisers-same-orbit.yaml) using two nontrivial isomorphic orbits. |
| `actions/03-transitive-and-regular.md` 116–118 and `actions/04-actions-on-cosets.md` 156–166, 176–215, 332–369, 384–397 · G.actions.006, .012, .027, .037, .038 | Use [transitivity](../atoms/actions/grp.actions.transitive-action.yaml), [equivariance](../atoms/actions/grp.actions.equivariant-map.yaml) and [orbit proof A](../atoms/actions/grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant.yaml). The [fixed-point theorem](../atoms/actions/grp.actions.maps-between-coset-spaces.yaml) starts at G/H. Here evaluation starts on X and directly undoes two names. The [unpointed result](../atoms/actions/grp.actions.coset-actions-isomorphic-iff-conjugate.yaml) in part 2 is recovered via the new pointed test. The general formula for maps between two coset spaces, proof B and index enumeration remain outside this return. |

The old `grp.actions.orbit-stabiliser` marker has three successors.
Use only the bijection here. The four unrelated incoming mentions in the
[pending ledger](../migration/pending-references.json) stay open. Local
snapshots of #167 at `965f6f91` and #169 at `96bcf7e5` touch the fibre
count and separate exercises, leaving this pairing and the three-coset
consumer untouched. No edits to those branches or #120 and #168.

## Replay and relay

Use the [browser setup](../study/README.md#reproduce-the-checks) and
the [pinned Lake environment](two-point-action.md). Run build jobs serially.

```sh
python3 tools/validate.py
python3 tools/validate_atoms.py --report
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/pointed-action.test.cjs
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build && lake env lean ../tests/pointed_action.lean && lake env lean ../tests/two_point_action.lean)
```

At the integrated baseline `57a43e2e` with this slice, the catalogue
reported 23 draft records, six proofs with exact targets, 23 records
with prerequisites and eight reasoned links. The graph and anchor checks,
201 Python tests, five offline Chromium journeys at 320 pixels and the
18,495-job incremental build passed. The browser check used Playwright
1.65.2. The build used the pinned dependencies in an isolated cache.

The [statement checks](../../tests/pointed_action.lean) also import TauCeti's
action and Yoneda modules. The existing switch test exercises both through
the root project. All reported endpoint axiom lists contain only
`propext`, `Classical.choice` and `Quot.sound`. The finite checks here are
Lean proofs about the stated example. There is no separate Sage search or
minimum-order claim. These are writer checks. Independent mathematical and
teaching readings of the proposed revision and owner acceptance remain open.

* Opening key `M085/M085.q02/stabiliser/pointed-evaluation` covers the
  marked and unmarked tests and contrasting failures. M085.q01 uses the
  action-to-permutation direction. The reverse and both round trips remain.
* Next take `M085/M085.q03/order-six/coset-action`. Reconcile the existing
  theorem, proof B and comparison with the foundations exercise. Preserve the
  involution pairing, both group cases, kernel argument, relations and the
  quoted existence and distinctness. This lesson supplies only the numbering
  return in the S₃ model.
* M085.q04 still needs a direct comparison between changing the acting
  group by isomorphism and relabelling a set with G fixed. M085.q05 retains
  automorphism groups in a category.
* Preserve [all original batches](../../commission/groups.csv) under
  `M085/G.permutations.001–071/survey/return` and
  `M085/G.classification.001–052/survey/return`. The bounded uses above
  leave the other members of their batches and the remaining 118 batches
  for review. No whole batch closes here. Inspect e.g.
  `python3 tools/work.py coverage --cluster classification --unit G.classification.019`.
  The M083 action records are cross-references. The new IDs are additive
  and leave baseline numbering fixed.
