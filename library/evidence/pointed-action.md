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
The SHA-256 hashes of all nine archived files match the manifest. The [crosswalk](../migration/crosswalk.json)
retains the original groupings. The [blueprint](../migration/source/blueprint/clusters.yaml)
locates permutation groups at 139–142, transitive actions at 165–182 and
low orders at 386–400. The [actions plan](../migration/source/groups/actions/plan.yaml)
at 120–141 calls the coset-map item `maps-between-coset-actions`.
The live name ends in `spaces`.

| Original occurrence and baseline unit | Disposition for this return |
| --- | --- |
| `permutations/01-cycles.md` 100–110 · G.permutations.036, G.permutations.031 | Use the [symmetric group](../atoms/permutations/grp.permutations.symmetric-group.yaml) convention for right-to-left composition and [permutation group](../atoms/permutations/grp.permutations.permutation-group.yaml) evaluation on numbers. |
| `permutations/01-cycles.md` 121–131 · G.permutations.007 | The [cycle notation](../atoms/permutations/grp.permutations.cycle.yaml) supplies the swaps at the two marks. |
| `classification/01-what-classifying-means.md` 137–148 · G.classification.001 | The [classification problem](../atoms/classification/grp.classification.classification-problem.yaml), specifically lines 137–143, motivates checking realisation of each value of the invariant. |
| `classification/02-orders-up-to-7.md` 145–147, 251–284 · G.classification.019 | For the [order-six theorem](../atoms/classification/grp.classification.order-6.yaml), [proof B](../atoms/classification/grp.classification.order-6.proof-coset-action.yaml) uses an action and a numbering to identify a group (262 and 268). Here the group stays fixed and both numberings are constructed. K in step 3 is a kernel. The exercise rebinds K as a point stabiliser. The full classification proof remains separate. |
| `cosets/01-cosets.md` 127–135, 139–145 · G.cosets.007 | Use [equality of left cosets](../atoms/cosets/grp.cosets.coset-equality.yaml) to recover L from the base coset of the [coset space](../atoms/cosets/grp.cosets.coset-space.yaml). No normality is assumed. |
| `cosets/07-conjugation.md` 199–206 · G.cosets.004 | Use the [subgroup conjugation](../atoms/cosets/grp.cosets.conjugate-subgroup.yaml) convention for aKa⁻¹ and the class we keep when erasing marks. |
| `actions/01-actions.md` 103–115, 123–133 · G.actions.001, G.actions.033 | Read the [action laws](../atoms/actions/grp.actions.action.yaml) and the associated [permutation representation](../atoms/actions/grp.actions.permutation-representation.yaml). |
| `actions/01-actions.md` 116–122, 163–182 · G.actions.039 | In the [comparison](../atoms/actions/grp.actions.two-forms-agree.yaml) and [inverse-command proof](../atoms/actions/grp.actions.two-forms-agree.proof-inverse-element-gives-inverse-map.yaml) take only part 1, especially lines 168–172. |
| `actions/02-orbit-stabiliser.md` 91–97, 115–122 · G.actions.030 | The [orbit](../atoms/actions/grp.actions.orbit.yaml) is the target of the [coset pairing statement](../atoms/actions/grp.actions.orbit-stabiliser-bijection.yaml). |
| `actions/02-orbit-stabiliser.md` 101–107, 223–238 · G.actions.037 | Quote the [stabiliser](../atoms/actions/grp.actions.stabiliser.yaml) [subgroup property](../atoms/actions/grp.actions.stabiliser-is-subgroup.yaml). [Move the fixing condition](../atoms/actions/grp.actions.stabilisers-conjugate.proof-move-the-condition.yaml) to compare partners. |
| `actions/02-orbit-stabiliser.md` 108–114 · G.actions.039 | Use the [transporter criterion](../atoms/actions/grp.actions.transporter-is-coset.yaml) on both X and Y. |
| `actions/02-orbit-stabiliser.md` 178–199 · G.actions.031 | The [coset pairing proof](../atoms/actions/grp.actions.orbit-stabiliser.proof-coset-bijection.yaml) supplies the bijection used by `pointedOrbit`. |
| `actions/02-orbit-stabiliser.md` 289–297 · G.actions.027, G.actions.028 | The [natural S₃ action](../atoms/actions/grp.actions.natural-action-s3.yaml) and [its transitivity](../atoms/actions/grp.actions.natural-action-s3.transitive.yaml) give both numberings their full range. |
| `actions/02-orbit-stabiliser.md` 298–306 · G.actions.016 | Retain the [same-orbit claim](../atoms/actions/grp.actions.false-equal-stabilisers-same-orbit.yaml) and [older witness](../atoms/actions/grp.actions.false-equal-stabilisers-same-orbit.witness.yaml). The new witness uses two nontrivial isomorphic orbits. |
| `actions/03-transitive-and-regular.md` 116–118, 158–167 · G.actions.038, G.actions.007 | Use [transitivity](../atoms/actions/grp.actions.transitive-action.yaml) and the [restricted action on each orbit](../atoms/actions/grp.actions.decomposition-into-transitive-actions.yaml), especially lines 161–162. |
| `actions/04-actions-on-cosets.md` 156–166 · G.actions.006, G.actions.027 | From the [coset action](../atoms/actions/grp.actions.coset-action.yaml) and its [transitivity statement](../atoms/actions/grp.actions.left-coset-action-transitive.yaml) use left translation and the stabiliser at the base. |
| `actions/04-actions-on-cosets.md` 176–185, 186–194 · G.actions.012, G.actions.037 | Keep [equivariance](../atoms/actions/grp.actions.equivariant-map.yaml) for a fixed acting group. Reconstruct the [stabiliser test](../atoms/actions/grp.actions.stabilisers-under-equivariant-maps.yaml) at the chosen point. |
| `actions/04-actions-on-cosets.md` 195–201, 332–341 · G.actions.038 | Use [the orbit map](../atoms/actions/grp.actions.transitive-is-coset-action.yaml) and [proof A](../atoms/actions/grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant.yaml) to carry the mark. Proof B is separate. |
| `actions/04-actions-on-cosets.md` 202–208 · G.actions.006 | Compare the [coset isomorphism formula](../atoms/actions/grp.actions.coset-actions-isomorphic-for-conjugate-subgroups.yaml) with the exercise. Recover part 2 of the [unpointed result](../atoms/actions/grp.actions.coset-actions-isomorphic-iff-conjugate.yaml) via the pointed test. Index enumeration remains outside this return. |
| `actions/04-actions-on-cosets.md` 209–215, 384–397 · G.actions.027 | The [fixed-point theorem](../atoms/actions/grp.actions.maps-between-coset-spaces.yaml) and its [proof](../atoms/actions/grp.actions.maps-between-coset-spaces.proof-determined-by-the-image-of-the-base-coset.yaml) start at G/H. Here evaluation starts on X and directly undoes two names. The general formula for maps between two coset spaces remains separate. |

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

Review of `d6544612` found a missing source distinction between the pairing
statement and its proof. The table now locates them separately in G.actions.030
and G.actions.031. The writer checked each linked record against its source
interval and the byte-ordered baseline in [groups.csv](../../commission/groups.csv).
After merging `e24853ad`, the validators, anchor check, 204 Python tests and
15 combined browser journeys for this lesson and set quotients passed.
The writer did not rebuild Lean for this provenance correction.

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
  The M082 coset and M083 action records are cross-references. The new IDs are additive
  and leave baseline numbering fixed.
