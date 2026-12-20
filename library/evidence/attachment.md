# Can I keep my reading?

The HTML reading described in this note has been retired. It remains in git history.

M097 · Question · Correction ·
Practice · [M063 guide](topology.md)

## Reading the correction

In Bradley, Bryson and Terilla, *Topology*, §4.3.3, the discussion of
the two squares gives a correct set construction and compatibility
equation on each side. The two local extrema fail. Calling this a
possible slip is editorial. The reason for the wording is unknown.
The supplied copy has 153 pages. Physical PDF and print agree here.
See [the original edition map](../sources/B.p079-082.squares.json)
and [the new attachment locator](../sources/B.p083-086.attachment.json).

| Occurrence | What to keep or change |
| --- | --- |
| B.p079-082.pullback · 81 | Keep matching pairs in the product. For an incoming map compose afterwards with the projections. The claim `top.limits.pullback.finest` fails on the unchanged reading into a discrete rival. |
| B.p079-082.span · 82 | Follow the subsequent prose with f towards X. The displayed span exchanges the two labels. |
| B.p083-086.pushout · 83 | Keep the quotient of the disjoint union. Correct the isolated name and test outgoing maps after restricting to the two pieces. The claim `top.limits.pushout.coarsest` fails on a lamp over a nonempty overlap. |
| B.p083-086.attachment · 83, y = 290.2 pt | The rendered diagram uses f and i from Sⁿ⁻¹ to X and Dⁿ. Its iX and iY are the study page’s j and k. The inclusion and attaching map are given continuous. Keep this pushout unchanged. |
| B.p083-086.general · 86 | The general account agrees with `top.limits.pushout.finest` and `top.limits.pullback.coarsest`. This reading proves only the two square cases. |

**The affected inference is Archē’s.** Carrying the disputed rules into
[the reading exercise](../atoms/top-limits/x.top.limits.attachment.yaml)
would compare opens in the wrong directions. One needs Q → Q′
before h and P′ → P after h. The book never makes that inference
about the attachment. The added argument uses both repairs. Replacing
just a word in the edition note would leave those two uses unchecked.

## Assumptions and steps

Start with sets, functions, ordered pairs and generated equivalence
relations. The reminder uses the definition of continuity, then
`continuous_id_iff_le` and `Continuous.comp` by inverse images. Lean’s
order on topologies reverses inclusion of opens. The [original proof
guide](topology.md) identifies the four quoted topology rules and
their elementary alternatives. The longer route uses these rules in
*Recover the two rules*. The direct question repeats the maps and
may use the two continuity tests. The first hint calls only for
identities on the same carrier. The second uses inverse images.
No assessment of readiness is made.

| Step | Exact dependency and public certificate |
| --- | --- |
| Attach and match | [Attachment](../atoms/top-limits/top.limits.attachment.yaml) specialises `pushSquare` with i as the second diagram map. `pullSquare` uses r and s. These include the continuous legs, both paths and their equality. No geometric fact about a disc beyond the given boundary inclusion enters. |
| Test and recover | In [TopologyTests](../../lean/Arche/Lessons/TopologyTests.lean), `brokenRecord`, `elementaryRecord`, `recordTopology`, `pairRecord` and `pullNotFinest` give the record trial. `transfer`, `brokenTransfer` and `pushNotCoarsest` give the lamp trial at a point. `pushTest`, `pushDesc`, `finest` use the quotient, representatives, then identity out. `pullTest`, `pullLift`, `coarsest` use the subspace, paired readings, then identity in. |
| Leave, enter, compose | [Transfer](../atoms/top-limits/top.limits.attachment.transfer.yaml), [proof](../atoms/top-limits/top.limits.attachment.transfer.proof.yaml) and [answer](../atoms/top-limits/x.top.limits.attachment.solution.yaml) use one argument. In [Attachment](../../lean/Arche/Lessons/Attachment.lean), `carryReading` applies `finest` to j and k, `coarsest` to πA and πB and `continuous_id_iff_le` to each comparison. The composite uses h between the identities. The result is explicitly from the coinduced to the induced topology. X, D, A, B, S and T may have different universes. Only the first four topologies matter for this step. Continuity of the diagram maps is used for the squares in Top. |
| [Switches](../atoms/top-limits/x.top.limits.switches.yaml) and [solution](../atoms/top-limits/x.top.limits.switches.solution.yaml) | Use `pushLegs` and `pullLegs` for the original maps. The first hint needs agreement on the glued zeros. The second uses inverse images of a singleton. `twoSwitches` checks the other legs by `continuous_top` and `recordLegs`. `transfer Unit` gives the lamp v and openness of every subset. The map h pairs its bit with the sole point. The equalities hl and hr account for both kinds of representative. Every inverse image in the original Q is open for either target. Changing Q alone uses `recordTopology`. With both changes `cannotSeparate` uses the singleton of the on reading and the two tips. |

The [new public test](../../tests/attachment.lean) checks the types,
rejects the two substitutions from the rim and checks essential proof
dependencies. [M063’s import](../../tests/topology.lean) covers the original
four bad compositions. Both passed through `Arche` at the
[recorded revision](../../commission/coverage/B.p083-086.attachment.json)
on v4.37.0-rc1 with TauCeti. The new declarations report `propext`,
`Classical.choice` and `Quot.sound`. The coverage tool counts the proof
atom once. The practice solution has its own public test. No finite
search or separate computational replay is claimed.

## Reproduce

```sh
python3 tools/source.py B.p083-086.attachment
python3 tools/source.py top.limits.attachment.transfer.proof
python3 tools/work.py coverage --edition B --passage B.p083-086
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/attachment.lean
lake env lean ../tests/topology.lean
```

## Assignment and continuation

The [M063 handoff](topology.md) and its original files remain at the
M098 rehearsal boundary. This supplement addresses its
`M063/B.p083-086/attachment/legs` demand. The source passage belongs to
M063. The new practice and argument originate with M097. Reuse M063’s
refutations and repairs. No matching attachment transfer was found in
the prior catalogue, migration crosswalk or pending references. The
older subgroup uses have different carriers and the frozen graph is
outside the live prerequisites. No previously assessed status changes.

| Stable demand | Disposition and next check |
| --- | --- |
| M097/M097.q01/dual/squares | Reused both exact failures, tests and constructions with the original occurrence IDs. Recheck each composite and the difference between an ill-typed test and a false order assertion independently. |
| M097/M097.q02/attachment/transfer | Added the identity argument, both problems and the four-case solution. Reconstruct the composition with identities and test whether a single change can mask a mistake. |
| M097/M097.q03/teaching/return | Separate cold and correction entries, a protected solution and M009 replay. Read both starts and the direct practice independently, including with no earlier visit. |
| M097/M097.q02/wedge/pointed | Next bounded extension with M065. Definition 6.6, PDF 122, print 123. Check that the one-point pushout carries the chosen basepoint and prove the pointed coproduct statement in both directions. |
| M097/M097.q02/paths/endpoints | Keep Definitions 6.11–12 on PDF 129, print 130 separate. Audit the endpoint used for the matching equation and the endpoint in the fibration assertion before teaching the factorisation. Reconcile the mapping cylinder with the attachment. |

All seven new records are drafts. The proof checks are writer checks.
Independent reconstruction, an independent reading of the assembled
revision and owner acceptance remain open. No chapter survey, later
pointed-space result or homotopy claim follows from this slice.
