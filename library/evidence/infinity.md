# Which lamps go dark?

Start with [the proposed criterion](../study/infinity.html#build).
This guide contains solutions. [M072, #235](https://github.com/emanuelelongoni/arche/issues/235)
asks for a construction. It also recovers a missing condition in a passage
belonging to [M064, #227](https://github.com/emanuelelongoni/arche/issues/227).

## What the text says

The [map](../sources/B.p094-097.infinity.json) begins in B.p094-097 and continues
into B.p098-101. The supplied *Topology* by Bradley, Bryson and Terilla begins at
the preface. Here printed pagination runs one ahead of physical PDF pagination.
The digest and top coordinates were checked against this copy.

* PDF 97, printed 98, §5.5, y 424.7. Definition 5.3 requires an embedding with
  dense image into a compact Hausdorff space. At y 561.7, §5.5.1 requires
  exactly one extra point. There is no standing restriction to noncompact
  spaces in the preceding discussion.
* PDF 98, printed 99, y 73.1. The opening equivalence gives Hausdorffness
  and local compactness. Its existence direction fails under Definition 5.3.
  Keep [that assertion](../atoms/top-infinity/top.infinity.printed.yaml)
  distinct from the separate uniqueness sentence at y 86.1.
* At y 96.6 work backwards from the remaining point. At y 150.8 separate it
  from an old point. At y 175.0 the authors themselves use density to rule
  out a compact original space. At y 202.6 they begin the converse,
  explicitly including noncompactness at y 226.8.
* [The singleton](../atoms/top-infinity/top.infinity.printed.witness.yaml)
  isolates the discrepancy. A compact space already occupies a closed image.
  Adding a distinct point leaves a nonempty open disjoint from that image.
  Keeping the compact extension and dropping density would change the
  definition. [The repair](../atoms/top-infinity/top.infinity.criterion.yaml)
  instead restores the needed hypothesis.
* Theorem 5.2, y 270.8, already includes noncompactness. Its quotient map
  from an arbitrary compactification, the triangle and the omitted proof
  are separate. Uniqueness here compares targets with precisely one added point.

The book supplies the complementary-set argument, the necessity proof
and the outline of the converse. Archē supplies the topology checks,
the full comparison over X, the singleton test and all three tasks.
The rule on traces makes sense before assuming Hausdorffness.
In the Hausdorff case a compact omission is automatically closed.
We use that implication precisely where we take arbitrary compact omissions.

## Choose a way in

* [The whole challenge](../study/infinity.html#build) assumes sets and functions.
  Review the definitions or skip them. The second hint supplies two compact-set
  laws. Try the test before the next task, which gives the topology.
* [The sequence](../study/infinity.html#travel) uses the rule as given.
  Check which set chooses the cutoff, then try the later question about
  failure of convergence. An old open and a general neighbourhood of an
  old point play different roles.
* [The lamps](../study/infinity.html#lamps) can be entered directly.
  The two programmes separate eventual escape from merely having no old
  limit. Compare with [the switchboard](../study/windows.html#switch)
  and return to the same prediction. The limit lamp is in the panel.
  The hub is outside it. A reader who has used the earlier hints or solutions
  can compare their own method with the worked one. This is assisted practice
  if that work supplied the key idea. Notes last only in this tab until reload.
  No grade, durable history or observed learning outcome is claimed.

## Reuse and scope

The local integration history includes the M067–M070 openings.
The live topology records, source maps, historical crosswalk and
pending references yielded no earlier one-point criterion to replace.
The names here are `top.infinity.*` and `x.top.infinity.*`. All are drafts.

* M064 supplies the [local convention](../atoms/top-family/top.family.compact.yaml)
  from Definition 2.7 (PDF 51, printed 51, y 513.4).
  Its [evaluation problem](../study/family.html#rectangle) needs a smaller
  neighbourhood inside a prescribed open. Here we only need one compact
  neighbourhood at each point. We use `Local` with that exact meaning.
* M066 supplies [density by opens](../atoms/top-base/top.base.dense.yaml).
  M067 supplies the disjoint pair test, closedness of compact sets in
  Hausdorff spaces, and the closed-subset compactness law.
  The latter is `top.sep.cut`, a quoted result. The
  [shrinking argument](../study/separation.html#shrink) is a detour.
* M068’s [finite cover argument](../study/tube.html#rail) carries
  finitely many local choices across a product. Here taking one member
  first creates the compact set to cover. No product or tube lemma is needed.
* M069’s [metric tail](../study/baire.html#book) uses distances.
  The tail here only tests opens, as in the natural-number instance of
  M062’s [net limit](../atoms/top-nets/top.net.limits.yaml).
  No metrisability, compact exhaustion or sequential characterisation of
  arbitrary closures is assumed.
* M070 supplies the actual [board](../atoms/top-windows/top.windows.lamps.yaml),
  topology and panel. The return is an open embedding with exactly that
  range. It requires no
  connected-component theorem. M071’s separator and planned Stone–Čech
  comparison have different targets.

## Check the arguments

Use [the module](../../lean/Arche/Lessons/Infinity.lean) and
[the project import](../../tests/infinity.lean) in namespace
`Arche.Infinity`. Each proof record targets the statement of the
same ID without the suffix `.proof`. The table follows the reading.

| Proof or task | Declaration and steps |
| --- | --- |
| [Forced complements](../atoms/top-infinity/top.infinity.forced.proof.yaml) | `missed` identifies the missed image using the singleton remainder. `forced` transfers compactness across the embedding and uses closedness in opposite directions. Density is absent. |
| [Recover the hypotheses](../atoms/top-infinity/top.infinity.recover.proof.yaml) | `recover` restricts separation, separates i(x) and p, and traps a neighbourhood in the missed compact set. A compact image would leave the open singleton disjoint from a dense set. |
| [The failed claim](../atoms/top-infinity/top.infinity.printed.witness.yaml) | `singletonFailure` selects one member of a cover of Unit, checks the local and pair hypotheses and applies `recover` to an arbitrary proposed target. |
| [Topology](../atoms/top-infinity/top.infinity.valid.proof.yaml) | `WithPole` has constructors `old` and `pole`. `extension` checks the whole set, two opens and an arbitrary union including the empty one. For a union containing the pole, choose one contributing member and use the closed subset of its omission. `rule` exposes the two defining conditions. |
| [Inclusion](../atoms/top-infinity/top.infinity.copy.proof.yaml) and [ordinary points](../atoms/top-infinity/top.infinity.ordinary.proof.yaml) | `old_injective`, `remainder` and `copy` establish the open embedding with singleton remainder. `ordinary` traces an inner open and in reverse lifts one unchanged. |
| [At infinity](../atoms/top-infinity/top.infinity.around.proof.yaml) | `around` uses closedness of compact subsets in Hausdorff X. `outside` forms the open complement of an old compact set and `neighbourhood` handles all supersets of these opens. |
| [Compactness](../atoms/top-infinity/top.infinity.cover.proof.yaml) | `cover` chooses index j for ∞, obtains a finite family t for the compact omission using the traces, then checks every point for the indices in t together with j. No filter proof substitutes for this argument. |
| [Separation](../atoms/top-infinity/top.infinity.separate.proof.yaml) | `separate` retains two old opens. The helper `pair` takes any compact neighbourhood K, pairs an inner open with the complement of the copy of K, then handles either orientation. |
| [Density](../atoms/top-infinity/top.infinity.density.proof.yaml) | `isolated` tests the singleton. `density` rules out a nonempty open missing the old image in both directions. The compact and empty cases are included. |
| [Criterion](../atoms/top-infinity/top.infinity.criterion.proof.yaml) and [comparison](../atoms/top-infinity/top.infinity.unique.proof.yaml) | `criterion` takes X and its constructed target in the same universe. `recover` and `uniqueOver` allow an unrelated target universe. The latter constructs the bijection, checks continuity by `forced`, applies the compact-to-Hausdorff theorem and forces the final value by injectivity. `build` collects the criterion, singleton and uniqueness for the [first solution](../atoms/top-infinity/x.top.infinity.build.solution.yaml). |
| [The sequence](../atoms/top-infinity/x.top.infinity.travel.solution.yaml) | `oldLimits` uses unchanged old opens then traces. `escape` tests the complement of each chosen compact set and conversely takes the omission of a given open. `collision` compares the two tails at the larger index. `travel` collects all three. No appeal to uniqueness of limits is needed. |
| [Discrete case](../atoms/top-infinity/top.infinity.discrete.proof.yaml) | `finiteTest` uses a singleton cover and finite compactness. `singletons` checks local compactness and separation. `discreteOpens`, `discreteSpace` and `allOpen` compute the topology, compactness, separation, density and the entire finite case. `stays` tests the singleton. `dark` translates escape using `finiteTest`. `discrete` collects the space and tail tests. |
| [First programme](../atoms/top-infinity/top.infinity.moving.proof.yaml) | `beyond` steps past an upper bound. `moving` applies that argument to any finite observation and excludes all old destinations via `collision`. |
| [The repeated zero](../atoms/top-infinity/top.infinity.restless.witness.yaml) | `flash` tests parity. `returns` contrasts indices 2N and 2N + 1 and uses the finite set {0} against escape. `restless` transports lack of old limits back to ℕ itself. `programmes` contains both answers. |
| [Switchboard](../atoms/top-infinity/top.infinity.panel.proof.yaml) | `tailRule` bounds finite omissions and in reverse bounds the missed set by the segment below the cutoff. `label` names each lamp. `switchboard` checks the range, injection, continuity and openness of the images using the actual `Arche.Windows` topology. `lamps` assembles the [third solution](../atoms/top-infinity/x.top.infinity.lamps.solution.yaml). |

The first hints ask which open or omission to test. The second construction
hint quotes `top.sep.cut` and `top.sep.closed`. The two tail hints are
resolved by `oldLimits` and `collision`. The finite observations are handled by
`finiteTest`, `beyond` and `returns`. The imported background is the elementary
open and neighbourhood tests, `IsEmbedding.isCompact_iff`,
`IsEmbedding.t2Space`, the compact-set laws in the reading,
`Continuous.homeoOfEquivCompactToT2`, `tendsto_atTop_nhds`,
`Set.Finite.bddAbove` and `Set.finite_Iio`. The exercise supplies no alternate
proof of those results. There is no finite replay or assertion of a least witness.

## Continuing work

`M072/B.p094-097.infinity/one-point/complements` is the opening
argument and its practice. Under M064 keep both passage surveys open.
The present mapping covers Definition 5.3, the one-point definition
and the passage through the converse. Example 5.3 still needs both
positive examples and the discrete-domain failure. The immediate
follow-up `M064/B.p098-101/compactify/one-point` is the actual quotient
map, continuity, quotient property, and uniqueness in Theorem 5.2.
Recheck the noncompactness convention when reading the following
Stone–Čech comparison and extension failure.

The following M072 inquiry keys remain open. Check claims, source records,
revisions and reviews before using any key. Start with the first.

| Stable demand | Next testable question |
| --- | --- |
| M072/M072.q01/local/exhaustion | Compare the single compact neighbourhood convention with compact closure shrinking in Hausdorff spaces, then give conditions for a nested compact exhaustion with interiors covering X. Use the infinite discrete case to test countability. |
| M072/M072.q02/maps/compare | After the M064 sensor and M096 return, compare pointwise and compact-open topologies directly by their subbasic tests. Determine when they agree on discrete domains. |
| M072/M072.q03/evaluation/failure | Build a compact-open evaluation failure with a specified domain missing the needed local condition. Distinguish the existing pointwise failure on the real line. |
| M072/M072.q04/exponentiable/criterion | State the exact ambient category and prove the exponentiability criterion used in B §5.6 in both directions. |
| M072/M072.q05/generated/products | Check the replacement topology and its product against ordinary products in B §5.7. |
| M072/M072.q06/loops/suspension | Verify the pointed mapping correspondence and continuity with explicit basepoints and product convention. Coordinate with M065. |
| M072/M072.q07/cylinder/paths | Construct the two transposes for the interval cylinder and path space, check endpoints and naturality. |
| M072/M072.q08/fibrations/lifting | State the lifting square and transport the homotopy lifting property through the path comparison. |

## Reproduce

Use the [study setup](../study/README.md#reproduce-the-checks) with a pinned
Lake cache. Run the following from the repository root. Add `--copy "$PDF"`
to the first command for an optional local edition check.

```sh
python3 tools/source.py B.p094-097.infinity
python3 tools/source.py top.infinity.printed
python3 tools/work.py coverage --edition B --passage B.p094-097 --unit B.p094-097
python3 tools/work.py coverage --edition B --passage B.p098-101 --unit B.p098-101
NODE_PATH="$PWD/build/study/node_modules" node --test tests/infinity.test.cjs
ARCHE_EVIDENCE_READING=infinity NODE_PATH="$PWD/build/study/node_modules" node --test tests/evidence-notes.test.cjs
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests/test_infinity.py
cd lean
lake build Arche
lake env lean ../tests/infinity.lean
```

## Quantifiers after review

Independent review of `23bd7d19` found two errors in the descriptions of the
certificates. At each x, `recover` supplies at least one compact neighbourhood.
The import test now checks the existential quantifier directly and exhibits
two distinct compact neighbourhoods of zero in discrete ℕ, {0} and {0, 1}.
The construction in `criterion` takes its target in the universe of X.
The necessity argument `recover` allows Y in an independent universe.
The theorem statements and proofs are unchanged. The sequence solution
also spells out which set is the complement of an open about ∞.

## Writer checks

At `8064add1` the [typed import](../../tests/infinity.lean) also checks
`oldLimits` directly for arbitrary spaces and `escape` directly for
Hausdorff spaces. The pinned project build and import passed. All fifteen
axiom queries used only `propext`, `Classical.choice` and `Quot.sound`.
In separate negative tests, requiring Hausdorffness for the first or local
compactness for the second made the corresponding example fail.
The declared scopes remain unchanged. The earlier hashes and successful
result remain under `previous_imports`.

The earlier [22 import records](../../commission/coverage/B.p094-097.infinity.json)
fingerprint the proof and statement, module, public import test and pins at
`eb02586e`. The prose, source metadata and transitive modules remain
separate review inputs. The project build and import passed using the pinned
cache on Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti `1ecb9b50` with
its action-as-functor and Yoneda imports. All thirteen axiom queries
reported only `propext`, `Classical.choice` and `Quot.sound`.

The catalogue reported 70 drafts with 22 exact proof targets and the
public coverage report identified all three solutions. The frozen graph
and anchor checks passed. The focused Python tests for infinity, windows,
separation, Baire, tube and family passed 32 checks. The nine study
tests passed. The keyboard evidence test kept all three notes through
nine visits each with and without scripts. These are author checks.
Independent mathematical and joined reading reviews of this revision
and owner acceptance remain open.
