# Which seat can you keep?

M088.q01 · [#250](https://github.com/emanuelelongoni/arche/issues/250) ·
[Study](../study/fixed-points.html) · [Draft catalogue](../atoms/fixed-points) ·
[Cluster](../clusters/fixed-points.json) · **Answers below**

## Read and return

* [The seats](../study/fixed-points.html#seats) ask for a decision before the
  moves are chosen. Use permutations with the rightmost first. Pick a seat,
  ask for just the first hint, then try the unrestricted group. The optional
  two-state switch takes the swap into a reading of actions as arrows.
* [The count](../study/fixed-points.html#count) takes a left action and the
  finite order definition of a p-group. Choose the reminder or skip it.
  The coset detour pairs destinations with cosets. Use the two forms of
  orbit–stabiliser, the orbit equation, unique prime factorisation and
  division with remainder. The optional example assumes conjugation on
  elements and the definition of the centre. Compare its known singleton
  with the two seats. Stop when you can identify the prime in the divisor
  argument and explain exactly when zero is excluded.
* [The challenge](../study/fixed-points.html#sylow) keeps all parts together.
  A direct entrant can open the permitted facts, visit the normaliser
  problem, then resume at the same note. Use maximality by inclusion,
  the subgroup conjugation action and the named normaliser lemma. Return to
  the first seat choice. H first protects seat 3, then appears as one
  movable point in a new action. Compare the sets fixed by H and S₃ in
  each setting. A second solution after these hints is practice on shared
  material. There is no inferred credit.

Open the HTML directly. Press Enter on a disclosure or link and Space on
a route choice. External readings and evidence open separately. Keep the
study tab open and close the visitor to return. Notes last until reload.
Without scripts native disclosures still work, though browser Find can
expose answers. No persistence, grading or readiness assessment is implied.

## Draft and certificate map

[FixedPoints.lean](../../lean/Arche/Lessons/Actions/FixedPoints.lean)
uses namespace `Arche.FixedPoints`. [The import checks](../../tests/fixed_points.lean)
state the required types independently with TauCeti action and Yoneda imports.
P and X can live in different universes. Naturals include zero. Unless
specified otherwise, the sets and groups being counted are finite.

| Consumer | Route in Lean |
| --- | --- |
| [Seat fact](../atoms/fixed-points/grp.fixed.protect.yaml), [solution](../atoms/fixed-points/x.grp.fixed.seats.solution.yaml) and [even-order witness](../atoms/fixed-points/grp.fixed.even.witness.yaml) | Labels 1, 2, 3 use indices 0, 1, 2. `allowed` checks the two remaining images using injectivity. `protect` uses that pair and tests the swap. `release` quotes the factorial count, reaches every seat and chooses a swap dislodging each candidate. `oddOrbit` gives the divisor 3 of 6. `evenFailure` tests both parities with the empty fixed set. `shorten` uses the swap on two seats. |
| [Orbit solution](../atoms/fixed-points/x.grp.fixed.count.solution.yaml) | `sizeOneOrbit` quotes the pairing, finite product equation and `Nat.dvd_prime_pow`. The bound on the exponent includes n = 0. `removeOnce` quotes the disjoint decomposition and bijects singleton orbits with their points. Orbit classes index the sum, so each larger orbit occurs once. `byOrbits` sums divisible sizes, including an empty sum. `guarantees` compares the remainder and fixed count, then treats nonzero residue and a known point separately. |
| [Centre](../atoms/fixed-points/grp.fixed.centre.yaml) | `centre` uses `ConjAct` to distinguish conjugation from left multiplication on P. It rewrites the fixed equations as commutation, uses n > 0 for divisibility, supplies the identity, then subtracts that one point. |
| [One Sylow](../atoms/fixed-points/grp.fixed.sylow.proof.yaml) | `conjugate` identifies the subgroup action on sets. `normalizerTest` quantifies over each s. `insideSylow` takes the quoted normaliser lemma in the intersection form `IsPGroup.inf_normalizer_sylow`. `onlySelf` uses maximality and checks the inclusion S ≤ N(S). `countSylows` reads finite p-power order from `IsPGroup.exists_card_eq`, invokes our orbit argument and counts the singleton. `allSylows` chooses S using quoted existence. No Sylow conjugacy or counting theorem is used. |
| [Full group](../atoms/fixed-points/grp.fixed.all.proof.yaml) and [return](../atoms/fixed-points/x.grp.fixed.sylow.solution.yaml) | `allMoves` restricts a hypothetical common fixed point twice. This step works without finiteness. `seatsAgain` uses the full-power criterion `Sylow.ofCard` for H and `displaced` exhibits the conjugated swap with its value on seat 3. It proves distinctness, both fixed sets and odd cardinality, without enumerating all Sylow subgroups. |

## Source and reuse

These three problems are original. Each [draft](../atoms/fixed-points)
locates its passage in the public HTML. For the inherited mathematics the
following paths are relative to `lessons/groups/` at [the archived
revision](../migration/revision.json) `376511c977fee306c899b705f2258dd47a11c44e`.
The writer checked 14 archived SHA-256 hashes including the technique
registry. Batch keys follow [the baseline](../../commission/groups.csv).

| Source and baseline unit | Bounded use |
| --- | --- |
| `pgroups/01-centre.md` 108–122 · G.pgroups.040 | [Definition](../atoms/pgroups/grp.pgroups.p-group.yaml) part 3. The [equivalence](../atoms/pgroups/grp.pgroups.p-group-iff-prime-power-order.yaml) is background for the Lean representation. Its two derivations remain separate. |
| Same 123–127, 200–211 · G.pgroups.005 | [Centre theorem](../atoms/pgroups/grp.pgroups.centre-nontrivial.yaml) and [proof B](../atoms/pgroups/grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation.yaml) in the positive-exponent formulation with the conjugation action given. Proof A and the boundary examples remain separate. |
| `sylow/01-sylow-subgroups.md` 111–128, 129–141 · G.sylow.027, .014 | [Definition A](../atoms/sylow/grp.sylow.sylow-subgroup.yaml) and [first facts](../atoms/sylow/grp.sylow.first-facts.yaml) (a–c) as quoted inputs. Use only the full-order-to-maximal direction in the seat example. |
| `sylow/03-conjugacy-and-counting.md` 96–121, 124–133 · G.sylow.021, .017 | [Comparison](../atoms/sylow/grp.sylow.pair-one-sylow-conjugating-the-others.yaml) supplies the order-two subgroup with (1 2). We change the actor and do not claim its A₄ comparison. Quote only [normaliser lemma](../atoms/sylow/grp.sylow.normaliser-p-elements.yaml) part 1. |
| Same 144–152, 290–311 · G.sylow.002, .003 | Reuse [counting](../atoms/sylow/grp.sylow.counting.yaml) part 2 and [proof A](../atoms/sylow/grp.sylow.counting.proof-orbit-stabiliser-on-sylows.yaml) line 301. The new statement retains the singleton too. Parts 1 and 3 need further inputs, including conjugacy. Neither is a gate here. |
| Same 729–755 · G.sylow.028 | The [ordering exercise](../atoms/sylow/x.grp.sylow.conjugacy-and-counting.06.yaml) and [solution](../atoms/sylow/x.grp.sylow.conjugacy-and-counting.06.solution.yaml) use this argument. The new challenge asks for the actor, its enlargement and an actual example. Keep the old distractors separate. Revisit line 752 on review. The centre example uses the entire p-group, with no change of actor. |
| `actions/08-fixed-point-congruence.md` 123–136, 176–203 · G.actions.024, .025, .032 | [Theorem](../atoms/actions/grp.actions.fixed-point-congruence.yaml), [orbit proof](../atoms/actions/grp.actions.fixed-point-congruence.proof-orbit-sizes-are-powers-of-p.yaml), [corollary](../atoms/actions/grp.actions.fixed-point-exists.yaml) and [remainder proof](../atoms/actions/grp.actions.fixed-point-exists.proof-read-the-congruence.yaml). The [split successor](../atoms/actions/grp.actions.p-group-fixed-point-count-congruence.yaml) omits orbit sizes. The central-step proof is a different route. |
| `actions/01-actions.md` 103–115, 134–144, `02-orbit-stabiliser.md` 91–97, 115–122, 289–297 and `03-transitive-and-regular.md` 151–157 · G.actions.001, .025, .027, .030 | Use the left action, simultaneous fixed points, natural S₃ action, orbit, index and finite count and the orbit partition. |
| `actions/02-orbit-stabiliser.md` 101–107 · G.actions.037 | The [stabiliser definition](../atoms/actions/grp.actions.stabiliser.yaml) specifies H by the moves fixing seat 3. |
| `actions/06-class-equation.md` 144–159 and `07-subgroups-and-subsets.md` 145–155 · G.actions.005 | Distinguish conjugation on elements from conjugation on whole subgroups. [Part 3](../atoms/actions/grp.actions.conjugation-on-subgroups.yaml) gives R ≤ N(R), separately from the Sylow normaliser lemma. |
| `cosets/07-conjugation.md` 199–206, `08-normal-subgroups.md` 270–293 and `12-centre-and-centralisers.md` 162–172 · G.cosets.004, .035, .002 | Use the conjugate subgroup, the normaliser and the centre. |
| `permutations/01-cycles.md` 100–113, 121–131 · G.permutations.036, .029, .007 | Symmetric group convention, factorial count and swap notation. |
| `lessons/techniques/registry.yaml` 128, 162, 168, 174 · G.techniques.036, .016, .031, .028 | Restrict the action, count modulo p, make orbit sizes divide the group order and interpret fixed points. See the named occurrences in the counting solution and Sylow proof. |

[Blueprint](../migration/source/blueprint/clusters.yaml) 187, 205, 236,
[actions plan](../migration/source/groups/actions/plan.yaml) 258–269 and
[Sylow plan](../migration/source/groups/sylow/plan.yaml) 58–74 distinguish
these outcomes. The [crosswalk](../migration/crosswalk.json) preserves
the split fixed-point marker. No [pending citation](../migration/pending-references.json)
gets an exact new target. In local snapshots of #120 and #167 at
`965f6f91` and #169 at `96bcf7e5`, changes to the fibre count, exercises,
Frattini and SL₂ arguments leave these source targets untouched. Keep
both open proposals, the #168 review and all held work separate.

## Replay

Follow the [browser instructions](../study/README.md#reproduce-the-checks).
Use the project's existing Lean, Mathlib and TauCeti pins. Run Lake serially.

```sh
python3 tools/validate.py
python3 tools/validate_atoms.py --report
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests/test_fixed_points.py
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/fixed-points.test.cjs
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build && lake env lean ../tests/fixed_points.lean)
```

The writer built `Arche.Lessons.Actions.FixedPoints` (3,178 jobs)
on `5472358c` with these additions, using an isolated copy of the
matching pinned dependency cache. The test import included both
TauCeti modules. The 15 printed declarations reported only
`propext`, `Classical.choice` and `Quot.sound`. The project-wide
build belongs to integration. After synchronising `edeecaea` the
pins and module inputs were unchanged. The graph and anchor checks,
catalogue, two focused Python tests and eight offline Chromium checks
at 320 pixels passed with Playwright 1.65.2. The cluster has 14 drafts,
two proofs with exact targets, 14 records with prerequisites and five
reasoned links.

The repair of `a0489678` against `fb96564a` records orbit and action
definitions at direct entry, separates the two normaliser facts and
traces the stabiliser to its return batch. The catalogue, graph,
anchor check, seven focused Python tests and eight offline browser tests
passed. The Lean inputs and pins were unchanged, so the module check
above was not repeated for this repair.

This is writer evidence. The finite examples are Lean proofs for these
actions. There is no separate Sage search, least-order claim, independent
reading or owner acceptance here.

## Residual keys

* Opening `M088/M088.q01/fixed-points/by-orbits` covers the orbit count,
  known singleton and Sylow restriction. Preserve the alternate central-step
  argument, normaliser lemma proofs and the remaining uses for their own returns.
* Next `M088/M088.q02/counting/compare-actions`. Compare the two counting
  proofs and the higher-power orbit argument, separating the index,
  ordinary congruence and extra intersection condition. Reuse the named
  singleton step. Reconcile all parts before claiming the counting theorem.
* M088.q03 retains transfer across conjugate stabilisers, M088.q04
  normaliser growth and finiteness, M088.q05 projective orbit counts.
* Preserve `M088/G.pgroups.001–085/survey/return` and
  `M088/G.sylow.001–058/survey/return` under #250. All 143 batches still
  have work. Only the uses above enter this return. Inspect for example
  `python3 tools/work.py coverage --cluster sylow --unit G.sylow.003`.
  Permutations, actions, cosets and techniques retain their own owners.
