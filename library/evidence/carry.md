# Can a switch remember two clicks?

M089 · [#251](https://github.com/emanuelelongoni/arche/issues/251) ·
[Offline study](../study/carry.html) · [Drafts](../atoms/carry/) ·
[Blueprint](../clusters/carry.json) · [Lean](../../lean/Arche/Lessons/Carry.lean) ·
[Public import](../../tests/carry.lean)

## What changes on a second reading?

* Start at [the switches](../study/carry.html#switch) with addition of
  residues, subgroups, kernels and isomorphisms. A reader who knows
  extensions can skip the vocabulary. The two hints separate finding
  the fibres from testing one sum. A series of length two need not
  exhibit the class. A lift which fails need not be the only lift.
* Try [ten positions](../study/carry.html#ten) cold or after either
  machine. The change to C₅ makes the units of the error matter. The
  first hint asks for hidden units. The second asks how many copies of
  the adjustment enter. This question shares a method with the first.
  Seeing a worked comparison qualifies subsequent practice.
* Start with [the general proof](../study/sections.html#argument) if
  the change law is familiar. From [the lamp](../study/carry.html#change)
  follow the same link, then [the inverse](../study/carry-change.html).
  Close each extra tab to recover the note. On the lamp, the
  quotient identity is 0 and the quotient law is addition. In the general proof multiplication in the quotient
  makes that identity 1. In both, c measures new minus old on the left.
  Return with one question. Does the value at (1,1) move when you
  choose the other lift? The answer depends on doubling in the kernel.
* All three starts are local. There is no prerequisite visit, grade,
  durable history or mastery claim. With scripting off the native
  disclosures work, though browser Find can open one. Keep the tab
  open to edit the notes until reload. The inherited proof page keeps
  the YAML available to download because some browsers download local
  YAML even when asked to open it.

## Source and overlap

These are original Archē tasks. The inclusive spans in each new atom
locate the public HTML. The inherited source prefix is
`lessons/groups/` at [376511c9](../migration/revision.json).
Batch numbers refer to the unrenumbered [inventory](../../commission/groups.csv)
at `ca3c72a9`. The two openings take no credit for a printed exercise.

| Unit | Occurrence and exact use |
| --- | --- |
| G.nilpotent.002, .027, .008 | [Central series](../atoms/nilpotent/grp.nilpotent.central-series-definition.yaml) in nilpotent/01-central-series.md 103–109. Use the commuting-modulo condition. [Class](../atoms/nilpotent/grp.nilpotent.nilpotent-group.yaml) and [abelian example](../atoms/nilpotent/grp.nilpotent.eg-abelian-is-class-one.yaml) in 02-nilpotent-groups.md 140–150, 364–366. Exhibit the extra term and remove it. No equivalence of the general series tests is taught. |
| G.extensions.009, .015 | extensions/01-extension-problem.md 118–135 and 337–345. Use [the exact maps](../atoms/extensions/grp.extensions.extension.yaml) and the first pair from [the witness](../atoms/extensions/grp.extensions.false-kernel-and-quotient-determine-group.witness.yaml). Replace the mention of squares by complete tables. Omit the second pair and minimality. |
| G.extensions.025, .013, .056 | 02-split-extensions.md 122–131, 259–267 and 314–337. Compare [sections](../atoms/extensions/grp.extensions.section.yaml) with [splittings](../atoms/extensions/grp.extensions.split-extension.yaml) and retain the failed equation in the [C₄ witness](../atoms/extensions/grp.extensions.false-every-extension-splits.witness.yaml). The new false claim is restricted to central extensions with both ends C₂. [Exercise 01(a)](../atoms/extensions/x.grp.extensions.split-extensions.01.yaml) asks for three counts. It still owns the count without normalisation and the other groups. |
| G.extensions.009, .016 | 03-factor-sets.md 142–153, 209–252 and 376–386. Use the [factor equation](../atoms/extensions/grp.extensions.factor-set.yaml) and the expansion in [item 2](../atoms/extensions/grp.extensions.factor-set.proof-associativity-is-the-cocycle-identity.yaml). The [older witness](../atoms/extensions/grp.extensions.false-nonzero-factor-set-means-nonsplit.witness.yaml) uses C₆ and measures the reverse change in the even subgroup. Here C₁₀ and all five forward adjustments give a separate witness to its exact false claim. |
| G.extensions.002, .025 | 04-central-extensions.md 128–159 and 218–235. [Centrality](../atoms/extensions/grp.extensions.central-extension.yaml) removes the action. The standard pair section realises the [coordinate map](../atoms/extensions/grp.extensions.split-central-is-direct.proof-multiply-in-coordinates.yaml). Testing abstract isomorphism by doubling is separate. The [cyclic theorem](../atoms/extensions/grp.extensions.central-extensions-of-cyclic.yaml) also treats arbitrary n, equivalence and classification. |
| G.extensions.040 | 05-derivations-and-schur-zassenhaus.md 620–642. [The bad division](../atoms/extensions/x.grp.extensions.derivations-and-schur-zassenhaus.08.solution.yaml) also uses C₄. We test every change instead of averaging. |
| G.foundations.001, .012, .038 | foundations/02-group-axioms.md 115–117, 277–298 and 03-first-consequences.md 106–118. Commuting summands, residues, order of inversion and cancellation. |
| G.homomorphisms.025, .026, .029, .030 and G.products.010 | homomorphisms/01-homomorphisms.md 108–142, 146–151 and products/01-direct-product.md 158–172. Map tests, kernels, isomorphisms and coordinate addition. |

M079 [#241](https://github.com/emanuelelongoni/arche/issues/241) at
`9b167e4a` is part of integration revision `0ed83507`.
[The M079 guide](sections.md) and [its public map](../sources/A.p680-683.sections.json)
locate the action and change formula. The local argument reuses the
M079 proof through its actual import. It does not depend on the
room example or the comparison to a printed convention.
The crosswalk resolves the inherited factor-set proof and preserves
the central-series definition with its separate successor. No new
spelling here resolves a pending reference.

Local #167 `965f6f91` and #169 `96bcf7e5` each change one extension
exercise, central-extensions 06, by a citation to the binary tetrahedral
group. In nilpotent they change the maximal abelian normal subgroup and
Hall–Witt proofs and add 22 Fitting and minimal non-nilpotence records.
Those changes are separate from the uses above. Keep #120 and #168
ownership and all holds. These drafts neither edit nor approve the
pending work.

## Proof map

In `Arche.Carry`, `Ext` is a Mathlib `GroupExtension` with multiplicative
tags on the additive groups. Thus `ofAdd 1` is the lit value and the
multiplicative identity is `ofAdd 0`. The input `A` is abelian.
The change proof assumes only an additive group structure on E and
centrality of the image. No cardinality assumption on A or E enters
that proof.

| Draft and step | Declaration and boundary |
| --- | --- |
| [Chains](../atoms/carry/grp.carry.chains.proof.yaml) | `machine` packages the addition, injectivity, exactness and onto checks in `dial` and `pair`. `filtration` takes a nonzero kernel move and a visible move. `chains` supplies 2 and 1, then (1,0) and (0,1). Each swap has difference zero. The first upper centre is the whole group and class zero would force the kernel move to be zero. |
| [Tables](../atoms/carry/grp.carry.tables.proof.yaml) | `both` and `switches` prove both directions of the exhaustive lists. `table` checks the three margins and the doubled lift. `dialDoubles` distinguishes the residue 2 from its label 1. `allTables` assembles these four functions. `asSection` and `readTable` use the M079 pair equation, right cancellation and injectivity to identify every label. |
| [Central witness](../atoms/carry/grp.carry.obstruction.yaml) and [splittings](../atoms/carry/grp.carry.contrast.proof.yaml) | `Splits` starts with a bare right inverse preserving sums. `obstruction` derives normalisation by cancellation, catches both lifts at (1,1) and includes centrality. `pairSums` uses each zero table. `splittings` exhibits one section and verifies all normalised choices. |
| [Products](../atoms/carry/grp.carry.products.proof.yaml) and [opening solution](../atoms/carry/x.grp.carry.switch.solution.yaml) | `product` checks the coordinate formula and both arrows, `noProduct` doubles the image of 1 and uses injectivity. `switchAnswer` assembles the entire solution. |
| [Practice](../atoms/carry/x.grp.carry.ten.solution.yaml) and [second witness](../atoms/carry/grp.carry.miss.yaml) | `wheel` supplies exactness. `initial` and `twoPresses` compute the initial and adjusted sums before reading their labels. `labels` checks all five and `working` proves both directions. `repair` gives the actual splitting. `miss` checks the nonzero M079 factor of the initial normalised section in that same extension. |
| [Inverse](../atoms/carry/grp.carry.inverse.yaml), [specialisation](../atoms/carry/grp.carry.change.proof.yaml) and [return](../atoms/carry/grp.carry.return.yaml) | Reuse `Arche.Sections.expand` for the inverse order, slide and left sign. `adjust` takes the new section from `Arche.Sections.make`, invokes `expand` with `slide` and evaluates at the corner. `returnToDials` specialises this to arbitrary starting sections and adjustments for both four-state machines and the stated adjustment for ten positions. |

## Reproduce

Use the [study setup](../study/README.md#reproduce-the-checks). Run
large checks one at a time in the pinned workspace.

```sh
python3 tools/source.py grp.extensions.factor-set.proof-associativity-is-the-cocycle-identity
python3 tools/source.py grp.sections.change.proof
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_carry.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/carry.test.cjs
mkdir -p build/dot_sage && DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/grp.carry.sage.py
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build Arche && lake env lean ../tests/carry.lean)
python3 tools/validate_atoms.py --lean-checks > lean/.lake/carry-catalogue.lean
(cd lean && LEAN_NUM_THREADS=2 lake env lean .lake/carry-catalogue.lean)
```

## Writer checks

The incremental Lake build on integration base `12c39fac` used an
isolated copy of the matching local cache. Lean 4.37.0-rc1, Mathlib
`6ebcce37` and TauCeti `1ecb9b50`. The project build passed (18,575
jobs), as did the public import with the action and Yoneda modules.
All 16 printed axiom reports listed only `propext`, `Classical.choice`
and `Quot.sound`. The 805 catalogue declaration lookups passed. Those
are checks of accessibility. The [Sage 10.10 replay](replays/grp.carry.sage.json)
checks only the four entries for each of the nine switches. It solves
the equations in the middle groups independently of the change law.

The graph and anchor checks passed. The catalogue reports 22 drafts
with prerequisites, five exact proof targets and seven links. The
focused Python checks for this reading and M079 passed. Nine offline
Chromium tests with Playwright 1.65.2 exercised the 320-pixel layout,
both direct entries, scripting on and off, keyboard detours and
retention of notes. These checks do not establish learning outcomes.
Independent mathematical and assembled readings of the actual
revision and owner acceptance remain open. On the next reading try a
non-normalised right inverse first and check the transition to the
homomorphic case.

## Continuing work

Retain `M089/M089.q04/survey/investigation` under #251. Check this
opening independently, then compare the cyclic lift invariant for
general n, including the condition for a correction to remove it.
The other 124 allocation units remain open. No entire return batch
is discharged. The [inventory](../../commission/groups.csv) holds
G.extensions.001–061 (725 IDs) and G.nilpotent.001–059 (707 IDs).
Both sets matched the live filenames at `12c39fac`. Keep the 22
new drafts alongside them without renumbering. For each batch retain
`M089/G.<cluster>.<number>/survey/return` and reconcile deltas
before claiming.

| Continuing key | Next bounded demand |
| --- | --- |
| M089/M089.q01/survey/investigation | Start here. Compute a strict central series in the three-by-three unitriangular group over C₂, and use one noncommuting pair to exclude class one. |
| M089/M089.q02/survey/investigation | Compare section and complement in the two directions of the semidirect product construction. |
| M089/M089.q03/survey/investigation | Vary a lift in a nonabelian kernel. Separate the induced outer class from conjugation by the representative. |
| M089/M089.q05/survey/investigation | Test the commutator pairing and left factor entries on two lifts. |
| M089/G.extensions.009/survey/return | Coordinate the remaining equivalence and classification arguments with M079.q03–04. Keep its cocycle construction and both directions open. |
| M089/G.nilpotent.002/survey/return | Supply the general normality and central-factor equivalence separately from the two abelian examples. |
