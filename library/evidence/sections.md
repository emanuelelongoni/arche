# Can you change the lifts?

M079 · [#241](https://github.com/emanuelelongoni/arche/issues/241) ·
[Read offline](../study/sections.html) · [Drafts](../atoms/sections/) ·
[Blueprint](../clusters/sections.json) · [Proofs](../../lean/Arche/Lessons/Sections.lean) ·
[Public import](../../tests/sections.lean)

## Reading choices

* [The table](../study/sections.html#lifts) needs multiplication and arithmetic
  modulo 7 and 3. Take the displayed group as given. The shorter reading
  retains the conventions for a reader who knows sections. Try to make all
  nine entries zero at once. The hints separate measuring a difference from
  choosing the new lifts.
* [The proof](../study/sections.html#argument) starts anew with an arbitrary
  extension, given a section. It needs homomorphisms, conjugation, the
  inverse of a product and cancellation. The room calculation at the end
  substitutes one actual change into the abstract formula.
* [The other side](../study/sections.html#right) gives the product and
  differential locally. Compare the chosen side and the sign against
  one product. Changing the sign alone and leaving the right-hand data
  unchanged give two distinct wrong answers. The hints ask first about
  order and then about the arguments in the formula.
* Visit [the counters](../study/balance.html) to compare allowed changes
  of representatives. This is an analogy. Return by closing the second
  tab. No earlier visit or solution is assumed. The two exercises share
  a group and technique, so seeing one solution qualifies later practice.
  Native disclosures work offline. Browser Find can open them with scripts
  disabled. Notes are editable in the open tab until reload. No grade,
  durable history or release is recorded.

## Existing work and the sign

At archived revision `376511c9`, paths below start in
`lessons/groups/extensions/`. The groups are the fixed return batches
from `ca3c72a9`. This inquiry does not dispose of a return batch.

| Batch | Exact use or boundary |
| --- | --- |
| G.extensions.009 | [Factor set](../atoms/extensions/grp.extensions.factor-set.yaml), 03-factor-sets.md 142–153, and its [proof](../atoms/extensions/grp.extensions.factor-set.proof-associativity-is-the-cocycle-identity.yaml), 209–252. Extract item 1, the unique cochain in item 2, its converse and the positive change law. Keep the same two bracketings and inverse expansion. The class, equivalent extensions and classification still belong to the larger target. |
| G.extensions.009, .022 | [Extension](../atoms/extensions/grp.extensions.extension.yaml) and [outer action](../atoms/extensions/grp.extensions.outer-action.yaml), 01-extension-problem.md 118–151. Use the abelian part of the proof at 226–257. The extra right factor acts trivially. Right action notation requires inversion of the quotient element. |
| G.extensions.025, .008 | [Section](../atoms/extensions/grp.extensions.section.yaml) and [splitting](../atoms/extensions/grp.extensions.split-extension.yaml), 02-split-extensions.md 122–131. The zero-room choice uses the same formula as [the standard split](../atoms/extensions/grp.extensions.eg-standard-split.yaml), 247–249. Use it as a witness, without classifying complements. |
| G.extensions.027, .016 | [Cochains](../atoms/extensions/grp.extensions.two-cocycle.yaml), 03-factor-sets.md 125–141, items 1–3 for notation only. The [older witness](../atoms/extensions/grp.extensions.false-nonzero-factor-set-means-nonsplit.witness.yaml), 376–386, uses a cyclic middle group and claims minimality. Our witness targets the same false claim with a nontrivial action and no minimality claim. |
| Neighbouring exercises | [01](../atoms/extensions/x.grp.extensions.factor-sets.01.yaml), 409–438, compares two sections of the order-nine cyclic group. [07](../atoms/extensions/x.grp.extensions.factor-sets.07.solution.yaml), 559–579, asks for the missing slide, which occurs at `expand` here. Both new tasks are distinct. The step uses [choosing a section and measuring failure](../atoms/techniques/tech.choose-a-section-and-measure-its-failure.yaml). |

The blueprint anchor `grp.extensions.factor-set` and the proof resolve
directly in the live catalogue and crosswalk. No pending target is
supplied. In local #167 `965f6f91` and #169 `96bcf7e5` the extension
change is to central-extensions exercise 06. The conjugate definition
receives extra prerequisite metadata. These drafts take no credit for
#120 or #168, leave those revisions alone and release no held work.
M089 [#251](https://github.com/emanuelelongoni/arche/issues/251) at the
local comparison `9c7df140` keeps the C₄ and V₄ return. The general
change law here can be reused separately from that example.

The [source map](../sources/A.p680-683.sections.json) records the supplied
corrected reprint of Aluffi, *Algebra, Chapter 0*. The local copy matched
the edition digest. In IX §7.6, PDF 680, printed 657, the paragraph at
y 307.3 points uses all functions on tuples. The computation beginning at
y 459.6, immediately below Proposition 7.16, puts the action on the left.
Aluffi’s finite G and module M correspond to Q and A. Moving the final
+c(x) in front yields the same sign as the group proof. Normalisation
comes from the two chosen sections. No assertion here identifies the
two cohomology quotients or computes derived invariants. The passage
belongs to M058. All practice and the comparison with the extension
proof are Archē contributions under M079.

## Proof correspondence

The namespace is `Arche.Sections`. A `GroupExtension (Multiplicative A) G Q`
retains exactness, injectivity and surjectivity. `inc` takes the additive
coordinate through `ofAdd`. A section supplies a right inverse. The value
at 1 is imposed explicitly when needed. There is no finiteness hypothesis
on this extension and no assertion that a section was constructively chosen.

| Consumer | Public declarations and decisive steps |
| --- | --- |
| [Action](../atoms/sections/grp.sections.action.proof.yaml) | `act` transports Mathlib’s restricted conjugation automorphism back to A. `lift` projects the difference of two lifts and uses commutativity only in the kernel. `laws` takes the identity and product as lifts, and inverts the product for the right convention. `move` multiplies by the lift on the right. |
| [Cocycle](../atoms/sections/grp.sections.cocycle.proof.yaml) | `extract` uses the projected triple and injectivity. `entry` and `pair` are the two versions of the defining equation. `margins` uses normalisation. `first` and `lastPair` expand each bracketing before `cocycle` cancels on the right and pulls back through i. |
| [Change](../atoms/sections/grp.sections.change.proof.yaml) | `readChange` pulls back t(x)s(x)⁻¹, proving uniqueness even before the change formula. `make` proves the converse for any normalised c. `expand` reverses the final product, slides the correction and collects in A. `change` assembles existence, uniqueness and the formula. |
| [Sign](../atoms/sections/grp.sections.sign.proof.yaml) | `reorder` is additive algebra for an arbitrary function and action expression. `sign` instantiates it and `aluffi` substitutes it in the section calculation. |
| [Group](../atoms/sections/grp.sections.room.yaml) and [multiplier](../atoms/sections/grp.sections.multiplier.yaml) | In the `Room` namespace `mult_prod`, `scale` and `turn` construct the action. `extension` uses Mathlib’s semidirect product extension. `product`, `onLeft` and `roomAction` check the product and recover the same action from conjugation. |
| [Table](../atoms/sections/x.grp.sections.lifts.solution.yaml), [witness](../atoms/sections/grp.sections.miss.yaml) and [return](../atoms/sections/grp.sections.return.yaml) | `rooms` projects the actual defining equation and subtracts the destination room. `table` checks the nine entries. `respects` multiplies the constant-room choices. `lifts` checks both sections, all corrections and differences, the nonzero entry and the actual splitting. `miss` rules out multiplicativity of the first section at the stated pair. `compareChange` applies `aluffi` to the two sections on every pair. |
| [Right correction](../atoms/sections/x.grp.sections.right.solution.yaml) and [witness](../atoms/sections/grp.sections.swap.witness.yaml) | `rightLift` uses right multiplication. `fromRight` recomputes the left coordinates. `side` compares the actual product with the destination lift and checks 3, 4 and 6 separately. Hints in both problems ask for intermediate inputs to these calculations. |

## Reproduce

Use the [offline setup](../study/README.md#reproduce-the-checks). Run
expensive checks one at a time.

```sh
python3 tools/source.py grp.sections.differential
python3 tools/source.py grp.sections.change.proof
python3 tools/work.py coverage --edition A --passage A.p680-683 --unit A.p680-683
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_sections.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/sections.test.cjs
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build && lake env lean ../tests/sections.lean)
python3 tools/validate_atoms.py --lean-checks > lean/.lake/sections-namechecks.lean
(cd lean && LEAN_NUM_THREADS=2 lake env lean .lake/sections-namechecks.lean)
```

Writer checks for `c99b4f5c` on integration base `d0db9dd1` used an
isolated copy of the matching cache. Lean 4.37.0-rc1, Mathlib `6ebcce37`,
TauCeti `1ecb9b50`. The pinned incremental build passed (18,567 jobs).
The public import through `Arche` with TauCeti action and Yoneda imports
passed. Of 17 reported axiom footprints, `reorder` used none and the
others used only `propext`, `Classical.choice` and `Quot.sound`.
Finite arithmetic uses kernel-checked reduction. No separate Sage or GAP
replay, minimality search or mathematical credit for a declaration lookup.
All 756 generated catalogue declaration checks passed. The structural checks passed with 19 drafts, four exact proof targets,
19 records with prerequisites and ten reasoned links. Seven offline
Chromium checks passed at 320 pixels with Playwright 1.65.2. The tests
include direct entry to each exercise in both scripting modes and
keyboard return with the notes intact.

After integrating `013ea0f9` at `cebb5b34`, the repair at `61b46dcf`
separates the [action laws](../atoms/actions/grp.actions.action.yaml)
from [composition in Aut(A)](../atoms/homomorphisms/grp.homs.automorphism-group.yaml)
in the statement, proof and degree-one convention. The latter uses an
arbitrary abelian coefficient group A. All four hints name inputs from
their own task. The updated action fingerprint reuses the `c99b4f5c`
public import. Its Lean file, test, toolchain, Lake file and manifest
were byte-identical. Only the prerequisites in the statement and proof
changed. The aggregate project has new imports from integration and its
fresh build belongs to the integration check.

Independent mathematical and assembled readings on the proposed tip are
pending, as is owner acceptance. This guide and the indexed imports are
writer evidence only. Keep the two original tasks distinct from the M058
survey and the G return batches.

## Continuing keys

Under #241, retain both opening keys
`M079/M079.q01/survey/investigation` and
`M079/M079.q02/survey/investigation` for review of the action and
section calculations respectively. In particular test the distinction
between a right action and a correction placed on the right, and re-read
the return without having opened the table.

| Remaining key | Next mathematical demand |
| --- | --- |
| M079/M079.q03/survey/investigation | Start here. Revisit G.extensions.019, [group from a cocycle](../atoms/extensions/grp.extensions.group-from-cocycle.yaml). Expand both bracketings of the twisted product and prove both implications. Then verify both inverse equations, exactness, the induced action and recovery of f. |
| M079/M079.q04/survey/investigation | Compare all and normalised cochains on the quotient. Recover items 3–4 of the factor-set theorem including both directions of classification and the split-class criterion. |
| M079/M079.q05/survey/investigation | Construct derived invariants and identify the same differential. Coordinate IX.7.17 (PDF 684) with M058. |
| M079/M079.q06/survey/investigation | Compare projective and injective computations with explicit maps. |
| M079/M079.q07/survey/investigation | Give the two filtrations of the double complex, with indices and signs. |
| M079/M079.q08/survey/investigation | Justify convergence and identify the edge maps. |
| M079/M079.q09/survey/investigation | Preserve the intact IX.9.10 challenge, PDF 720. Coordinate with M058 and supply the construction, including the exercise dependencies. |
| M079/M079.q10/survey/investigation | Identify the abutment and prove naturality. |

M058/A.p680-683/survey/source remains open for all other occurrences
and for the proof of Proposition 7.16. This slice uses its displayed
low-degree convention. Coordinate M058/A.xIX.7.17/survey/source and
M058/A.xIX.9.10/survey/source with [#221](https://github.com/emanuelelongoni/arche/issues/221).
