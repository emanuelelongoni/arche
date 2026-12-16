# Can you clear both counters?

M050 · [#213](https://github.com/emanuelelongoni/arche/issues/213)
under [#170](https://github.com/emanuelelongoni/arche/issues/170).
Try [the counters](../study/balance.html) or
[the transfer](../study/balance.html#transfer) before opening this guide.
Key `M050/A.p194-197/complex/counters` · [blueprint](../clusters/balance.json)
· [sixteen draft atoms](../atoms/balance/).

## Where to start

* Try reaching home with integer arithmetic. The first hint compares
  reachable readings from two starting points. The second names a
  diagonal pair and offers a place to start. A learner with no quotient
  vocabulary can stop after step 1 with a counterexample. A reader
  comfortable with kernels can skip the reminder. Both entries keep
  the complex and exactness tests and the conditional quotient beside
  the attempt, even when the reminder is skipped.
* In [M048](../study/set-quotients.html#gate), ask what a stamp must
  tell you about the tickets in one pile. Close that tab to recover the
  open question. The [class law](../atoms/cat-quotients/cat.quotients.class-law.yaml)
  is optional. Here, beyond having a single label on a class, we want
  distinct classes to receive different labels and addition to agree.
  The solution checks each demand from the readings themselves.
* For steps 2 and 3 use [linear maps](../atoms/balance/mod.balance.linear.yaml)
  of unital left modules over the same ring. The general argument
  assumes the kernel and image are submodules and uses the quotient
  module theorem. For its additive rules see
  [quotient groups](../atoms/cosets/grp.cosets.quotient-group.yaml).
  We compare representatives in the order first minus second.
  Step 4 uses [residue arithmetic](../atoms/foundations/grp.foundations.eg-residues-under-addition.yaml)
  and the [isomorphism test](../atoms/homomorphisms/grp.homs.isomorphic-groups.yaml).
  Step 5 returns to just one input. There is no need to identify
  other possible quotients to disprove this particular inclusion.
* Enter [practice](../study/balance.html#transfer) on its own with
  signed integers. The first hint asks who picked the data. The next
  offers a candidate input. The solution checks the two inclusions
  independently and uses the vanishing criterion. The return states
  both counter rules again, so no attempt or earlier example is
  presumed. Compare reading off an input with having to solve a
  divisibility problem. Keep notes on paper or in the open tab.
  This preview offers worked comparison without automatic grading
  or a durable study history. Without scripts, browser Find can open
  a native disclosure.

## Follow the proofs

[Lean source](../../lean/Arche/Lessons/Balance.lean) ·
[project import](../../lean/Arche/Lessons.lean) ·
[public checks](../../tests/balance.lean).
In `Arche.Balance`, the generic incoming and outgoing arrows are
`a` and `b`. The counters use `f`, `g`, then `h`. The transfer uses
`p` and `q`. All results concern one middle term. A three-term complex
has precisely these data with zero arrows outside. No general theorem
on chain maps or abelian categories is invoked.

| Consumer | Steps to inspect |
| --- | --- |
| [Composite criterion](../atoms/balance/mod.balance.test.proof.yaml) | `test` obtains a preimage, then reverses direction by applying the inclusion to each value. It allows unrelated universes for the ring and three modules. `tails` gives both orders of composition with a zero map, using preservation of zero in one direction. |
| [Vanishing](../atoms/balance/mod.balance.vanishing.proof.yaml) | `boundaries` takes the range of a map into the kernel using the composite equation. `memBoundaries` checks that membership is exactly membership in the original range. `sameClass` and `zeroClass` apply the submodule quotient rules. `vanishing` uses each kernel vector, then represents an arbitrary class using surjectivity of the quotient map. |
| [Missed pair](../atoms/balance/mod.balance.filled.witness.yaml) | `lit` and `reached` give both membership tests in ℤ². `still` and `missed` evaluate the composite and the effect of every turn. An integer equation in the first entry rules out the pair (1,1) and yields strict inclusion. |
| [Counters](../atoms/balance/x.mod.balance.counters.solution.yaml) | `turn` tests a specified signed number of clicks. `labels` compares differences and invokes the divisibility test for integer casts into `ZMod 2` in the matching order. `everyLit` supplies all diagonal representatives. `label` uses the forward implication for independence, and `parity` uses the converse for injectivity after `everyRecord`. Surjectivity uses the integer lift of a residue. The addition rule comes from integer addition on first entries. `AddEquiv.ofBijective` packages the isomorphism. Evaluating it on the class of (1,1) excludes zero. `counters` assembles the answer including the change. |
| [Changed arrow](../atoms/balance/mod.balance.changed.witness.yaml) | `changed` calculates the new composite for all integers and uses 1 to disprove containment. The zero-composite argument required by `boundaries` cannot be supplied. |
| [Transfer](../atoms/balance/x.mod.balance.transfer.solution.yaml) | `balanced` evaluates the composite. `negative` solves the kernel equation, `recover` chooses the first entry and `transfer` proves equality and applies `vanishing`. `fromHome` checks the reverse problem on returning to the counters. |

## Printed sequence and prior work

The corrected reprint of Paolo Aluffi, *Algebra, Chapter 0*, matched
the SHA-256 in the [public map](../sources/A.p194-197.complex.json).
It gives nine physical positions and separate Archē origins for the
tasks, witnesses and arguments. These are original exercises. No
printed exercise is credited here.

* III §§5.1–5.3, PDF 180–181 and 183–184, printed 157–158 and
  160–161. Definition 5.2 and the laws before Example 5.4 fix the
  setting. Example 5.9 and Claim 5.11 are quoted. Preserve their
  proofs, especially the scalar action on classes, for the §5 survey.
* III §7.1, PDF 197–198, printed 174–175. Start at the descending
  diagram on 197. Take the image inclusion and the distinction
  between local and global exactness. Retain the manifold motivation,
  both pictures and the warning about comparing gaps between degrees.
* III §7.3, PDF 201, printed 178. Use Definition 7.6 and the equivalences
  below it. The worked proof of each implication here is Archē’s.
  [Coverage](../../commission/coverage/A.p194-197.complex.json) assigns
  both proof imports to the opening map, with backlinks in the
  prerequisite blocks and the later block.
* Keep the previous M050 maps for [ring conventions](../sources/A.p142-145.divisors.json),
  [the singleton](../sources/A.p142-145.zero-ring.json) and
  [Wedderburn](../sources/A.p146-149.wedderburn.json). See
  [the existing guide](witt.md) for III.2.9–11. The
  [crosswalk](../migration/crosswalk.json) and pending ledgers yield
  no matching middle quotient calculation. The
  [group short sequence](../atoms/homomorphisms/grp.homs.short-exact-sequence.yaml)
  has endpoint conditions and the
  [derivation quotient](../atoms/extensions/grp.extensions.first-cohomology-from-derivations.yaml)
  has differentials tied to a group action. Keep those claims and
  their routes separate. The step checking parity uses
  [representative independence](../atoms/techniques/tech.check-well-definedness.yaml).
  No inherited atom, pending group assignment or status changes here.

## Continue M050

Retain `M050/<unit>/survey/source` for the seventeen blocks
`A.p142-145` through `A.p206-209` and all 130 starts
`A.xIII.<section>.<number>`. The seven section counts are 17, 19, 17,
24, 18, 18 and 17. Reconcile existing maps before claiming. The
new slice completes no whole passage.

1. Next take `M050/A.xIII.7.1/trivial/exact`, PDF 206, printed 183,
   y 211.6. Handle the whole displayed challenge. The actual
   consumer is Corollary 7.12 on PDF 205–206, printed 182–183,
   which invokes this exercise at y 91.2 on 206 to eliminate two
   cokernels. The arrow of dependence runs from that proof to 7.1.
   Keep the snake lemma’s omitted proof on PDF 205 at y 346.2
   under `M050/A.p202-205/snake/chase`. In particular finish both
   exactness checks adjoining the connecting map.
2. Keep [M049’s handoff](mirror.md#continue-the-assignment)
   `M050/A.p190-193/free-module/injectivity`. III §6.3, PDF 191,
   printed 168, y 168.8, points to II.5.3 for injectivity of j.
   Test whether two names can be separated over the permitted zero
   ring before using that argument. Preserve the printed assertion,
   any necessary correction, the general mapping property and
   the proof of Claim 6.3 requested in III.6.1 as distinct demands.
3. `M050/A.p198-201/endpoints/short` starts with Example 7.1.
   Retain the other endpoint, splitting in §7.2, and Example 7.7
   across PDF 201–202. Keep all other §7 exercises open including
   every part of III.7.16 on PDF 208–209. Its hypothesis change
   concerns three columns and exact rows. Our altered knob does
   not supply that diagram.
4. For M051, IV §5.2 on PDF 251, printed 228, asks for a comparison
   with abelian short exact sequences. Track 1 versus 0 and the
   opposing naming conventions for extensions. Aluffi names the
   quotient first. The inherited group definition names the normal
   subgroup first.
5. For M053, VI on PDF 358, printed 335, reuses the decreasing
   indices in a rank calculation. For M056, VIII §2.4 on PDF 532,
   printed 509, track the actual tensor map before computing Tor.
   For M057, IX §3.1 on PDF 614, printed 591, bind the increasing
   convention and ambient abelian category anew. Keep the cone
   and the long exact sequence of §3.3 separate. M058 takes the
   anticommuting square and total differential on PDF 690–691,
   printed 667–668, before the filtration and limiting terms.
   M079 retains the two filtrations and IX.9.10. None of these
   later constructions is supplied by the two-arrow calculation.

## Reproduce

Use the [study setup](../study/README.md#reproduce-the-checks) from
the repository root. Start a fresh pinned environment with
`lake exe cache get` in `lean` if needed.

```sh
python3 tools/source.py A.p194-197.complex
python3 tools/source.py mod.balance.vanishing
python3 tools/source.py x.mod.balance.transfer
python3 tools/work.py coverage --edition A --passage A.p194-197
python3 tools/work.py coverage --edition A --passage A.p198-201
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_balance.py
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/balance.test.cjs
(cd lean && export LEAN_NUM_THREADS=2 && lake build && lake env lean ../tests/balance.lean && lake env lean ../tests/two_point_action.lean)
```

Writer checks at `daf43707` include the incremental Lean 4.37.0-rc1
build on `511db51e` with a private copy of a matching cache
(18,529 jobs), both importer runs and the TauCeti action and Yoneda
imports. Axiom reports use only `propext`, `Quot.sound` and, for
eight of the ten declarations, `Classical.choice`. The import
record fingerprints each proof and statement pair, certificate,
public test and pins. The same importer checks both solutions and
witnesses. There was no separate finite search or Sage replay.

The graph and anchor checks passed. The catalogue reports sixteen
drafts, two exact proof targets, sixteen explicit prerequisite lists
and seven reasoned links. The 64 pending citation targets are unrelated.
An independent reading of `09407f74` found that a reader entering
through the transfer had to open the counter solution for the definition
of homology. Skipping the reminder also hid both tests. Each entry now
gives its own tests and quotient before the hints. After merging
`154d300e`, three scoped Python tests and ten offline Chromium journeys
with Playwright 1.65.2 passed, including both reminder settings with
and without scripts at 320 pixels. The opening and worked answer were
also inspected at 360 pixels before the repair. Full regression
on integration, independent mathematical and teaching readings of the
actual revision, and owner acceptance are separate from these checks.
