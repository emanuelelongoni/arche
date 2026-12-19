# Which taps leave no echo?

[M056 · #219](https://github.com/emanuelelongoni/arche/issues/219) under
[#170](https://github.com/emanuelelongoni/arche/issues/170) ·
[First dial](../study/cyclic-tor.html#echo) · [New dials](../study/cyclic-tor.html#swap) ·
[Blueprint](../clusters/cyclic-tor.json) · [Drafts](../atoms/cyclic-tor/).

## Ways in

Try to make the machine's work invisible on a dial. A single tap
still moves the pointer. The first challenge is to distinguish a
missing input from a missing output and exhibit the failure of
injectivity. Recover the actual inputs from a length-one resolution.
Stop there or use a gcd to predict what changes with the counter.

For the guided route bring integer divisibility, additive maps and
residues. For the shorter route keep the handedness and the convention
for degree 0. Read [middle homology](../study/balance.html) in a second
tab if needed. The swap also uses ordinary arithmetic of positive gcds,
including coprimality after dividing by the gcd and Euclid's lemma.
Both problems give the homology prescription. The second can be
attempted on its own. It shares the tensor and resolution arguments
with the first. Its new demand is to find and justify the spacing,
including both directions of the divisibility test. Notes remain local
to the open tab. With scripting off native disclosures work but Find
can reveal answers.

## Source and overlap

The opening key is `M056/A.p531-534/cyclic-tor/first-resolution`.
[The source map](../sources/A.p531-534.cyclic-tor.json) records the
supplied corrected reprint by SHA-256. Physical pages 523–581 correspond
to printed pages 500–558. Each y is the top of the selected initial
span in points. The approach follows VIII §2.4 and its reprise in
§6.4. The exercise settings and explicit inverse arguments are original.

* `A.p523-526` gives the right and left inputs on 523, Definition 2.1
  on 524, the unit in Example 2.2 on 525 and the quotient construction
  from Lemma 2.3 on 525–526. Take the tensor rules as background.
* `A.p527-530` gives generators and the action on maps on 527, then
  Example 2.11 and Definition 2.13 on 530. Aluffi doubles modulo two.
  Our six repeats modulo eight leave a nonzero response. Retain the
  printed example for its own account. Example 2.10 on 529 concerns
  the ordinary tensor product of the two quotients. The dial asks
  for degree one.
* `A.p531-534` includes the first exact segment and the free resolution
  prescription on 532. We give an injection with the required image
  for this presentation. The abstract long sequence and identification
  of connecting maps in other models stay open.
* `A.p571-574` and `A.p575-578` contain the projective resolution
  comparison on 571 and the recall on 575. Our free terms qualify.
  We use the comparison with the derived functor as a quoted theorem.
  General independence of resolution and balance remain with the
  chapter IX work.

At `f239d10b` the inspected M053, M055 and M096 records matched
their local topic branches. No matching Tor proof or unresolved
citation was found among the live atoms or migration ledgers.

* [M053](../atoms/presentation/mod.present.cokernel.yaml) at
  `1cfcdae5` uses two input columns and labels the quotient of a
  plane. Here the original row has one integer relation. We want
  the kernel after changing the arrow. [M050](../atoms/balance/mod.balance.homology.yaml)
  at `2335dc1e` supplies homology, exactness and linear maps.
  [M087](../atoms/board-factors/grp.factors.linear.yaml) supplies
  integer linearity of the additive labellings.
* [M055](../atoms/residues/ring.residues.quotient.yaml) at `749724f4`
  treats quotient rings and compatible families. One additive group of
  [residues](../atoms/foundations/grp.foundations.eg-residues-under-addition.yaml)
  at a time suffices here. No completion or primality is assumed.
* [M096](functions.md) at `8d38c916` keeps
  `M096.q02/tensor-hom/actions`. Our tensor is over commutative ℤ
  and fixes the second input. [Currying for a bimodule](../atoms/tensor-hom/mod.tensor.hom.yaml)
  now drafts the actions on Hom and the isomorphism. Naturality and
  the adjunction stay open.
* [The killed subgroup count](../atoms/abelian/grp.abelian.size-of-killed-subgroup.proof-count-in-each-factor.yaml)
  contains the one-factor cancellation in multiplicative notation.
  [The cyclic congruence exercise](../atoms/zoo/x.grp.zoo.cyclic-groups-and-integers.09.solution.yaml)
  uses the same gcd cancellation to list the solutions and count them.
  [The homomorphism exercise](../atoms/products/x.grp.products.crt.14.solution.yaml)
  uses it to find the possible images of a generator. Here the linear
  labelling identifies the cycles in degree one. The inherited claims
  keep their own scope and evidence.

## Read the certificates

Open [CyclicTor.lean](../../lean/Arche/Lessons/CyclicTor.lean) and the
[public checks](../../tests/cyclic-tor.lean). In `Arche.CyclicTor` the
groups are `ZMod` with integer scalars. The category is
`ModuleCat.{0} ℤ`. Mathlib calls the construction deriving the first
variable `CategoryTheory.Tor'`. The abbreviation `T m n` puts Cₘ in
that variable and holds Cₙ fixed. No symmetry theorem or flatness
hypothesis occurs.

| Consumer | Steps to inspect |
| --- | --- |
| [Readings](../atoms/cyclic-tor/mod.tor.calibrate.proof.yaml) | `dial` is the tensor unit `TensorProduct.lid`, constructed from the bilinear action and insertion of 1. `calibrate` gives both formulas, evaluates the first composite and slides the scalar back for the other on generators. |
| [Tensor arrow](../atoms/cyclic-tor/mod.tor.trace.proof.yaml) | `trace` applies `rTensor_tmul` to 1 ⊗ x and uses the inverse to reach every input. `cycles` transfers the kernel in both directions. |
| [Failure](../atoms/cyclic-tor/mod.tor.preserve.witness.yaml) | `collision` evaluates all eight outputs, the zero fibre and the visible response. It cancels six over ℤ and uses the readings 0 and 4 to contradict injectivity of the actual tensor arrow. |
| [Resolution](../atoms/cyclic-tor/mod.tor.row.proof.yaml) | `row` checks cancellation, the divisibility description of the image and lifting. `F`, `d`, `freePart` and `augmentation` implement the displayed free modules, multiplication and reduction. `exactRow` converts those checks to a quasi-isomorphism in degree zero and all positive degrees. `resolution` supplies projectivity for ℤ and zero. |
| [Recovery](../atoms/cyclic-tor/mod.tor.recover.proof.yaml) | `toCycles` uses `ProjectiveResolution.isoLeftDerivedObj` on that specific resolution, tensoring on the right. `boundaries` shows the incoming arrow is zero. Invert the homology projection, view the cycles as the actual linear kernel, then use `cycles` in `recover`. The subtype inclusion after the isomorphism is injective with exactly the stated range. |
| [First dial](../atoms/cyclic-tor/x.mod.tor.echo.solution.yaml) | `echo` carries the collision and recovery, checks the two-element additive table and hits the two kernel elements exactly once. The hints use the same zero test and insertion of 1. |
| [Spacing](../atoms/cyclic-tor/mod.tor.spacing.proof.yaml) | `divisible` factors out the gcd and applies coprime cancellation over ℤ. `spacing` descends the step map using `ZMod.lift`, takes a representative to hit each solution and cancels the positive spacing at zero to prove injectivity. Its formula holds for all integer labels. |
| [Cyclic result](../atoms/cyclic-tor/mod.tor.cyclic.proof.yaml) | `cyclic` composes `recover` with the inverse of the labelling in `spacing`. Both orders range independently over all positive naturals, including one. |
| [New dials](../atoms/cyclic-tor/x.mod.tor.swap.solution.yaml) | `swap` retains both general claims. `testReading` applies the spacing criterion to least representatives before testing exactly which of the five and nine inputs disappear. The second hint uses the same gcd factorisation. |

## Continuing assignment

All 107 numbered exercise starts in [the ledger](../../commission/starts.csv)
matched the supplied PDF by number, page and top coordinate. Keep
VIII.1.25–28 on 523 with this assignment. The next five sections have
25, 15, 22, 19 and 22 starts respectively. Retain them all and the
15 physical passage blocks `A.p523-526` through `A.p579-581` under
`M056/<unit>/survey/source`. Only the identified parts above have
been used. A source backlink does not close a block.

1. Next take `M056/A.xVIII.2.15/regular-scalar/free-resolution` at
   536 / 513 / 212.7. Generalise to a commutative ring, an arbitrary
   module and a regular scalar. Check the non-zero-divisor convention
   against the actual cancellation step. This exercise is marked for
   the text, with references to §2.4 and VIII.6.21 on 579.
2. `M056/A.xVIII.2.14/degree-zero/right-exactness` at
   536 / 513 / 183.5 should identify the quotient in degree zero for
   arbitrary modules. Keep the two degrees separate even when finite
   groups have isomorphic answers.
3. `M056/A.p527-530/example-2.11/doubling` should reconstruct the
   printed zero-map example and its inclusion of ideals. Coordinate
   `M056/A.xVIII.2.11/adjunction/inverse` on 536 with M096.q02. The
   [draft proof](../atoms/tensor-hom/mod.tensor.hom.proof.yaml) gives
   the inverse and the linearity. Naturality remains.
   The change of base, multilinear algebra, duality and Ext passages
   still require full surveys and their own exercises.

## Reproduce

Use the [browser setup](../study/README.md#reproduce-the-checks).
The source command optionally accepts a private copy via `--copy "$PDF"`.

```sh
python3 tools/source.py mod.tor.recover
python3 tools/work.py coverage --edition A --unit A.p531-534
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_cyclic_tor.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/cyclic-tor.test.cjs
mkdir -p lean/.lake
python3 tools/validate_atoms.py --lean-checks > lean/.lake/tor-atoms.lean
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/cyclic-tor.lean
lake env lean --stdin < .lake/tor-atoms.lean
```

## Author checks

On the inputs at `590f82ae` over `f239d10b`, a pinned project build
using an isolated copy of the matching Lake cache completed 18,583 jobs.
Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti `1ecb9b50` match the
project pins. The public importer passed with both TauCeti modules,
the stated types and 16 declaration dependency checks. The axiom
check allows only `propext`, `Classical.choice` and `Quot.sound`.
The aggregate import checked all 861 curated names.
[The coverage record](../../commission/coverage/A.p531-534.cyclic-tor.json)
indexes the six proof targets. The importer also checks the witness
and both solutions. All finite arithmetic was checked within Lean.
There is no independent computational replay.

The graph and anchor checks passed. The catalogue reports 26 drafts,
six exact proof targets, 26 prerequisite lists and two reasoned links.
The source resolver matched the private edition. Playwright 1.65.2
passed six offline Chromium checks at 320 pixels with and without
scripts, including direct entry, disclosures, keyboard detours and
retention of both notes. Independent mathematical and teaching readings
of the proposed revision, integration and owner acceptance remain open.
