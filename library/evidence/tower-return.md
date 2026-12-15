# Which field did you see?

M093 · [Doubling](../study/tower-return.html) · [Mixed degrees](../study/tower-return.html?practice=mixed) · [Cluster](../clusters/tower-return.json) · [Lean](../../lean/Arche/Lessons/TowerReturn.lean) · [Import checks](../../tests/tower_return.lean)

This is the opening return for [#265](https://github.com/emanuelelongoni/arche/issues/265).
The reading and problems are original. **Answers follow.**

## How to retrace a visit

Start with congruences, field extensions, automorphisms, composition and subgroups.
If you know the finite field test, choose the short introduction. Both entries
keep the symbols, the ambient closure, the direction of reduction and the
composition law. Try the entire question. Save a prediction at the topology
detour. Reload and explicitly resume. Look for an imitator in each neighbourhood.
Use the return link. Open the comparison when ready. Save again if you want to
record that help. Change to the mixed degrees, work on them separately,
then return to doubling and select the earlier revision.

The [M007 reader](../study/README.md) keeps explicit, unencrypted, local saves
in a private browser profile. These two questions have separate histories.
The named detour replaces the default coset destination on this page only.
The optional comparison and private download cover just these two histories.
Earlier work on the source pages stays in its own tabs. This visit cannot
infer earlier exposures there. Use a fresh private profile to reproduce a cold
reading. A direct visit to the mixed problem does not require the other
solution. It allows the closure theorem as an input. An earlier solution
may suggest a method, so the comparison awards no independent credit.

The nine [offline browser checks](../../tests/tower-return.test.cjs) use local files,
a 320-pixel viewport, native keyboard activation and both script modes.
They include a saved stop with one hint, resumed writing and focus, a return
after a different pair of maps, discarding detour saves on both routes,
a cancelled switch with unsaved writing,
a fresh request for previously opened evidence, visits to five earlier studies,
and a return from Frobenius with its original prediction still in place. The public page has no attempt data. Storage availability
and file origins depend on the browser. Closing a tab discards unsaved work.
With JavaScript disabled both tasks are readable and native Find can open answers.

## Printed inputs and existing work

Physical PDF pages come first, printed pages second. The supplied copies match
the SHA-256 digests in the linked edition maps. No exercise is newly counted.

| Input | Exact use and limit |
| --- | --- |
| [Aluffi, Algebra, Chapter 0, corrected reprint, VIII.1.19](../sources/A.xVIII.1.19.json), 521–522 / 498–499 and [VIII.1.20](../sources/A.xVIII.1.20.json), 522 / 499 | [M055, #218](residues.md) supplies the compatible power and all-moduli systems. Use [restriction](../atoms/residues/ring.residues.restriction.yaml) with p = 2, including the unique coordinate modulo one. Surjectivity here needs the field argument from M075. |
| Roman IV, 2.0.0, Chapter 5, Galois maps and Theorems 5.9–5.10, 103–105 / 106–108, [5.14 and 5.24](../sources/F.x5.13.json), 107 / 110 and 113 / 116 | Read closure first in the order sense. Part 1(b) of 5.24 suffices for the subgroup of each finite stage. Compare the finite Galois case in part 3 and [M095](order-return.md). The triple proof below follows the group library. The Krull argument is a new passage. |
| [Roman IV 11.13](../sources/F.p208-211.frobenius.json), 208–209 / 215–216 | Use the finite generator and the exact period of Frobenius. The proof of the quoted theorem stays with M047. |
| Roman IV [11.18](../sources/F.x11.18.json) and [11.19](../sources/F.x11.19.json), 214–215 / 221–222 | Use positive degrees and [M047, #210](finite-towers.md). The printed size comparison at 215 / 222 cannot justify exhaustion. The new witness detects a missing element by two actual automorphisms. The prior [generator witness](../atoms/finite-fields/fld.finite.directed-exhaustion.witness.yaml) uses the tower law. |
| [M075, #258](frobenius.md) and [M076, #238](cofinal-stages.md) | The comparison recovers a map from all its exponents. The factorial change of stages uses only compatible functions. Neither the existence of a lift nor the closure theorem follows from that change of stages. |

## Proof map

Use the namespace `Arche.TowerReturn` unless another is named. F and Ω have
independent universes. Fix a finite base of size q, one algebraic closure Ω
and actual subfields. A tower has a finite field at each listed positive
degree, exact degree, common upper stages with divisibility, and a union
covering the ambient field. Each G(E) consists of all F-automorphisms of E
with the right factor applied first. All claims about Krull closure concern
subgroups of this group. No infinite correspondence theorem is assumed.

| Reading | Checked route |
| --- | --- |
| [Doubling task](../atoms/tower-return/fld.return.binary.yaml), first hint and [cubic proof](../atoms/tower-return/fld.return.cubic.proof.yaml) | `Frobenius.third_eq` gives the compatible inverse of three. `liftExists` applies `Frobenius.onto` then `Tower.record_glue`. The surjectivity proof uses extension into an algebraic closure and the actual restriction square. `cubic` accepts **every** binary solution and **every** lift. `Tower.triple` and `Tower.sameStage` compare the maps on each doubling stage, including degree two, and then at three. The second hint uses the resulting contradiction to containment. `FiniteTowers.stageCard` at q = 2 and d = 3 gives eight. |
| [Factorial comparison](../atoms/frobenius/fld.frobenius.factorials.proof.yaml) and [field exhaustion](../atoms/finite-fields/fld.finite.cofinality.proof.yaml) | `compareTowers` applies `Frobenius.factorialTest`, whose `legs` are functions into Ω. `CofinalStages.fieldReturn` supplies unique extension. `CofinalStages.miss` excludes multiples of three among the doubling degrees. The additional exhaustion argument is `FiniteTowers.repair`, using `captured` and `generator` for necessity, `locate` and `captured` for sufficiency. It applies to lists of positive degrees. |
| [Fixed field comparison](../atoms/tower-return/fld.return.comparison.proof.yaml) and [triple rule](../atoms/tower-return/fld.return.triple.proof.yaml) | `testFix` reads both comparisons by exchanging the two quantifiers. Apply [the inherited argument](../atoms/order/grp.order.galois-closure.proof-apply-the-maps-three-times.yaml), statements 1–2 and the gf part of 3. `extensive` substitutes f(x), `reverse` uses transitivity and the comparison, `triples` applies antisymmetry twice, and `roundTrip` supplies all three closure axioms. `returnField` specialises the first triple to fixed fields. This is a scoped reuse of [the broader order statement](../atoms/order/grp.order.galois-closed-elements-correspond.yaml). |
| [Neighbourhood detour](../atoms/tower-return/fld.return.stage.proof.yaml) | `stageTest` uses both directions of `Frobenius.Tower.krull` with `mem_closure_iff_nhds`. For combining finite tests use `Tower.finiteTest`. Neither the subgroup nor the extension needs to be finite. |
| [Finite restriction](../atoms/tower-return/fld.return.match.proof.yaml) | `restrictStage` uses `Frobenius.stable` for the map and its inverse. Composition is pointwise. `finiteMatch` takes the image J of H and transports an element of the fixed field of J into the fixed field of H. Only now apply `IntermediateField.fixingSubgroup_fixedField` on D/F. Its finite-dimensional hypothesis follows from the actual finite stage. Unpack membership in the image to get one imitator on the whole stage. |
| [Identification](../atoms/tower-return/fld.return.krull.proof.yaml) and [recovery](../atoms/tower-return/fld.return.recover.proof.yaml) | `identify` uses the covering stage for one fixed element in the tests-to-fixing direction and `finiteMatch` in the reverse direction. `recover` tests closedness by equality with closure. `returnedClosed` applies recovery to the returned subgroup and uses `returnField`. |
| [Failure of exact recovery](../atoms/tower-return/fld.return.exact.witness.yaml) and [solution](../atoms/tower-return/fld.return.binary.solution.yaml) | In `powers`, `Tower.fixedField` at degree one identifies the common field with the base. Its fixing subgroup is the whole group. Apply `identify`, then use an outside map and `recover` to disprove closedness. `compareTowers` supplies `fullOutside` and `outside` for Ω and U respectively. The ambient groups differ even though both power tests have the same outcome. See `Frobenius.distinguish` for that separate result. |
| [Mixed task](../atoms/tower-return/fld.return.mixed.yaml) and [witness](../atoms/tower-return/fld.return.separation.witness.yaml) | The first hint uses `directed`, `V` from `FiniteTowers.unionField`, `memV` and `containsThree`. For the second, `agreeMixed` takes the degree 3 · 2ⁿ reading of the same kind of lift, reduces by `Tower.reduceAt`, then uses `scale` with `Nat.ModEq.mul_left'`. This multiplies the modulus too. `Tower.triple` twice gives the ninth power. `differentNine` uses the whole K(9) test. |
| [Mixed solution](../atoms/tower-return/fld.return.mixed.solution.yaml) | `mixed` combines the two comparisons, deduces non-containment, and checks that (φ³)⁻¹τ⁹ fixes V and is nonidentity. `excludesFrobenius` compares powers one and zero on K(3). `mixedClosed` uses `recover` in G(Ω) and the other triple gfg = g. No assumption that V has a degree-one stage enters this argument. |

## Replay and relay

Use the [browser setup](../study/README.md) and the pinned Lake project.
The import checks also inspect the named steps used by the declarations and
reject dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
Choice enters the selections of representatives, lifts and the union field.
Finite modular arithmetic is proved in Lean. No separate Sage replay is claimed.

```sh
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/*.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/tower_return.lean
```

The writing pass used a cloned dependency cache with pinned Lean 4.37.0-rc1.
The project build, TauCeti imports and route checks passed with the integrated
baseline `52627478`. The automated steps do not assess prose equivalence or
teaching. The records are drafts. Independent mathematical, source and
assembled teaching readings and owner acceptance remain open.

| Stable demand | Disposition and next work |
| --- | --- |
| M093/M093.q01/closure/finite-restrictions | Opening result here. For [M075.q07](frobenius.md) reuse this subgroup theorem on finite-field towers. The reverse field-side correspondence and general infinite Galois extension remain separate. Next compare algebraic closure of a field with finitary closure operators on subsets and identify the domains explicitly. |
| M093/M093.q02/adjoints/topologies | Next independent slice. Derive and practise both comparisons for initial and final topologies against [the two extrema](topology.md), specifying the order on topologies first. |
| M093/M093.q03/mixed/three-times-doubling | New family, pair of automorphisms, closed subgroup and private return here. Independently re-read the transfer and test its assumptions. Keep classification by arbitrary prime bounds with M075.q02. |

The three inquiry units remain in [the commission](../../commission/inquiries.csv).
No earlier atom status, group ledger, source disposition or saved question
identity was changed. The new comparison and mixed witness do not resolve a
pending group citation.
