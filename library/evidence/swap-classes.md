# How many swaps did we print?

M051 · [#214](https://github.com/emanuelelongoni/arche/issues/214) ·
[Try the slips](../study/swap-classes.html) · [Draft catalogue](../atoms/swap-classes) ·
[Cluster](../clusters/swap-classes.json) · **Answers below**

## Read and return

1. A printer labels every slip by a permutation g. Start with a single
   instruction t. Read the key, group the labels on paper or in the box,
   then open the table. Which number did you have to watch?
2. Enter [the count](../study/swap-classes.html#count) with only the group
   laws, left cosets and Lagrange. Recover the first pile locally. Choose
   the direct calculation if you know the left coset test and that a
   centraliser is a subgroup. For the other argument use a left action
   and the coset form of orbit–stabiliser. Visit the optional lamp problem,
   close its tab and resume at the same note, or skip that visit. The
   comparison asks what the theorem saved. Both maps actually agree.
3. At [the pin](../study/swap-classes.html#pin), ask who can give the
   instruction and who can be moved. Try the
   [seat game](../study/fixed-points.html#seats) as a contrast. There
   the subgroup protects 3 and acts on seats. Here it protects 1 and
   acts on permutations. Restricting the labels keeps the point t
   available even when t cannot be a label.
4. In [Example 1.10](../study/swap-classes.html#equation), start with the
   given target or derive it first. Take the partition and class-size rule
   as supplied facts. Return to the first pile. It maps to one element of
   one class. The entire swap print run gives a single term in the sum.
   The final printer question is new. An earlier look at the piles helps
   with it, so it offers no independent assessment of the first task.

The local page uses native disclosures. Press Enter to open one and Space
to choose a route. With scripts disabled, browser Find can open answers.
Keep the study tab open for the notes. They can be edited or erased, with
no persistence after reload, automated grading or inferred readiness.

## Source and reuse decisions

The supplied corrected reprint of Aluffi, *Algebra, Chapter 0*, matched
the SHA-256 recorded in both maps. Physical pages count from one. The y
coordinates below are points from the top of the page to the indicated heading or line.

* [IV §1.2 and §1.3](../sources/A.p210-213.printer.json). Physical 212,
  printed 189, y 91.2 introduces the action. Physical 213, printed 190,
  y 147.5 and 273.2 give Definitions 1.6 and 1.7. Read Z_G(a) or Z(a)
  as C(a), the element centraliser, and [a] as its conjugacy class
  under G. At y 430.5 use the index summand of Proposition 1.8.
  The author applies the orbit count of Proposition 1.1 at physical
  211, printed 188. This lesson uses the notation and one concrete
  instance. The two-count task and pin are original.
* [IV §1.3, Example 1.10](../sources/A.p214-217.q02.json).
  Physical 214, printed 191, y 149.4 asks first about all groups of
  order six. The inline invitation following the numerical display,
  y 287.3, asks for the S₃ check. That is the second informal task,
  distinct from numbered Exercise 1.10. The invitation is paraphrased.
  We add a worked check and the question about the identity label.

Compare the [actions plan](../migration/source/groups/actions/plan.yaml)
187–194 and the [resolved class-size marker](../migration/target-status.json).
The [crosswalk](../migration/crosswalk.json) preserves the archive.
The following are bounded uses of existing [return batches](../../commission/groups.csv).

| Batch | Decision |
| --- | --- |
| G.actions.003, G.cosets.003 | Keep [general index](../atoms/actions/grp.actions.class-size-is-centraliser-index.yaml), [finite orders](../atoms/actions/grp.actions.class-size-finite-order.yaml) and [the coset version](../atoms/cosets/grp.cosets.class-size-is-index.yaml). The new statement adds the specific subgroup and both numerical values. Use the [action proof](../atoms/actions/grp.actions.class-size-is-centraliser-index.proof-orbit-stabiliser-for-conjugation.yaml) and [direct proof](../atoms/cosets/grp.cosets.class-size-is-index.proof-coset-bijection.yaml). Our direct calculation conjugates back by the inverse of the first label, exchanging the source variables. The [other direct proof](../atoms/actions/grp.actions.class-size-is-centraliser-index.proof-cosets-of-the-centraliser-directly.yaml) multiplies on opposite sides by two different labels. |
| G.actions.002, .033 | Use [the equation](../atoms/actions/grp.actions.class-equation.yaml) for S₃. [The pair](../atoms/actions/grp.actions.pair-s3-and-d4-under-conjugation.yaml), archived actions/06 lines 106–141, gives the same three classes. The printer adds the labelled fibres and changes the actor. The square case and general divisibility statements are separate. |
| G.actions.005, .009, .030 | Reuse [orbit–stabiliser](../atoms/actions/grp.actions.orbit-stabiliser-bijection.yaml). Compare the [conjugator fibre](../atoms/actions/grp.actions.conjugator-fibre.proof.yaml), [third-seat labelling](../atoms/actions/grp.actions.eg-conjugacy-class-as-coset-space.yaml) and [commuting-pair calculation](../atoms/actions/grp.actions.eg-conjugation-in-s3.yaml). We pair labels with outputs directly. We do not infer uniqueness of an equivariant map or count commuting pairs. |
| G.cosets.001, .007 and G.permutations.007, .029 | Quote the [subgroup fact](../atoms/cosets/grp.cosets.centraliser-is-subgroup.yaml), [coset criterion](../atoms/cosets/grp.cosets.coset-equality.yaml) and [factorial](../atoms/permutations/grp.permutations.order-of-sn.yaml). Specialise [relabelling](../atoms/permutations/grp.permutations.conjugation-relabels.yaml) by tracing the renamed inputs. |

The #120 and #167 branch at `965f6f91` and #169 at `96bcf7e5` have
the same three coset modules used here. Their statement wrappers,
other work in flight and the held wave remain separate. No pending
citation receives an exact target. M088 #250 at `a0489678` was in
review when this task began. Its integrated successor `c1370001`
supplies the seat detour. The Sylow question there acts on subgroups.

## Certificate map

Start with [the Lean module](../../lean/Arche/Lessons/Actions/SwapClasses.lean),
namespace `Arche.SwapClasses`, and the [public tests](../../tests/swap_classes.lean).
The group S is the permutation group on indices 0, 1, 2 in place of
printed 1, 2, 3. Multiplication applies the rightmost permutation first.
`cl` is the range of conjugation and `C` the centraliser of a singleton.
Cosets are left cosets. Their space needs no quotient group structure.

| Consumer | Steps to inspect |
| --- | --- |
| [Slips](../atoms/swap-classes/grp.slips.piles.proof.yaml) | `directions` checks both orientations of r = tv. `rename` follows g(i) through the product at all three indices. `six` quotes the factorial count. `key` checks the six distinct labels by the cardinality of their finite set. `seat` checks g(3) on this list. `piles` identifies the transposition by its three images, then uses the untouched seat to classify all three fibres in both directions. |
| [Stabiliser](../atoms/swap-classes/grp.slips.size.proof-action.yaml) | [Conjugation](../../lean/Arche/Lessons/Cosets/Conjugation.lean) checks both laws in the action used by `conjugationOrbitStabilizerByCancellation`. The latter rewrites the fixing equation. `conjugationOrbitClassEquivCentralizerCosets` quotes orbit–stabiliser, oriented from orbit to cosets. Its inverse prints the slip. In our module `fixes`, `central` and `two` evaluate the stabiliser using the first pile. `byAction` uses [finiteClassSizeByOrbitStabiliser](../../lean/Arche/Lessons/Cosets/ClassSize.lean) for the index and finite division. |
| [Cosets](../atoms/swap-classes/grp.slips.size.proof-cosets.yaml) | Reuse that same centraliser computation without an orbit theorem. In [CentreAndCentralisers](../../lean/Arche/Lessons/Cosets/CentreAndCentralisers.lean), read the helper immediately above `classCosetBijectionByConjugation` for the reversible regrouping with g⁻¹h. The public bijection uses the two directions for descent and injectivity, and the original label for surjectivity. `byCosets` uses [finiteClassSizeByLagrange](../../lean/Arche/Lessons/Cosets/ClassSize.lean) to count the cosets. `partners` and `blocks` compute all three left translates as sets. |
| [Comparison](../atoms/swap-classes/grp.slips.compare.yaml) | `sameRule` evaluates both maps at an arbitrary representative. It proves equality of the actual equivalences for every group and element without a finiteness hypothesis. |
| [Pin](../atoms/swap-classes/grp.slips.lost.witness.yaml) | `H` is the stabiliser of the first **seat**. `allowed` enumerates it. `filter` expresses the stabiliser of an **instruction** as an intersection of sets inside the original group, for every subgroup. `restricted` uses that test, enumerates the outputs and gives v in the full class but outside the restricted orbit. |
| [Return](../atoms/swap-classes/grp.slips.equation.proof.yaml) | `alone`, `swaps`, `roundTrips` and `turns` check all three ranges, including the effect of t on r. `sameClass` uses the quoted equivalence relation. `allClasses` exhausts the choices of representative. `centre` filters by commutation with t and then tests v. `equation` counts both indices and adds the centre. The extra question combines the first equivalence in `piles`, the full range in `swaps` and this sum. |

## Replay and limits

Use the [browser setup](../study/README.md#reproduce-the-checks) and
the project’s existing pinned dependencies. For a fresh build fetch
the cache first. Run the Lake steps serially.

```sh
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_swap_classes.py
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/swap-classes.test.cjs
python3 tools/source.py x.grp.slips.equation
python3 tools/work.py coverage --edition A --passage A.p210-213 --unit A.p210-213
python3 tools/work.py coverage --edition A --passage A.p214-217 --unit A.p214-217
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build && lake env lean ../tests/swap_classes.lean)
```

At `6931422e`, using an isolated clone of the matching cache, the writer
ran the full Lake build (18,551 jobs) and public import test with Lean
4.37.0-rc1, Mathlib `6ebcce37` and TauCeti `1ecb9b50`. The imports include
Arche, the new module, action as functor and Yoneda. The 14 axiom prints
showed only `propext`, `Classical.choice` and `Quot.sound` or a subset.
The two coverage files index four scoped imports. The worked finite
calculations use Lean with explicit cases. There is no separate Sage
or GAP replay, search or minimality claim.

The graph and anchor checks passed. The catalogue reports 22 drafts,
four proofs with exact targets, 22 explicit prerequisite lists and
seven reasoned links. Five focused Python tests and ten offline
Chromium tests with Playwright 1.65.2 passed. These include keyboard
use at 320 pixels, reading with scripts disabled, a fresh start at each
exercise, the missing output v and visiting evidence while a note
is open. The next gates are independent mathematical and assembled
readings at the proposed revision, followed by any repairs and fresh
checks. Owner acceptance remains separate.

## Continuing keys

* `M051/A.p210-213/class-size/print-twice` covers the named uses
  on 212–213 and the added pin. `M051/A.p214-217.q02/check/s3`
  covers the S₃ check and return. Keep both four-page surveys partial.
* Next `M051/A.p214-217.q01/order-six/centre-and-divisors` should
  classify the possible formulas, including the abelian case, with
  the printed answer and the use of IV Lemma 1.5 separately traced.
  Use [the cyclic central quotient](../atoms/cosets/grp.cosets.quotient-by-centre-cyclic.yaml)
  and compare part 3 of [the centre index theorem](../atoms/cosets/grp.cosets.central-quotient-not-prime.yaml). Preserve the separate group classification exercise
  A.xIV.1.13.
* `M051/A.xIV.1.16/compare-classes/index-two` is another bounded
  follow-up. Check the printed hint and both alternatives for a point
  **in** the subgroup. This pin has t outside H. The exercise feeds
  §4.4 and cannot be discharged by the example.
* Preserve all 14 passage surveys from A.p210-213 through A.p262-265
  and the 119 provisional starts A.xIV.1.1–22, .2.1–25, .3.1–17,
  .4.1–22, .5.1–17 and .6.1–16. Neither of these maps adds a numbered
  start. Reconcile [A.xIV.2.17](../sources/A.xIV.2.17.json) and its
  [Witt chain](witt.md) before further work there. Keep the existing
  return batches with M082, M083, M085 and M090.
