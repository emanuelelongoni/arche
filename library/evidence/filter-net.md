# Which promises can you keep?

The HTML reading described in this note has been retired. It remains in git history.

Whole challenge · [Page map](../sources/B.x3.5.json) · [Blueprint](../clusters/top-nets.json) · [Lean](../../lean/Arche/Lessons/FilterNet.lean) · [Public import](../../tests/filter_net.lean)

Opening demand `M062/B.x3.5/net/marked-pairs` for [#225](https://github.com/emanuelelongoni/arche/issues/225).
The remaining M062 demands extend to B.x3.14.

## Where to start

Give the question a try before reading this guide. Open the HTML directly
from the checkout. The challenge keeps all four parts visible. Choose
*I know about tails* to skip the story. Solve a separately or start at b.
Neither proof refers to the other. The exercise assumes functions, subsets
and inclusion. Part a also uses induction on the natural numbers,
division with remainder and elementary real fractions. Only d needs a
topology. Its test uses every open set containing the given point.

* The first hint for a asks how far strict increase gets you. The second
  asks how to make reading the same frame twice detectable. The peak
  recovers the index. A repeated output alone would prove too little
  for a sequence in which terms already repeat.
* The first construction hint asks which set and which point could
  serve both stages. The second asks how many marks one tail tests.
  For c, switch from finding one point to varying every point of
  a single fixed member. For d, retain the direction of each inclusion.
* Try the switch without opening
  the construction. Hold the set fixed and then change the family.
  One mistake erases points. Another leaves no point to mark.
* Try the archive without the switch.
  Use the countability of a sequence’s range. The diagonal is repeated
  in this solution. Compare M066
  where one signal is a point to be approximated. Here the demand concerns
  every subset of the set of whole signals. No conclusion about sequential
  closure follows from this example.
* In M076 look for the reach test on a
  subset of stages. In a the new map may repeat a stage. The
  [directed poset convention](../atoms/cat-cofinal/cat.cofinal.order.yaml)
  there requires antisymmetry. No extension theorem or category theory
  gates B 3.5. Close the other tab and resume the original question.

The route has no grading or cross-page history requirement. Notes stay
in the open tab until reload. Follow links in either direction with
the original tab open. Scripted disclosures keep closed solutions out
of Find. With scripts disabled the native controls still work but
browser Find can open disclosures. No readiness assessment is inferred.

## What came from the book?

Use edition B in the [register](../../commission/editions.json).
The supplied copy has SHA-256
`3194751bec834fa34561225a0e73612e5c44e01cc2327376a4fc210449477997`.
All page numbers below agree in print and in the PDF counted from one.
Positions are top edges of text blocks in points. The [map](../sources/B.x3.5.json)
retains one numbered start at 71, y 280.0.

| Location | Role and boundary |
| --- | --- |
| §3.2, 58, y 228.5, Example 3.5 and Figure 3.1, caption y 473.2 | Use only the shape of the teeth. A single interval with no internal valley is allowed here. The rational-corner suggestion occurs in 5(a). The two dated frames and proof are original. Exercise 4 retains the closure question. |
| §3.3, 60, y 406.3, Definition 3.4 and discussion | The common smaller set belongs to F. Compare the wording of exercise 12 before reusing its condition. |
| §3.3, 61, y 556.4, Definition 3.5 | Test open neighbourhoods. No separation or first-countability assumption. |
| Chapter 3 exercises, 71, y 280.0 and 320.4 | Prompt 5 and embedded Definition 3.9. Its three laws allow an empty index if read literally. Require nonemptiness here to ensure that X is recorded. Preserve the printed rule for tails. |
| 71, y 458.5, 494.6, 526.7, 544.7 | Parts a to d in order. Part a gives no definition of subnet. We choose monotone cofinal reindexing. Parts b and c prescribe the marked pairs, order and projection. Part d asks for the consequence at a point. No supplied solution accompanies these parts. |

A check against the live catalogue, crosswalk and pending targets at
`b72ec950` found no prior B 3.5 solution. The existing
[partial order](../atoms/order/grp.order.poset.yaml),
[function convention](../atoms/cat-products/cat.products.arrows.yaml),
[open sets](../atoms/top-limits/top.limits.continuity.yaml),
[countability of images](../atoms/top-base/top.base.sizes.yaml)
and [diagonal](../atoms/top-base/top.base.many.proof.yaml) retain their
owners. Only the signal application requires the last two. The switch
and archive are Archē problems. No prior atom status, retired graph
entry or group assignment changes.

## Proof routes

The namespace is `Arche.FilterNet`. A record and a filter are families
of subsets, so membership has the printed direction. In particular,
`record` can test tails on an invalid proposed index. `Stages` imposes
inhabitation and pairwise bounds on a preorder. `Laws` and `Proper`
state the filter conditions separately. `construction` assembles b to d
with a topology quantified only for the final conclusion.

| Argument | Named steps and exact scope |
| --- | --- |
| [Filter language](../atoms/top-nets/top.net.book.proof.yaml) | `bookLaws` enlarges a common smaller member to the intersection and takes the intersection itself in reverse. `bookProper` uses upward closure from ∅ and uses ∅ as the missing member in reverse. |
| [Tail language](../atoms/top-nets/top.net.proper.proof.yaml) | `recordProper` takes any first witness, reuses thresholds for enlargement and combines two by a bound and transitivity. `neverEmpty` reads at the threshold. `emptyIndex` checks the vacuous two-stage law and the failed X test. |
| [Subsequences](../atoms/top-nets/top.net.strict.proof.yaml) | `days` uses zero and the maximum. `pace` inducts on k. `subsequence` targets k at k, retaining the actual reindexing and monotonicity. |
| [Sawteeth](../atoms/top-nets/top.net.replay.witness.yaml) | `peakFacts` gives the rational value and strict bounds. `firstFrames` gives the two displayed fractions. `toothTest` bounds both fractions and locates height one, `ends` checks the two zeros. `frame` has domain and codomain the real unit interval. `dated` tests equality at a peak. `copies` evaluates the quotient at 2k and 2k + 1 for every k. `doubleTime` uses the even equality for cofinality and monotonicity of division. `noReplay` uses both equalities at zero to compare the first two frames against every strictly increasing index map. `replay` assembles the counterexample. |
| [Directedness](../atoms/top-nets/top.net.directed.proof.yaml) | `Mark` records both memberships, `markOrder` reverses the inclusion chain and `readPoint` projects. `pointExists` excludes an empty member. `start` enlarges a member to X and `common` uses an actual point of the intersection. `index` combines these local witnesses. No simultaneous selector is assumed. |
| [Into](../atoms/top-nets/top.net.inward.proof.yaml) and [out of](../atoms/top-nets/top.net.outward.proof.yaml) the record | `fromMember` chooses a point of U. `fromTail` keeps A fixed, varies y and enlarges A to U. The latter needs only the upward-closure field of the filter laws, even on a proposed index which fails directedness. `recover` assembles the two inclusions. |
| [Convergence](../atoms/top-nets/top.net.agree.proof.yaml) | `convergence` applies `fromTail` to go from the net to F and `fromMember` for the reverse. The comparison is for each x, including multiple possible limits. |
| [Switch](../atoms/top-nets/x.top.net.switch.solution.yaml) | `wholeProper` takes one inhabitant. `ties` builds unequal stages for any two distinct marks on a listed patch. `switchTest` takes Bool, with false for off, checks `fullRecord` and exhibits the extra singleton on a one-stage run. `allSubsets` and `disjointMarks` give the improper filter and failed bound. [Every competing run](../atoms/top-nets/top.net.impossible.proof.yaml) fails by `impossible` using `neverEmpty`. |
| [Archive](../atoms/top-nets/x.top.net.archive.solution.yaml) | A signal s is represented by `markAll s`, the mark (X, s) of the only possible patch. `alwaysLater` checks all comparisons. `fullStages` and `fullRecord` use the all-off signal in `archive`. `extra` tests the sequence range at zero, invokes `Set.countable_range` and contradicts `Arche.CountableBase.tooMany`. The latter uses `Arche.Evaluation.noListing` for the list-and-flip step. |

All claims concern the specified conventions. The two drawings are
schematic. No claim concerns subtler subnet conventions or all the
properties of the family in Example 3.5. The proof uses classical Lean
and Mathlib. The import checks the named steps and rejects axioms outside
`propext`, `Quot.sound` and `Classical.choice`. The absence of a selector
in b is a statement about that mathematical construction. It makes no
foundational independence claim. No finite replay or separate search
is used.

## Reproduce

Use the pinned dependencies or an existing matching cache.

```sh
python3 tools/source.py B.x3.5
python3 tools/source.py top.net.outward.proof
python3 tools/work.py coverage --edition B --passage B.p071-074 --unit B.x3.5 --part c
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/filter_net.lean
```

## Next work on the chapter

Retain the five passage surveys and fourteen exercise starts in M062.
These are the next bounded questions, with keys following `M062/`.
A reference to a related issue assigns no new work and closes no unit.

| Key | Next demand |
| --- | --- |
| B.p055-058/closure/interior | Reconstruct the two extremal tests, reconcile the separation work in M067, then track the sequence criteria and failed converses including all of Figure 3.1. |
| B.p059-062/closure/sequence | Check the local-base convention with M066.q04, then the hypotheses on the sequence proofs. Retain the filter examples, meet presentation and proper-filter separation and closure arguments. |
| B.p063-066/pushforward/base | Reconcile Definition 3.6 with exercise 7. Check continuity, partitions, primality, the chain bound and ultrafilter extension, with M069.q05. |
| B.p067-070/compact/ultrafilters | Check both implications in Theorem 3.12. Retain the compact Hausdorff comparison, functor and monad discussion, Tychonoff proof and choice reversal. |
| B.p071-074/exercises/context | Survey exercise introductions, definitions, figures and historical comments, including the attribution in 5 and the ordinal discussion spanning 73–74. |
| B.x3.1/extensions/density | Drafts for a–c in [B.x3.1](../sources/B.x3.1.json). Re-read independently. |
| B.x3.2/limits/cocountable | Compare separation with sequential uniqueness on the real line. |
| B.x3.3/tails/even | Check all claims of Example 3.14, including eventuality filter containment. Start here after the independent reading of 3.5. |
| B.x3.4/closure/teeth | Prove closure and exclude sequential approximation for the full family. Coordinate with M069.q03. Our one-tooth example uses neither claim. |
| B.x3.5/net/marked-pairs | Drafts for a–d and the exercised definitions. Re-read all steps, locators, nonempty convention and joins independently. Coordinate wider subnet comparisons with M069.q04. |
| B.x3.6/integral/pointwise | Check both continuity assertions of Example 3.6 and the meaning of integrability. |
| B.x3.7/pushforward/common-member | Check nonemptiness and the smaller-member condition using images. |
| B.x3.8/ultrafilter/pushforward | Use the generated filter to prove Theorem 3.13. |
| B.x3.9/separation/kc-us | Establish both implications and test strictness separately. |
| B.x3.10/baire/nested | Reconcile the complete metric argument with M069, #232. |
| B.x3.11/uniform/hypotheses | Test the printed monotonicity and continuity hypotheses before attempting a uniform convergence proof. |
| B.x3.12/poset/bound | Check the demand for the lower bound to belong to the filter against Definition 3.4. |
| B.x3.13/lattices/prime | Reconstruct both diagrams, check which witnesses the labels admit and reconcile the distributive-lattice note. |
| B.x3.14/choice/ordinals | Follow parts i–iii through page 74. Reconcile arbitrary cardinal size, induction and all limit-stage choices in the Zorn argument with the inherited order library. |

## Writer’s checks

The [scope records](../../commission/coverage/B.x3.5.json) refer to the
50 draft atoms and the integrated Lean inputs at `c2856b2b`.
At `27adf994` the cofinality proof had established only an inequality.
The revision proves both exact playback positions for every k.
The public import now checks both equations and both uses of `copies`.
The pinned project
and both TauCeti targets built with Lean 4.37.0-rc1, Mathlib `6ebcce37`
and TauCeti `1ecb9b50` using an isolated clone of the matching local
cache. The public import passed. Its negative invocation checks that
the construction cannot be applied with only the filter laws. The
disjoint-mark witness establishes the actual failure.

The catalogue reported nine proofs with exact targets, 49 atoms with
named prerequisites and three reasoned links. The elementary arithmetic
background is quoted. The frozen graph and anchor check passed. All
21 offline browser tests across this reading, M066 and M076 passed.
The focused catalogue tests traced the programme, including the public
imports, to their source positions or original contributions. Removing
only the solution of c in a disposable copy changed seven solved
problems to six and identified c as missing without changing the source
count. The coverage check counts one of the fourteen printed starts in
this exercise block as mapped. It gives no completion verdict.

These are writer checks. Independent mathematical, source and teaching
review and owner acceptance remain open. No new issue, assignment
change or release is implied by the proposed continuation.

On 25 Dec 2026 Opus 5.6 rewrote the definitions, statements and proofs on nets
and filters in full sentences, and an Opus 5.6 subagent compared them with the
Lean declarations. The Lean source is unchanged. `tests/filter_net.lean` passed
again with the import of `Arche.Lessons.FilterNet` in place of its imports,
because `Arche` was not built that day.
