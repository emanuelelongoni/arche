# Can two switches give you a dial?

[M071 · #234](https://github.com/emanuelelongoni/arche/issues/234)
covers `M071/M071.q01/separator/dyadic`. This guide contains answers.
[Read offline](../study/dyadic.html) · [Cluster](../clusters/top-dyadic.json)
· [Draft atoms](../atoms/top-dyadic/) · [Certificate](../../lean/Arche/Lessons/Dyadic.lean)
· [Import test](../../tests/dyadic.lean)

## Three starts

* [The dial](../study/dyadic.html#dial) starts from sets, induction and
  real inequalities. Choose the open-set reminder or skip it. The
  first hint asks for one region of safety, the second offers a way
  to read a value. Stop after filling the first gap and check which
  set must be closed to repeat the operation. The solution uses choice,
  the real floor, unbounded powers of two, order completeness and the
  open ray criterion. These supplied results are identified below.
* [The real line](../study/dyadic.html#line) gives a family directly.
  Its full task includes every input, the endpoints and attainment at
  zero. It can be done without constructing opens by normality.
  The first hint suggests a closed container, the second a gap in
  the readings. Compare with the dial and ask what a minimum would
  have required.
* [The reversal](../study/dyadic.html#reverse) keeps the two endpoint
  conditions on the family. Try the challenge before the second hint,
  which suggests the witness. Find a point that gets a wrong value
  even though every pair of marks passes the proposed test. Return
  to the high ray to see the direction of nesting at work again.

These are original Archē tasks. Every task has an editable note, two
optional hints and a worked solution. Hints name their own prerequisites
inside each problem. Opening the practice first gives away the reading
rule in the discovery problem. Seeing either family may help with the
other. Treat subsequent attempts accordingly. There is no marking or
durable record. Keep the original tab open while visiting another
reading or the evidence. Native disclosures work without scripts,
although browser Find may then reveal an answer.

## Source and reuse

The [seven commissioned inquiries](../../commission/inquiries.csv)
at lines 43–49 own this work. The original source for each draft is the
inclusive line interval of the public [HTML](../study/dyadic.html).
The opening, example and counterexample occupy lines 47–150,
151–202 and 203–243 respectively. The assignment adds a construction
to the surrounding topology. It takes no credit for a printed theorem
or exercise. The live catalogue, source maps, historical crosswalk,
pending references and local integration history were checked for
existing separators and dyadic constructions. M066's countable family
for metrisation is a separate demand.

* [M067](separation.md) supplies [normality](../atoms/top-separation/top.sep.regions.yaml)
  and [the shrinking proof](../atoms/top-separation/top.sep.normal.proof.yaml).
  In [the source map](../sources/B.p047-050.separation.json) the relevant
  Archē occurrences are `arche.sep.shrink` and `arche.sep.shrink.answer`.
  Use only `Protect F → Shrink F` for closed F. The names
  `container` and `recover` in [Separation](../../lean/Arche/Lessons/Separation.lean)
  give precisely the argument with the closed container X ∖ W.
  Revisit [the problem](../study/separation.html#shrink) for the other
  direction. The singleton reductions there have no role here.
* Bradley, Bryson and Terilla, *Topology*, supplied copy beginning at
  the preface, §3.1 first paragraph, printed and PDF page 55 at y = 514.7
  points from the top, supplies the least closed superset convention.
  Its identifier in M067 is `B.p055-058.closure`. The copy matches SHA-256
  `3194751bec834fa34561225a0e73612e5c44e01cc2327376a4fc210449477997`.
  Use the closure clause of `top.family.compact`, the complement rule
  `top.sep.closed-set` and the open-set convention `top.limits.continuity`.
* [M069](baire.md) uses [chosen responses](../atoms/top-baire/top.baire.build.proof.yaml)
  to build nested balls. Compare that [question](../study/baire.html#book)
  with the insertion here. In both, fix a legal response before recursion
  using [M068’s indexed choice](../atoms/top-tube/top.tube.choice.yaml).
  The inputs here are neighbours of a gap. There is no metric on X
  in the assumptions, no radius bound and no Cauchy limit. M069's
  completeness of a metric space would not state the order property
  of the reals used to take this infimum.
* For [order bounds](../atoms/order/grp.order.supremum.yaml) take only
  the defining inequalities from the archived order lesson
  `04-poset.md` lines 173–181. No group theorem is needed.
  [M027’s porter](../study/polarity.html#keys) uses the different
  [return rule](../atoms/cat-polarity/cat.polarity.building.yaml).
  The comparison asks where an actual open complement is needed.
  In the high test each complement of a closure must be open.
  We make no assertion about a topology on receipts.

## Correspondence with the certificate

The namespace is `Arche.Dial`. X ranges over topological spaces in any
universe. Normality means protection of each closed set in M067’s sense.
In particular neither region, nor X itself, has to be inhabited.
The conclusion is a real function continuous into the usual real line,
with a separate value bound at every point. It prescribes values on
A and B without claiming those sets are the entire fibres.

| Draft and step | Declaration and check |
| --- | --- |
| [Build](../atoms/top-dyadic/top.dyadic.build.proof.yaml) | `start` shrinks around A and `first` continues the row by X beyond 1. `chooseGap` invokes M067 again on a left closure. The arbitrary value for an ineligible pair is unused. `even`, `odd`, `insertGaps` and `ready` verify both new adjacent pairs on every row. `twice` and `copy` bring any entries to the later row. `compareRows` uses strict monotonicity of the numerator for equality and `chain` for inclusion. `build` collects these facts. The import test checks the diagram marks. |
| [Interpolation](../atoms/top-dyadic/top.dyadic.between.proof.yaml) | `between` chooses a power greater than 1/(b − a) and uses the natural floor plus one, including when a is already a mark. `top.net.arithmetic` supplies induction and fraction arithmetic. The quoted inputs in [floor](../atoms/top-dyadic/top.dyadic.floor.yaml) identify the Archimedean and floor laws. |
| [Reading](../atoms/top-dyadic/top.dyadic.reading.yaml) and [bounds](../atoms/top-dyadic/top.dyadic.bounds.proof.yaml) | `entries` allows 1 independently of any admission, and includes every representation. `reading` takes the infimum. `fallback`, `nonnegative`, `bounds` and `admitted` use the supplied [real order completeness](../atoms/top-dyadic/top.dyadic.infimum.yaml). |
| [Endpoints](../atoms/top-dyadic/top.dyadic.ends.proof.yaml) | `leftEnd` uses admission at 0. `rightEnd` excludes every smaller entry by inclusion in U(1). `ends` joins them. No first admission is asserted. |
| [Low](../atoms/top-dyadic/top.dyadic.low.proof.yaml) and [high](../atoms/top-dyadic/top.dyadic.high.proof.yaml) | `low` gives the union below t by the lower bound test. `outside` gives a lower bound from missing a closure. `high` uses `between` twice, then inclusion in the later open. The membership implications of the high equality are written in reverse order in Lean, with the outside lemma proved first. `lowTest` and `highTest` include the two all-space cases. The unions themselves are empty for low t ≤ 0 and high t ≥ 1. |
| [Continuity](../atoms/top-dyadic/top.dyadic.continuous.proof.yaml), [solution](../atoms/top-dyadic/x.top.dyadic.dial.solution.yaml) and [separator](../atoms/top-dyadic/top.dyadic.separator.proof.yaml) | `rays` takes unions of opens, `continuousReading` invokes the supplied [open ray criterion](../atoms/top-dyadic/top.dyadic.rays.yaml). `dialAnswer` exports the same family and all the tests. `separate` exhibits its reading. |
| [Line](../atoms/top-dyadic/top.dyadic.formula.proof.yaml) and [answer](../atoms/top-dyadic/x.top.dyadic.line.solution.yaml) | `rooms` checks the two closed rays. `rayRoom` uses a closed container. `leftStretch`, `middle` and `rightStretch` compute the infimum of `ramp`. `missed` rejects attaining the zero reading at zero. `lineAnswer` includes continuity by the same two tests. |
| [Reversed witness](../atoms/top-dyadic/top.dyadic.reverse.witness.yaml) and [answer](../atoms/top-dyadic/x.top.dyadic.reverse.solution.yaml) | `reverseAnswer` checks both closed rays, every proposed condition on `backwards`, the value at 1 and failure of U(0) ⊆ U(1). Compare `rightEnd`. This is a deductive witness with all indices quantified. No finite replay is used. |

## Continuing assignment

Keep all seven keys with [#234](https://github.com/emanuelelongoni/arche/issues/234)
under [#170](https://github.com/emanuelelongoni/arche/issues/170).
Independent reading of the opening comes first. The next suggested
mathematical claim is the first bounded correction below. Recheck
the current assignment ledger and live claims before taking it.

| Demand | Remaining work |
| --- | --- |
| M071/M071.q01/separator/dyadic | Review the construction, joins and practice at the proposed revision. Review the inherited quotes separately if teaching their proofs. No alternative proof or metrisation claim. |
| M071/M071.q02/bounded/correction | For a continuous real function bounded by a positive constant on a closed set, use the separator on opposite threshold regions. Prove the bounds on the correction and remaining error, including the zero case separately. Continue by iteration, uniform convergence and exact extension. |
| M071/M071.q03/unbounded/range | State the hypotheses, compress the range, control endpoint avoidance on the whole space and invert on the permitted range. |
| M071/M071.q04/completely-regular/evaluation | Use the point versus closed set test, tracking the singleton convention and the topology recovered by evaluation. |
| M071/M071.q05/cubes/embedding | Give both directions with exact injectivity hypotheses. Coordinate the countable specialisation with M066.q07. |
| M071/M071.q06/stone-cech/closure | Specify the evaluations, compactness inputs and dense copy, including the separation hypotheses on the original space. |
| M071/M071.q07/universal/extension | Construct extensions to compact Hausdorff targets, prove uniqueness and return to the evaluation construction. |

## Reproduction and limits

From the repository root with the [browser setup](../study/README.md#reproduce-the-checks)
available, run the checks serially. The source command can optionally
take `--copy "$PDF"` to check the supplied edition.

```sh
python3 tools/source.py B.p047-050.separation
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_dyadic.py tests/test_separation.py tests/test_baire.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/dyadic.test.cjs
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/dyadic-atoms.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/dyadic.lean
lake env lean --stdin < ../build/dyadic-atoms.lean
```

At `59075aed` with integration `f3b71e6d`, the graph and anchor checks,
catalogue validator and 16 focused Python tests passed. The cluster
has 37 drafts, 9 exact proof targets and 37 prerequisite records.
The nine browser tests exercised an offline 320-pixel viewport, all
three direct starts with and without scripts, and keyboard visits
to each detour and evidence file while keeping the note and first
hint. Depending on browser settings a local file may download.

The build used a local copy of the pinned cache with Lean 4.37.0-rc1,
Mathlib `6ebcce37` and TauCeti `1ecb9b50`. The project and both
TauCeti targets built, the import test passed and the generated
catalogue checks passed. The 14 axiom reports contained only
`propext`, `Classical.choice` and `Quot.sound`.
In a disposable copy of the import test, reversing the inclusion
in the first example and demanding the reading 1 at 1 in the reversal
each produced a type mismatch. The unchanged test remains the
positive check. No test establishes proof-route fidelity by itself.

Independent mathematical and teaching reviews remain open. Check the
copying step across different rows, the high-ray argument when a
reading is not attained, the premises of the reversed example and
the ability to start each task without prior work. This is author
evidence. Owner acceptance and observed learner outcomes remain open.
