# Which pieces stay open?

Try the [window test](../study/windows.html#window) before reading this
guide. The guide contains answers. The [switchboard](../study/windows.html#switch)
and [path question](../study/windows.html#paths) also accept direct entry.

## Blueprint for #233

An open window may contain many pieces. The useful question is whether
every point of each piece has open room to spare. Start with one
point naming a component, then move to an arbitrary point of it.
The smaller connected neighbourhood supplies containment in the
component. Its inner open supplies room. Keeping these two jobs apart
lets the reader use either convention about neighbourhoods.

The [catalogue](../clusters/top-windows.json) contains 45 draft records.
The three exercises have separate prompts, six optional hints and
three solutions. No earlier visit, completed calculation or attempted
proof is presumed. The opening analogy with a paper letter invites
a visual experiment. No theorem about a planar drawing is used.
The switchboard is a topology given by two rules. Physical proximity
of lamps has no significance. The path question moves the argument to
a different partition and then asks why the two partitions agree.
After seeing the window solution, its use here counts as assisted reuse.
The prompts invite self-comparison. No score or capability is recorded.

From the switchboard visit [one point in a product](../study/product-test.html).
That detour starts with sets and functions. Its group question assumes
homomorphisms. Return by closing the extra tab and name the open set
omitted by testing the whole panel alone. This is an analogy about
the range of a test. No result on products is transferred.
The path detour instead uses a theorem. Try the
[two-colour argument](../study/sine-curve.html#journey) to identify
which inclusion uses the connectedness of a path connected set.
Return and consider how to keep a connected set from crossing the
boundary of a path component.

## Edition and limits

The [map](../sources/B.p043-046.windows.json) gives the checked SHA-256
of the supplied Bradley, Bryson and Terilla, *Topology*, beginning at
the preface. Both page counts agree for these passages. Positions
are in points from the top of the PDF page. Ownership of the book
remains with [M061, #224](https://github.com/emanuelelongoni/arche/issues/224).
The all-windows criteria, proofs, lamp examples and three tasks are
Archē's contribution under [M070, #233](https://github.com/emanuelelongoni/arche/issues/233).

| Where in B | How it is used |
| --- | --- |
| 40, §2.1.1 at 86.1 | The equivalence described before Definition 2.2 uses a common connected subset. Use its component classes, with the largest-subset property supplied explicitly. |
| 40, §2.1.1 at 197.7 | Paths define the second relation. Find the name of its classes after (2.1). The path component facts are supplied. The reparametrisation proof remains open. |
| 46, §2.1.4 at 89.0 | Definition 2.3 gives both local refinements. We let a neighbourhood contain an open about the point. The resulting open basis is proved. |
| 46 at 371.5 | First sentence after Figure 2.1. Obtain openness of the global components by taking the whole window. The coproduct consequence belongs with 2.10. |
| 46 at 427.2 | Theorem 2.12 concerns the whole space. The proof at 461.1 is left to the reader. Archē supplies it via the stronger open-subspace result. |

In [M061's handoff](sine-curve.md) the preceding definitions and 2.12
were open under `B.p043-046/components/functor`. Consume just these
parts, subject to review. Keep the Figure 2.1 backlink, the operations,
maps on path components, geometric arguments, 2.10–11, the remaining
examples including 2.3–4 and the exercises open. In particular
Theorem 2.12 needs **local path connectedness**. This route draws
no inference from the failure of path connectedness on the sine curve
to the failure of local connectedness there. The hub gives our own
witness to the latter distinction. No claim is made here that the
two local properties coincide.

The public coverage report originally dropped the sine-curve backlink
from the focused passage once a new map supplied local questions.
It now preserves the row's backlinks alongside any local maps.
The [regression test](../../tests/test_windows.py) builds a disposable
public report before and after the second map. It checks both directions,
a single question, the edition view, the unchanged 82 numbered starts
and separate counts for the two owners. The four-page survey stays partial.

## Reuse and dependencies

The local integration history includes M061 and M066–069. The live
atoms, source aliases, historical crosswalk and pending references
showed no matching all-windows criterion or lamp witness.

* M061 supplies `top.trace.connected`, `top.trace.paths` and
  [the proof by paths](../atoms/top-trace/top.trace.forward.proof.yaml).
  Use the pairwise convention even for the empty space. M065's
  `top.loops.paths` also discusses a nonempty convention and homotopy
  classes. That extra structure is unnecessary here.
* M066's `top.base.lists` supplies the meaning of an open local base.
  The refinement here has no countability requirement. Use only the
  neighbourhood clause of `top.family.compact` and the topology axioms
  in `top.limits.continuity`. Use the natural-number order laws of
  `top.net.arithmetic` for the two tail estimates.
* M067 separates pairs of points. The ambient hub makes no separation
  assumption. For the numbered lamps we check the opens individually.
  Neither M068's product arguments nor M069's complete metric
  hypotheses enter. The limit lamp is tested against every relative
  open by its defining rule. No characterisation by convergent
  sequences is assumed.
* [Components](../atoms/top-windows/top.windows.components.yaml) and
  [path components](../atoms/top-windows/top.windows.path-components.yaml)
  name the precise supplied lemmas. Every use is in the designated
  subset U. The statements, hints, prompts, proofs and solutions carry
  their own prerequisite records. A quoted input is a separate demand
  for teaching, even when the pinned library already proves it.

## Proof correspondence

Read [the module](../../lean/Arche/Lessons/Windows.lean) in namespace
`Arche.Windows`, with [the import checks](../../tests/windows.lean).
The same records serve the two hints and answers wherever a hint asks
for a step of this proof. The first path hint asks for the move inside
an open window. The second asks for the complement in that window,
which is the `others` step below.

`Local` quantifies over each x and every N in its neighbourhood filter.
Both V and N contain x. Thus the nonemptiness in `IsConnected V` and
`IsPathConnected V` adds no condition. For entire spaces we use
`IsPreconnected univ` and pairwise `Joined`. A path in U is represented
by an ambient path with image in U. `JoinedIn.joined_subtype` converts
it to a path into the subspace. `OpenPieces` requires exactly
C(U,x) = U ∩ O for some ambient open O, for every open U and every
x in U. There is no nonemptiness or separation assumption on X.

| Record under `top.windows` | Named steps in Lean |
| --- | --- |
| [criterion](../atoms/top-windows/top.windows.criterion.proof.yaml), [basis](../atoms/top-windows/top.windows.basis.proof.yaml) | `move` fixes arbitrary y, takes V from U, contains it by maximality and changes centre. The neighbourhood test gives an ambient open, its own representative. `enlarge` shrinks N to U, takes the component, and intersects ambient opens. `criterion` uses both directions. `basis` exports the stronger refinement. |
| [whole](../atoms/top-windows/top.windows.whole.proof.yaml) | `whole` specialises the forward direction to X. Only this specialisation tests the hub's global components. |
| [valid](../atoms/top-windows/top.windows.valid.proof.yaml), [single](../atoms/top-windows/top.windows.single.proof.yaml) | `Lamp` has the hub, limit and numbered constructors. `board` checks the topology using maximum and a contributing union member, including the empty union. `valid` displays the exact open predicate. `window` removes the hub. `split` cuts off n using n + 1. `single` puts a component meeting n inside that singleton, then excludes each numbered point from the limit component. |
| [global witness](../atoms/top-windows/top.windows.global.witness.yaml), [restricted test](../atoms/top-windows/top.windows.restricted.witness.yaml) | `connected` tests which side contains the hub. `globalFailure` identifies every global component, applies the previous classification in the open panel, and gives the relative-open witnesses for all numbered lamps. `tail` retains all sufficiently late indices. `missed` contradicts a relative-open representative at ∞ with its first required index. `criterion.mp` rules out the local property by exactly the move at ∞. The same space refutes both proposals. |
| [reverse witness](../atoms/top-windows/top.windows.reverse.witness.yaml) | `pairFailure` restricts the two open singletons to the actual two-lamp subtype. Use a singleton at each point, then the two sides of the separation. `switchAnswer` also applies `whole` in the pair. |
| [path criterion](../atoms/top-windows/top.windows.path-test.proof.yaml), [path basis](../atoms/top-windows/top.windows.path-basis.proof.yaml), [local implication](../atoms/top-windows/top.windows.forget.proof.yaml) | `pathTest` uses the same move, now with path maximality. `pathBasis` lifts relative openness by the same intersection. `forget` keeps the inner open. `byPaths` invokes M061's `SineCurve.byPaths` on its subtype. |
| [agreement](../atoms/top-windows/top.windows.agree.proof.yaml), [book](../atoms/top-windows/top.windows.book.proof.yaml), [journeys](../atoms/top-windows/top.windows.journeys.proof.yaml) | `agree` opens the path components. The first inclusion uses `byPaths`. The open complement `others` uses the partition at each outside point. A connected component meeting P cannot meet the other side. `book` takes U = X. `journeys` identifies the entire connected space with the component through the first point. |
| [Window](../atoms/top-windows/x.top.windows.window.solution.yaml), [switchboard](../atoms/top-windows/x.top.windows.switch.solution.yaml), [paths](../atoms/top-windows/x.top.windows.paths.solution.yaml) | `windowAnswer`, `switchAnswer` and `pathsAnswer` collect the parts of each intact task using those same declarations. There is no finite replay. |

## Continuing assignment

The opening key is `M070/B.p043-046/windows/components`. The following
eight named investigations survive #233. Each needs its own practice,
return, route evidence and independent reading. Check live claims and
the latest integration before taking the next unit. The first row is
the next suggested claim.

| Stable demand | Remaining work |
| --- | --- |
| M070/M070.q01/components/quasi | Prove maximality and the partition from the common-connected-set relation. Define the quasi-component by all clopen tests. Prove containment and investigate equality under explicit hypotheses. This slice only uses the component facts. |
| M070/M070.q02/products/support | Connect a finite-support subset in a product around a chosen point and prove density. Track the empty and unpointed cases and coordinate with B §2.1.3. |
| M070/M070.q03/paths/concatenation | Check the meeting time, endpoints and continuity of (2.1), prove the equivalence relation and path component facts, then compare reparametrisations with M065. |
| M070/M070.q04/local/quotients | Test descent of local connectedness through a quotient map by examining components of preimages of opens. |
| M070/M070.q05/sums/final | Derive the topology of a disjoint union from finality. Return to B 2.10 and test the decomposition by open components. |
| M070/M070.q06/products/quotient-failure | Exhibit specified quotient maps whose product fails the open-set test and identify the failed implication. |
| M070/M070.q07/products/restore | Give sufficient hypotheses for preservation, compare with the failure and coordinate with M072. |
| M070/M070.q08/actions/descent | Derive the orbit projection test for actions by homeomorphisms and identify what descends. Recheck the relevant action atoms. |

## Reproduce

From the repository root with the [browser prerequisites](../study/README.md#reproduce-the-checks)
installed, use the public files. An optional private `--copy "$PDF"`
on the source command checks the exact supplied edition.

```sh
python3 tools/source.py B.p043-046.windows
python3 tools/source.py top.windows.book
python3 tools/work.py coverage --edition B --passage B.p043-046 --unit B.p043-046
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_windows.py tests/test_sine_curve.py tests/test_coverage.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/windows.test.cjs
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/windows-atoms.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/windows.lean
lake env lean --stdin < ../build/windows-atoms.lean
```

At `e9b3f5cb` the build used a local copy of the pinned cache with
Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti `1ecb9b50`. The project
and both TauCeti targets built, the import test passed and the generated
catalogue declaration checks passed. The 21 axiom reports contained
only `propext`, `Classical.choice` and `Quot.sound` or a subset thereof.
The [import records](../../commission/coverage/B.p043-046.windows.json)
cover the eleven proof atoms. The three solution declarations and
the witness declarations are checked in the same import test. The
coverage report counts proofs separately.

All twelve browser checks passed offline at 320 pixels. The three
direct entries work with and without scripts. The keyboard checks visit
the other readings and all seven evidence links with an unfinished
attempt. They preserve the first hint and keep the path solution closed.
Without scripts, native Find can reveal closed material. Notes stay in
the open tab only.

Independent mathematical and teaching reviews remain open. Check both
applications of openness, the comparison of the two kinds of component,
the quantifier at ∞ and the direct routes. Include the focused coverage
change in review. All statuses remain draft. No owner acceptance or
observed learning outcome is claimed.
