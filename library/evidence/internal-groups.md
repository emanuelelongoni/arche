# Who moved the brackets?

[Try the envelopes](../study/internal-groups.html) first. This guide includes
answers. M018 under [#181](https://github.com/emanuelelongoni/arche/issues/181)
and [#170](https://github.com/emanuelelongoni/arche/issues/170), opening key
`M018/S.p143-146/internal/diagrams`.

## Reading and blueprint

Keep the order of the three entries fixed. Can moving a bracket change the
answer? The learner first tests two arithmetic instructions, then separates
the reversible change of brackets from the law that would make the two
multiplication paths agree. The [unit challenge](../study/internal-groups.html#unit)
asks how far terminality alone gets us. The [transfer](../study/internal-groups.html#top)
asks which maps still qualify as arrows. Return to the same arithmetic
obstruction after changing the category.

* Start with integer subtraction and functions. The guided reading supplies
  pairing and the three-operation group convention. The short reading keeps
  the notation. Both practices assume the diagrams. Read the first solution
  if they are new. No opening or completion of a prior route is inferred.
* The [two readings test](../study/pair-codes.html#argument) from #180
  is used twice on each round trip. It takes two projections of arrows
  from any common source. This step does not depend on testing arrows
  at global points. For a different use of the singleton, run
  `python3 tools/product_reading.py`, enter *Try one point* in #263,
  write a prediction and follow *Try three entries*. Close the new tab
  to return. The group homomorphism test with source ℤ stays in #246.
* Use [ordinary groups, formulation (b)](../atoms/foundations/grp.foundations.group.yaml).
  Multiplication, a unit and inversion are supplied. There is no choice
  of an inverse from a mere existence hypothesis in this argument.
  [Subtraction](../atoms/foundations/grp.foundations.eg-subtraction.yaml)
  already occurs in the catalogue. The distinct numbers and the two
  paths through the comparison are specific to this route.
* The topology question alone assumes [continuity](../atoms/top-limits/top.limits.continuity.yaml),
  continuous constants, projections and composites and the
  [coordinate criterion](../atoms/top-limits/top.limits.quoted-product.yaml).
  The criterion concerns maps **into** a product. Multiplication goes
  **out of** one. This lesson makes no assertion about when separate
  continuity might suffice. It imposes no separation convention.
* [Source record](../sources/S.p143-146.internal.json) and
  [cluster](../clusters/cat-internal.json) give the 23 new draft IDs,
  with the three full tasks and their exact solutions. Earlier atoms,
  crosswalk and pending targets keep their identities. The term
  *terminal* means final here, as in the receiving case of
  [the Aluffi comparison](../atoms/cat-quotients/cat.quotients.ends.yaml).

## Read the certificates

Open [InternalGroups.lean](../../lean/Arche/Lessons/Category/InternalGroups.lean)
in namespace `Arche.InternalGroups` and the
[public import](../../tests/internal_groups.lean). Lean writes `f ≫ g`
for g ∘ f. Object and morphism universes are arbitrary. A chosen pairing
comes with both projection equations and uniqueness. There is no strict
associativity convention for the product objects.

| Draft and step | Declaration and scope |
| --- | --- |
| [Pair](../atoms/cat-internal/cat.internal.pair.yaml) and [group object](../atoms/cat-internal/cat.internal.group.yaml) | `sets` constructs products in Type and the terminal singleton in each universe. `Products.Internal` states all five equations. `leftStep` and `rightStep` are A and B. `erase` is !. |
| [Failure](../atoms/cat-internal/cat.internal.automatic.witness.yaml) | `trace` computes α and both outputs at an arbitrary nested pair. `failure` uses that trace on ((6,4),1), checks all four integer subtractions and rules out the path equality. |
| [Repacking](../atoms/cat-internal/cat.internal.regroup.proof.yaml) | `Products.regroup` and `undo` pair all three projections. `binary` constructs the exact product test of #180. `readings` invokes its `PairCodes.sameReadings`. `roundTrips` checks the inner and outer projections in the two different orders. The terminal object plays no part here. |
| [Point](../atoms/cat-internal/cat.internal.point.proof.yaml) and [Set](../atoms/cat-internal/cat.internal.set.proof.yaml) | `point` names each a uniquely. `inSets` evaluates all five equations, using `trace` on ((x,y),z) and the singleton composite on x. For the reverse implication, function extensionality, splitting each nested pair and the same trace suffice. `Ordinary` spells out formulation (b). `paths` assembles the [opening solution](../atoms/cat-internal/cat.internal.paths.solution.yaml). |
| [Unique unit](../atoms/cat-internal/cat.internal.unique.proof.yaml) and [practice](../atoms/cat-internal/cat.internal.unit.solution.yaml) | `Products.reset` identifies the endomorphism of 1. `feed` proves precomposition of a pairing by the projection equations. `atPoint` feeds the same point through both triangles. `unitUnique` uses f on the right, e on the left. No associativity of m, inverse or point-separation hypothesis. |
| [Top](../atoms/cat-internal/cat.internal.top.proof.yaml) and [practice](../atoms/cat-internal/cat.internal.moving.solution.yaml) | `spaces` supplies continuous projections, pairings and the unique constant map to the singleton. `pointContinuous` identifies the reverse function with a constant. `forgetEquality` and `forgetDiagrams` transfer equality of all five maps to Set and back. `inTop` extracts joint continuity and continuity of inversion, then constructs arrows with precisely the given underlying functions. |
| [Return](../atoms/cat-internal/cat.internal.return.proof.yaml) | `noTopology` takes any topology on ℤ as a parameter. Forget a proposed implementation using `inTop`, recover the Set paths with `inSets`, contradict `failure`. |

Two deliberate negative type checks in the import reject placing the
comparison after B and dropping it altogether. A check on named proof
dependencies guards key steps. It cannot certify the prose correspondence.
The two categorical round-trip and unit uniqueness results report no axioms.
The point uses `Quot.sound`. The Set equivalence, integer witness and
opening assembly use `propext` and `Quot.sound`. Top and the final return
also report `Classical.choice` through their formal dependencies. The four
small arithmetic calculations are proved directly in Lean. No separate
Sage replay or minimum counterexample is claimed.

## Source and relay

Peter Smith, *Introducing Category Theory*, third edition 3.4a. Physical
PDF pages below include covers. Printed pages follow in parentheses. The
edition digest and nine vertical positions in points from the top were
checked against the supplied copy. The public route is self-contained.

* **S.p143-146 (125–128).** §15.1 on unary input and pairing, §15.2(a)
  arrows and G1–G3, the calculation after G3, Definition 61, Theorem 60
  and converse, Theorem 61(1). Archē gives an explicit comparison and
  inverse for the case of three equal factors. The general Theorem 45
  remains with #180. The unit argument supplies the use of Theorem 52
  locally and extends the point argument to any finite-product category.
  The printed Top implication has no detailed proof there. The proof,
  converse and integer return here are Archē’s.
* **Next independent task** `M018/S.p143-146/interchange/two-units`.
  Begin at §15.3(a) on 146, continue through Theorem 62 on 147–148.
  Distinguish the ambient group law from the internal one, derive
  interchange from the homomorphism, then compare both units and operations
  and prove commutativity. Preserve note 1 and both questions in note 2,
  including the tuple interpretation. Use the actual product in groups.
  The [earlier group route](../study/one-probe.html) and this definition
  are available. No Man prerequisite.
* **Other open demands** `M018/S.p143-146/man/smooth` for Theorem 61(2),
  its manifold assumptions and smooth maps, and
  `M018/S.p147-148/hom/three-diagrams` for §15.4, the three preservation
  tests in Set and the comments on quotients, other structures and categories
  of internal groups. The latter block has no claimed coverage in this map.
  Both passage surveys remain open, including the coding convention,
  cross-references, qualifications, motivations and concluding discussion.

## Reproduce

From the repository root with the [preview dependencies](../study/README.md)
and the pinned Lake environment, run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/internal-groups.test.cjs tests/product-return.test.cjs tests/pair-codes.test.cjs tests/topology.test.cjs
python3 tools/source.py S.p143-146.internal
python3 tools/source.py cat.internal.set.proof
python3 tools/work.py coverage --edition S --unit S.p143-146
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/internal_groups.lean
```

Writer checks used Lean 4.37.0-rc1 with a private copy of the pinned cache.
The coverage report indexes the six proof atoms only. The named practice
arguments, constructions and witness are checked through the public Lean
import and the route above. Independent mathematical, source and teaching
review of this revision and owner acceptance remain open.
