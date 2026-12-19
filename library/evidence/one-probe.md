# Can one group detect a product?

M084 · [Read the question](../study/one-probe.html) · [Lean](../../lean/Arche/Lessons/Products/OneProbe.lean) · [Public import tests](../../tests/one_probe.lean) · [Browser tests](../../tests/one-probe.test.cjs)

## Scope and sources

The first target is `M084/M084.q01/external-product/evaluation-at-one`
under [#246](https://github.com/emanuelelongoni/arche/issues/246). The
groups may be infinite and noncommutative. The product includes the two
chosen homomorphisms. Keep all pairs of requests and both existence and
uniqueness. Only the source varies. In the transfer problem the common
factor A is abelian, while the source still ranges over all groups.

* Peter Smith, *Introducing Category Theory*, third edition 3.4a, §12.1(a–b),
  physical pages 115–116, printed 97–98. The singleton proposal starts
  with diagram (P) in §12.1(a). The question in the first paragraph of
  §12.1(b) asks why the diagram works with a one-element group as candidate.
  [S.p116-119.q01](../sources/S.p116-119.q01.json) records that prompt
  at the paragraph heading, before Definition 47 on the same page. Its
  factors are arbitrary. Archē supplies the proof, two C₂ factors, the
  retests and the further question about ℤ. These choices do not change
  the attribution of the prompt. The source assignment remains M017.
* Reuse [the binary definition](../atoms/cat-products/cat.products.binary.yaml)
  from [M017](pair-codes.md). The single lamp dial tests recovery in sets.
  Here the homomorphism condition makes the passage from one entry to an
  entire lift a substantive extra step.
* The [M005 fixture](../study/product-test.html) uses the same candidate,
  missing reading and two sources. Its Sources and scope disclosure opens
  the separate argument in a new tab. Closing it preserves the original
  page and prediction. A recognised source name remains ungraded as a proof.
* The products blueprint at
  [grp.products.product-universal-property](../migration/source/blueprint/grp.products.yaml)
  asks for the property of the external product and its uniqueness.
  [The two-map argument](../atoms/products/grp.products.product-universal-property.proof-uniqueness-by-two-maps.yaml)
  requires the full property. Neither that argument nor the exercise below
  derives the full property from ℤ. The archived parent, crosswalk and
  pending citation ledger supply no missing target for this result.

## Check the reasoning

Names refer to `Arche.OneProbe`, except for declarations in
[DirectProduct](../../lean/Arche/Lessons/Products/DirectProduct.lean)
under `Arche.Lessons.Products.DirectProduct`. Lean's `p.comp u` means
first u, then p. The additive groups ℤ and ℤ/2ℤ are written with
`Multiplicative` so all maps have the same homomorphism type. Thus
`gen` wraps the integer 1, and `1 : BitGroup` wraps the residue 0.
The two uses of 1 in the prose are distinguished by their groups.

| Reading and draft records | What to inspect |
| --- | --- |
| [Coordinate pairing](../atoms/products/grp.products.product-universal-property.proof-compose-with-projections.yaml) | DirectProduct's `pairHomByCoordinates` checks the product rule and `pairHomUnique` uses agreement at both projections. The optional guided introduction gives these calculations. |
| [Singleton test](../atoms/cat-products/cat.products.singleton-test.yaml) and [proof](../atoms/cat-products/cat.products.singleton-test.proof.yaml) | `singletonTest` evaluates at the point, uses constant lifts to force uniqueness, then assembles any function pointwise. It allows empty sets. |
| [Smith's prompt](../atoms/products/x.grp.products.point-requests.yaml) and [solution](../atoms/products/x.grp.products.point-requests.solution.yaml) | `terminal` checks arrows into the trivial group. `point` checks the opposite direction. `pointTest` proves that every candidate passes at this source, including the trivial candidate in the prompt. |
| [Claim](../atoms/products/grp.products.terminal-probe.yaml) and [counterexample](../atoms/products/grp.products.terminal-probe.witness.yaml) | `missedRow` specialises `pointTest`. The two requests are identity and zero from C₂, then parity and zero from ℤ. Both require the absent pair (1, 0). The first already disproves the full property. `trivialCandidate` shows that the trivial group is a product of G and H exactly when both are trivial. `parity` uses the addition law of reduction modulo two. |
| [Evaluation](../atoms/homomorphisms/grp.homs.evaluate-at-one.yaml) and [proof](../atoms/homomorphisms/grp.homs.evaluate-at-one.proof.yaml) | `evaluation` uses DirectProduct's `exponentHom`, whose product check is `zpow_add`. The two inverse equations use `zpow_one` and `map_zpow` applied to the generator. This is a bijection of sets. |
| [Single-source theorem](../atoms/products/grp.products.cyclic-probe.yaml) and [proof](../atoms/products/grp.products.cyclic-probe.proof-evaluation.yaml) | `entries` translates in both directions. `inverseMap` obtains the inverse, proves the return equation by uniqueness and proves multiplication by identifying two entries over zw. `allSources` uses both inverse laws, one per demand. `oneSourceIff` restricts the converse to a direct specialisation. |
| [Mixed readings](../atoms/products/x.grp.products.mixed-readings.yaml) and [solution](../atoms/products/x.grp.products.mixed-readings.solution.yaml) | `mix` interchanges the middle factors. `mixedReadings` verifies the proposed pair, recovers its second coordinate by left multiplication, then uses `entries` backwards followed by `allSources`. |
| [Exercise 11](../atoms/products/x.grp.products.direct-product.11.yaml), [kernel solution](../atoms/products/x.grp.products.direct-product.11.solution.yaml) and [comparison](../atoms/products/grp.products.cyclic-probe.comparison.yaml) | DirectProduct's `directExerciseProductMapByKernelAndIntegers` compares the inclusion and trivial map on the kernel, then evaluates an integer lift at 1. Its binary comparison map is bijective. The new route constructs the inverse forbidden in that task. The exercise solution is a solution record, so the comparison uses references to both inputs. |

The arrow laws use Mathlib's `MonoidHom.comp`, `MonoidHom.prod` and extensionality.
The formula for a pair of homomorphisms is the one calculated in the
introduction. The general construction permits different source and
target universes. `oneSourceIff` quantifies over all small sources in
its left clause, so it contains ℤ directly. `allSources` proves the
hard implication at any source universe. The old exercise uses
`ULift` for the integer source in a common universe.

Import tests check types and guard axiom outputs. The dependencies are
subsets of `propext`, `Classical.choice` and `Quot.sound`.
In particular Lean uses choice to extract the function of unique
entries for the singleton and inverse constructions. No new axiom
or extra mathematical hypothesis is assumed in the statements.
The [Sage transcript](replays/grp.products.probes.sage.json) separates
finite enumeration from proofs. The lift counts in order of generator
images are [1] and [1, 0, 0, 0]. The second check tests four mixed
readings and sixteen sums on C₂ × C₂.

## Prerequisites and transfer

Enter knowing group multiplication, identities and inverses. The guided
opening derives the pair rule and describes composition. The short
opening assumes that rule. Both starts retain the test, arrow directions
and meanings of the symbols. Neither selection assesses a learner.

* The first hint about the point needs preservation of identity. The
  next needs only addition modulo two and the identity and zero maps.
  The set comparison needs constant functions and equality on inputs.
* For the generator hint use the [integer laws](../atoms/foundations/grp.foundations.laws-of-exponents.yaml)
  and [preservation of powers](../atoms/homomorphisms/grp.homs.hom-preserves-structure.yaml).
  The rows hint invokes evaluation for G and H. Its reverse application
  also needs evaluation for P. The last hint asks for uniqueness over zw.
  Composition is used when testing the two projections and composing
  the inverse with a pair. No kernel argument enters this proof.
* In practice the first hint uses the componentwise group law.
  The second needs division on the left. To finish independently one
  must know why the unique-entry calculation gives the integer test.
  The solution names the calculation even if the earlier proof is closed.
* Only the return needs kernels and the [trivial-kernel criterion](../atoms/homomorphisms/grp.homs.injective-iff-trivial-kernel.yaml).
  The hint asks for the two maps from that subgroup. The old solution
  also needs the kernel to be a subgroup, preservation of identity,
  pairing and the existence of the two integer power maps.

## Return ledger and handoff

The baseline is `ca3c72a996b6fadbabe880b0076e010af96aa146`. Retain
the sorted batches of twelve, G.products.001–086 (1,025 IDs) and
G.homomorphisms.001–072 (857 IDs). The thirteen new drafts are deltas,
nine products, two homomorphisms and two category products. No baseline
batch is exhausted.

| Key | Bounded use in this route | Residual |
| --- | --- | --- |
| `M084/G.products.054/direct-product.11/kernel-integers` | Reuse the prompt and solution at lines 804–827 of the archived direct-product lesson. Compare the exact restrictions. | The other ten IDs in this batch, from 07.solution through 13 excluding 11 and 11.solution, remain open. |
| `M084/G.homomorphisms.064/maps-from-cyclic.02/evaluation` | The [earlier task](../atoms/homomorphisms/x.grp.homs.maps-from-cyclic.02.yaml) and [answer](../atoms/homomorphisms/x.grp.homs.maps-from-cyclic.02.solution.yaml), lines 381–400, include the integer case. Here the power law for homomorphisms is quoted. | Keep the induction, negative exponents and transport to a general infinite cyclic group as their own route. The other ten IDs remain open. |
| `G.products.010, .034, .038, .039` | Use direct-product multiplication, maps into products and the coordinate proof. Inspect the bundled parent separately. | No general claim about the other proof or any n-factor extension. |
| `G.homomorphisms.005, .025–.029` | Use composition, identity and powers, homomorphisms, the kernel subgroup and the kernel criterion. Compare cyclic maps and inverse-of-isomorphism part 1. | The remaining cyclic cases, inverse-of-isomorphism part 2 and unrelated members of these batches stay open. |

Next take `M084/M084.q01/internal-product/multiplication-map`.
Compare the multiplication of two given subgroups inside one group
with this external comparison. Account for the exact commutation,
intersection and generation hypotheses, then try omitting one. Recheck
the current internal-product exercise IDs before writing. M084.q02–q05
remain open for kernels as equalisers, quotients in three categories,
image factorisation and universal properties inside and outside
abelian categories.

Return `S.p116-119.q01` to [M017](https://github.com/emanuelelongoni/arche/issues/180)
for the remaining §12.1 discussion and §12.2 examples. Hand
`M091/M084.q01/product-test/return` to [#263](https://github.com/emanuelelongoni/arche/issues/263).
The standalone link keeps two pages open. The
[assembled reading](product-return.md) keeps both starts, attempts and
the open question in one tab. It carries no history across reloads. Independent mathematics and
assembled reading reviews on the proposed revision, and owner acceptance,
are separate outstanding judgements. These are draft records only.

## Replay from the repository root

Use the [study setup](../study/README.md) for Node and Playwright and
the project’s existing TauCeti and Mathlib pins.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/product-test.test.cjs tests/one-probe.test.cjs
python3 tools/source.py S.p116-119.q01
python3 tools/source.py grp.products.terminal-probe.witness
python3 tools/source.py x.grp.products.direct-product.11.solution
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
mkdir -p build/dot_sage && DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/grp.products.probes.sage.py
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean --stdin < ../tests/one_probe.lean
lake env lean --stdin < ../build/atom-declarations.lean
```
