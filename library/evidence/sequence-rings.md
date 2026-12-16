# Which sequences can stay?

[Attempt Roman III 1.8](../study/sequence-rings.html#book) or
[start at the pairs](../study/sequence-rings.html#pairs). Keep the lesson
open to retain notes through an evidence visit. The solution and the
following guide contain spoilers.

## M037 · #273 · Source and boundary

`M037/R.x1.8/subrings/direct` belongs to `R.p037-040`.
Steven Roman, *Abstract Algebra, A Comprehensive Introduction*, volume 3,
*Ring Theory*, 2.0.0. The three maps identify the same edition by SHA-256.
Heights are points from the top of the physical PDF page.

| PDF / print | Occurrence | Reading |
| --- | --- | --- |
| 17 / 6 | [Example 1.12](../sources/R.p017-020.sequence.json) at 463.5 | Opening only. Multiply sequences of field elements at matching positions. This reading numbers the entries from zero. |
| 26 / 15 | [Subrings](../sources/R.p025-028.subring.json) at 92.8 and Theorem 1.40 at 247.0 | The identity of the parent belongs. We quote the test. The next example explicitly treats a different identity as insufficient. |
| 37 / 26 | [Black 8](../sources/R.x1.8.json) at 265.7, a–c at 277.9, 301.9, 314.1 | One exercise. The opening asks for subrings. Taken as an assertion, (a) is false under the printed convention. The vector space assertions in (b) and (c) hold. Keep all three within the question. |
| 37 / 26 | [Blue 8](../atoms/sequence-rings/ring.seq.answer.yaml) at 338.1 | Pairs (b) with (a) by closure under sums and products and absence of an identity, then accepts (c). These verdicts are sound. The paragraph supplies neither estimates nor a test of every candidate identity. Addition and multiplication alone would leave zero and negatives unchecked. |
| Original | [Two channels](../atoms/sequence-rings/x.ring.seq.pairs.yaml) | Distinguish an internal from a shared identity, then disprove product closure from linear closure. A missing position explains why the pulse argument has a hypothesis. |

The blue label 7 preceding 8 belongs to the unique left identity problem.
Keep [#174](unique-left-identity.md) and its two keys there. Reuse
[its identity laws](../atoms/ring-identities/ring.one-sided-identity.yaml)
and [#200’s ambient ring](../atoms/zero-divisors/ring.divisors.ring.yaml).
No uniqueness assumption or zero-divisor predicate enters here.
[Vector laws](../atoms/linear-maps/lin.maps.vector-laws.yaml) give the subspace test.
[Labels](../atoms/coordinates/lin.coords.labels.yaml) specify an indexed family.
[The rational track](../atoms/coordinates/lin.coords.pulse.yaml) is a voluntary detour
in hint 2. The track uses finite linear combinations over ℚ. Here a product
detects a coordinate over ℝ or ℂ. Existing group direct sums also do not
establish the sequence multiplication or estimates.

## Blueprint and proof routes

[Inventory](../clusters/sequence-rings.json) ·
[Lean in Arche.SequenceRings](../../lean/Arche/Lessons/Rings/SequenceRings.lean) ·
[Public import types](../../tests/sequence_rings.lean)

Use `RCLike K` for the common argument and instantiate both requested fields.
Use pointwise operations on ℕ → K and K × K. The importer expands membership
in each set. `LinearPart` is exactly the zero, sum and arbitrary scalar test.
`RingPart` requires zero, addition, negatives and products. `Internal`
quantifies over a member and tests both laws on all members. Membership of
1 is a separate condition. We take the ambient ring and vector space laws,
inheritance of equations, the subspace and subring criteria, and elementary
finite-set, modulus and real order facts as inputs. No claimed proof of
Roman’s general Theorem 1.40 here.

| Draft in sequence-rings | Declaration and steps |
| --- | --- |
| [Negatives](../atoms/sequence-rings/ring.seq.negatives.proof.yaml) | `negatives` scales by −1. This is the additive step of hint 1 and both exercises. |
| [Finite support](../atoms/sequence-rings/ring.seq.sparse-closure.proof.yaml) | `sparseClosure` uses empty support, a finite union for sums, and a subset of the first support for scaling and products. |
| [Null sequences](../atoms/sequence-rings/ring.seq.fades-closure.proof.yaml) | `fadesClosure` starts with zero. For hint 1, `sums` takes the later of two ε/2 starts. For hint 3, `scaling` uses ε/(‖a‖ + 1), including a = 0. `products` takes the later start for ε and 1. |
| [Bounded sequences](../atoms/sequence-rings/ring.seq.limited-closure.proof.yaml) | `limitedClosure` supplies the nonnegative bounds 0, M + N, ‖a‖M and MN. Each of the three proofs keeps `linear` separate from `products`. |
| [Pulse](../atoms/sequence-rings/ring.seq.single.proof.yaml) and [identity test](../atoms/sequence-rings/ring.seq.forced.proof.yaml) | For hint 2, `single` proves singleton support, a zero tail from i + 1, bound 1, each displayed product entry and all memberships. `forced` takes arbitrary e and reads its left equation on the i-th pulse at i for every i. It needs no assumption that e belongs. |
| [Part a](../atoms/sequence-rings/ring.seq.sparse-identity.proof.yaml), [b](../atoms/sequence-rings/ring.seq.fades-identity.proof.yaml), [c](../atoms/sequence-rings/ring.seq.limited-identity.proof.yaml) | `sparseIdentity` excludes 1 by the infinite support. `fadesIdentity` sets ε = 1 and tests N itself. Each calls `forced` on any internal candidate. `limitedIdentity` uses bound 1 and both pointwise unit laws. |
| [Wording](../atoms/sequence-rings/ring.seq.printed.witness.yaml) and [intact solution](../atoms/sequence-rings/x.ring.seq.book.solution.yaml) | `printedCounter` keeps ring closure and refutes the shared test. `classify` assembles all three verdicts, including vector closure and both identity demands. The editorial attribution stays separate. |
| [Two subspaces](../atoms/sequence-rings/ring.seq.linear.proof.yaml) and [failed product](../atoms/sequence-rings/ring.seq.product.witness.yaml) | Pair hint 1 uses `twoLines` to check zero, sums, scaling and negatives. For hint 2, `square` checks (1, −1), its actual square and failure of closure. `productCounter` keeps the subspace antecedent. |
| [Silent channel](../atoms/sequence-rings/ring.seq.axis.proof.yaml), [failed inheritance](../atoms/sequence-rings/ring.seq.shared.witness.yaml) and [pair solution](../atoms/sequence-rings/x.ring.seq.pairs.solution.yaml) | `own` uses the second coordinate for product closure, checks membership and both laws for (1, 0), and excludes (1, 1) and (0, 1). The witness uses the same calculation. `pairs` assembles the verdicts. Compare the missing (0, 1) to `single` when returning to `forced`. |

## Replay

From the checkout use the [study setup](../study/README.md).
Append `--copy "$PDF"` to any of the first three commands to check the supplied
edition privately. The public route also works without it.

```sh
python3 tools/source.py R.p017-020.sequence
python3 tools/source.py R.p025-028.subring
python3 tools/source.py R.x1.8
python3 tools/source.py R.x1.8.answer
python3 tools/source.py ring.seq.printed
python3 tools/work.py coverage --edition R --passage R.p037-040 --unit R.x1.8
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests/test_sequence_rings.py tests/test_coverage.py tests/test_source.py tests/test_zero_divisors.py
export NODE_PATH="$PWD/build/study/node_modules"
node --test tests/sequence-rings.test.cjs
ARCHE_EVIDENCE_READING=sequence-rings node --test tests/evidence-notes.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean -DwarningAsError=true --stdin < ../tests/sequence_rings.lean
```

## Writer checks

The isolated build with these formal inputs on `c182693f` completed
18,605 Lake jobs using an existing pinned dependency cache, Lean
4.37.0-rc1, Mathlib `6ebcce37` and TauCeti `1ecb9b50`. The strict
importer used the project root and both TauCeti imports. All 16 axiom
reports list only `propext`, `Classical.choice` and `Quot.sound`.
The generated catalogue check included 1,027 names, 15 in this namespace.
The other theorem, `square`, is an intermediate witness checked by the
public importer. For a negative replay, after building, run from
`lean/` without changing the source.

```sh
sed 's/¬ Internal (fades K)/Internal (fades K)/g' ../tests/sequence_rings.lean | lake env lean --stdin
```

Lean refused both `classify` and `fadesIdentity` at the changed type.
The mutation still excludes 𝟙 but wrongly demands a different identity.
This checks conclusion sensitivity. It cannot certify the proof route.

All three private edition lookups matched. Graph, anchor and catalogue
checks passed. The catalogue row was 49 atoms, 11 proofs with 11 exact
targets, no legacy targets, 47 nonempty prerequisite lists and two reasoned
links. Python 3.13.1 ran the focused regressions. Six study cases passed on
Node 26.3.0 with Playwright 1.65.2. The focused evidence run followed
14 links with scripts and 14 without, preserving both note boxes.
With scripts enabled Find cannot search a closed answer. Without scripts
use the native disclosures and avoid Find until ready for spoilers.

## Handoff

`M037/R.x1.8/subrings/direct` covers one start with all three parts and
the matched answer. These are drafts. No separate Sage or GAP replay
is claimed. Independent mathematical and teaching readings and owner
acceptance remain separate.

Under [M037](https://github.com/emanuelelongoni/arche/issues/200)
the next black heading here is **M037/R.x1.9/inverse/direct** at 362.1
on PDF 37. Reconstruct the matrix polynomial from Example 1.23 and
check the proposed inverse in both orders. Keep the 1.5 continuation
and remaining starts in `M037/R.p037-040/survey/source`. The two earlier
maps leave the shifts of Example 1.12, a general proof of Theorem 1.40,
the matrix test of Example 1.41, the surrounding surveys and checks of
downstream uses open. The [zero-divisor follow-up](zero-divisors.md)
has its own keys.
