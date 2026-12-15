# Can you take a cube root of Frobenius?

[Start with a prediction](../study/frobenius.html) · [Practice](../study/frobenius.html#pair) · [Cluster](../clusters/frobenius.json) · [Lean source](../../lean/Arche/Lessons/Frobenius.lean) · [Public import](../../tests/frobenius.lean)

This is the opening investigation for [M075, #258](https://github.com/emanuelelongoni/arche/issues/258).
The question and the route are original to Archē. They use any finite
base field F of cardinality q, one algebraic closure Ω and actual subfields
of Ω. All automorphisms fix F pointwise. Products mean composition,
with the right factor applied first. The doubling degrees start at 1.
The prime 2 governs the degrees, independently of the characteristic of F.

## Reading route

Start with field extensions, automorphisms and congruences. The first
hint asks for the period at degree four. The second supplies the finite
theorem and asks whether the cubic test is available. The [field detour](../study/finite-towers.html#attempt)
covers actual subfields, the generator obstruction and the correction.
Readers already comfortable with divisibility can skip the longer
introduction. Both entries specify the tests and the notation.

Use [every pile size](../study/residues.html#all) to change from
integers to compatible classes. The coordinate at degree one carries
no choice. For the topology section assume neighbourhoods, the subspace
and product topologies and the discrete topology. The last part quotes
extension of embeddings into an algebraically closed field and the
surjectivity of self-embeddings over an algebraic base extension.
The factorial comparison uses cocones of functions, available from
[the change of stages](../study/cofinal-stages.html). None of these
detours presumes a previous visit. Close the other tab to return.
The two text areas hold separate, ungraded attempts on the open page.
With scripts disabled the native disclosures work, but browser Find may
open hidden text.

## What came from where

| Input | Boundary |
| --- | --- |
| [Roman IV, Theorem 11.13](../sources/F.p208-211.frobenius.json), 2.0.0, PDF 208–209, pp. 215–216 | The generator and its order are quoted. The proof using the number of roots and the order of the finite Galois group belongs to M047. The new source record locates the theorem and preserves that gap. |
| [Roman IV, 11.18](../sources/F.x11.18.json) and [11.19](../sources/F.x11.19.json), PDF 214–215, pp. 221–222 | Use positive degrees and the [M047 correction](finite-towers.md). Distinguish field closure from exhaustion. The erroneous size argument is never used. |
| [Aluffi, VIII.1.19](../sources/A.xVIII.1.19.json), corrected reprint, PDF 521–522, pp. 498–499 and [1.20](../sources/A.xVIII.1.20.json), PDF 522, p. 499 | Use the [M055 constructions](residues.md) at the powers of two and at every positive integer. No assertion here about the endomorphism exercise, other primes or the product in 1.21. |
| [M076 cocones](cofinal-stages.md) | The application to underlying sets in `cat.cofinal.fields` is exactly the uniqueness used at the factorial return. It does not by itself prove a field map exists. |
| Group library | [Distinct powers](../atoms/foundations/grp.foundations.distinct-powers.yaml), finite-order clause, and [the subgroup they form](../atoms/foundations/grp.foundations.powers-form-a-subgroup.yaml). Use [laws of exponents](../atoms/foundations/grp.foundations.laws-of-exponents.yaml) clause 1 for composition and clause 3 for the second practice hint and solution. The pair can be solved using only finite stages. |

The supplied F and A digests match the public edition records. The
finite-field theorem heading begins at y = 543.4 on PDF 208. The
earlier evidence and migration ledgers had no duplicate comparison
or unresolved citation discharged here. No edition exercise receives
new completion credit.

## Proof map

Names below are in `Arche.Frobenius`. The two universes of F and Ω
are independent. `Degrees` takes a small index type with a common upper
stage for each pair and arrows implying divisibility. For a list use
all divisibility arrows. `Tower` requires the finite fields of the indicated
degrees and coverage, never a compatibility or automorphism conclusion.
In `ofUnion`, `inStage` and `sameField`, the equation defining K(d)
identifies the lifted intermediate field with the original one.
`full` uses all positive degrees. `U` takes the field constructed by
`FiniteTowers.unionField` and `memU` identifies its exact elements.
`binary` applies `ofUnion`. The two concrete limits are definitionally
the M055 subrings `families reduceAll` and `families (reducePower 2)`.

| Consumer | Route and declarations |
| --- | --- |
| [Record and assemble](../atoms/frobenius/fld.frobenius.group.proof.yaml) | `stable` applies the power equation to any automorphism, including its inverse. `readStage` restricts σ and σ⁻¹ to the field, checks both inverse laws and applies `FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow` to this automorphism. `turns` rewrites powers on each side of the inclusion. `powerTest` uses the exact order and `pow_eq_pow_iff_modEq`. The [worked pair](../atoms/frobenius/fld.frobenius.two-tests.yaml) applies this test in `twoTests` at degrees two and four. `Tower.record` compares the same images along each inclusion. `reduceAt` and `actAt` compare representatives at a common stage. `together` puts the two arguments in one field for the operation laws in `glue`. `add` proves composition using stage preservation, `zero` handles the identity, and `glue` uses the negative family on both sides. `record_glue` tests the whole stage and `glue_record` evaluates at one element. `comparison` packages the group law. |
| [Krull basis](../atoms/frobenius/fld.frobenius.krull.proof.yaml) and [continuity](../atoms/frobenius/fld.frobenius.continuity.proof.yaml) | `finiteTest` inserts one point at a time. `krull` translates the identity basis from `krullTopology_mem_nhds_one_iff`, uses finiteness of every finite extension of F, then uses each stage as a permitted test. `sameStage` equates the two tests. `continuous_record` first reduces continuity into the [subspace](../atoms/top-limits/top.limits.quoted-subspace.yaml) to continuity into the ambient [indexed product](../atoms/frobenius/fld.frobenius.indexed-product.yaml) via `Continuous.subtype_mk`, then applies `continuous_pi`. `continuous_glue` pulls back stage tests. `homeomorphism` uses both results with Mathlib’s Krull instance and the product subspace of discrete ZMod coordinates. |
| [Density](../atoms/frobenius/fld.frobenius.dense.proof.yaml) and [fixed field](../atoms/frobenius/fld.frobenius.fixed.proof.yaml) | `imitate` reads one natural representative per neighbourhood. `dense` includes it in the subgroup. `fixedField` tests φ itself and identifies degree one with the base. Both equivalences are elementwise in the image of the scalar map. The two towers contain degree one. |
| [Cube](../atoms/frobenius/fld.frobenius.cube.proof.yaml) | `oneTurn`, `triple`, `cube` translate the equation by the composition law. `noRoot` tests degree 3. `divideThree` applies `ZMod.unitOfCoprime`. `third` proves compatibility by uniqueness after reduction and `root` proves unique existence. Index zero is included. |
| [Restriction](../atoms/frobenius/fld.frobenius.restriction.proof.yaml) | `square` compares both evaluations on the same doubling stage using the M055 restriction. `onto` invokes `IsAlgClosed.surjective_domRestrict_of_isAlgebraic` and `Algebra.IsAlgebraic.algEquivEquivAlgHom`, then uses the square to read back the specified family. |
| [Properness](../atoms/frobenius/fld.frobenius.strict.proof.yaml) and [intact solution](../atoms/frobenius/fld.frobenius.question.solution.yaml) | `integer` includes negative powers. `noInteger` tests the modulus 2 to the power of the absolute value of 3k − 1. `outside` and `fullOutside` exclude a global integer first on U, then on a lift to Ω. `answer` combines the two answers, density, strictness and fixed fields. |
| [Failure](../atoms/frobenius/fld.frobenius.injective.witness.yaml) and [group distinction](../atoms/frobenius/fld.frobenius.separate.proof.yaml) | `lost` gives two families, `witness` gives τ³ and φ on Ω agreeing on U and disagreeing on K(3). `solves` gives 3b = 1. [Division](../atoms/frobenius/fld.frobenius.divide-family.proof.yaml) in `divideFamily` gives 3(ba) = a for every binary family. [Cubing](../atoms/frobenius/fld.frobenius.cube-onto.proof.yaml) in `cubeRootOf` uses that formula to solve for every automorphism of U. Only `distinguish` introduces a hypothetical isomorphism to transport the solution back. |
| [Factorials](../atoms/frobenius/fld.frobenius.factorials.proof.yaml) and [practice](../atoms/frobenius/fld.frobenius.pair.solution.yaml) | `legs` and `factorialTest` use the actual `CofinalStages.fieldReturn` for two maps with target Ω. Both practice hints use `powerTest`. In `practice`, `turn` applies `pow_mul` before the second comparison. All seven assertions are about the maps on whole stages, with degrees 8, 16 and 6. |

## Continuing assignment and return

| Key after M075/ | Disposition and next demand |
| --- | --- |
| M075.q01/lattice/meet-join | Reuse M047 inclusion and generators. Derive and practise intersection and compositum as gcd and lcm. |
| M075.q02/unions/prime-bounds | Next independent slice. Classify unions by prime exponents including unbounded exponents. Prove the finite combination step using directedness. Supply a counterexample without it. |
| M075.q03/restriction/frobenius | Opening comparison on all positive degrees, both assignments and the factorial test here. Independent route review and transfer beyond the pair exercise remain. |
| M075.q04/two/tower | Doubling group, lost cubic and restriction here. Describe the full kernel and compare with the all-prime product after the relevant M055 work. |
| M075.q05/krull/basis | Stage neighbourhoods and inverse continuity here. Next identify open subgroups and indices via finite restrictions. |
| M075.q06/density/equality | Dense proper subgroups and common fixed field here. Vary the generator and test the resulting closure. |
| M075.q07/correspondence/double | Use the common fixed field as the first example. Prove the closed-subgroup theorem, with the abstract order argument and the topological identification separate. |
| M075.q08/cyclotomic/restrict | Set the base and finite cyclotomic levels, then determine the compatible restrictions and their image. |

For [M093, #265](https://github.com/emanuelelongoni/arche/issues/265),
enter through [the family comparison](../study/frobenius.html#comparison)
or [the neighbourhood question](../study/frobenius.html#topology).
Use `Tower.krull`, `Tower.fixedField`, `witness` and `factorialTest`.
Keep the earlier prediction intact. Return to the missing cubic through
the question of what information the restricted maps lose. The
saved return, fresh mixed-prime transfer and the proof relating
order closure to topological closure are separate work. The fact
that two groups fix the same elements establishes neither their
equality nor a general closure theorem.

## Replay

From the repository root with the [preview dependencies](../study/README.md)
and the pinned Lake environment, run

```sh
python3 tools/source.py F.p208-211.frobenius
python3 tools/source.py fld.frobenius.finite
python3 tools/work.py coverage --edition F --unit F.p208-211 --passage F.p208-211
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test tests/frobenius.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/frobenius.lean
```

The check uses pinned Lean v4.37.0-rc1, cached dependencies and
the project import. The route checks require named intermediate
results and reject axioms outside `propext`, `Classical.choice` and
`Quot.sound`. Stage selection, the embedding extension and the
choice of a lift use classical mathematics. The finite arithmetic
is checked inside Lean. There is no separate computational replay.
The records are drafts. Independent mathematical and teaching
review and owner assessment are outstanding.
