# How many fields fit inside?

[M047 · #274](https://github.com/emanuelelongoni/arche/issues/274)
under [#210](https://github.com/emanuelelongoni/arche/issues/210) and
[#170](https://github.com/emanuelelongoni/arche/issues/170).

Start with [the two fields](../study/subfields.html#roman) or
[the prescribed field](../study/subfields.html#base). Each question
has its own writing space, two hints and a worked comparison. Use Tab and
Enter to follow the inclusion detour and return to your notes. External
readings and evidence open separately. Keep the original tab open.
Offline use needs no private edition. With scripts enabled, the reader
also protects closed answers against browser search. Notes last until reload.
An attempt after either worked comparison reuses the same idea.

## One numbered start

`M047/F.x11.1/subfields/count` belongs to Roman IV, *Field and Galois
Theory* 2.0.0, [exercise 11.1](../sources/F.x11.1.json). The supplied copy
matches the recorded digest. On rendered PDF 213, printed p. 220, the
heading at 210.9 points asks for GF(1024) then GF(729) in one sentence.
The next heading, 2 at 223.2 points, begins the primitive element problem.
Its blue answer, also labelled 2 at 407.7 points, addresses those subparts.
There is no intervening answer to 1. We supply the justification and ask
for the lists. Changing the base and testing a size bound are original
practice. The source totals gain one mapped start and no supplied answer.

## Read the argument against the certificate

The [23 drafts](../sources/F.x11.1.json) extend the
[finite fields cluster](../clusters/finite-fields.json). Each proof,
solution, statement, hint and witness has its own requirements.
Read [Subfields.lean](../../lean/Arche/Lessons/Subfields.lean) in
`Arche.Subfields` alongside the [import test](../../tests/subfields.lean).
The field types can be in different universes. Given a field of a specified
finite order, no embedding, characteristic or intermediate field structure
is assumed in the count.

| Where | Argument checked |
| --- | --- |
| [Prime base](../atoms/finite-fields/fld.finite.prime-base.proof.yaml) | `primeBase` uses `charP_of_card_eq_prime_pow` and `ZMod.algebra`. Every residue has a natural representative and all multiples of 1 lie in each subfield. Its inclusion transports characteristic. Positive dimension and `Module.natCard_eq_pow_finrank` give the power of p. For the size formula see [counting messages](../atoms/tower-basis/fld.tower.count.yaml). |
| [Optional detour](../atoms/finite-fields/fld.finite.count-detour.yaml) | Take q = p in [#210](finite-towers.md). `Arche.FiniteTowers.fixed`, `stageDegree`, `stageCard` and `uniqueSubfield` identify the fixed fields. `inclusionTest` uses the tower law and repeated power blocks. Neither the primitive element theorem nor the union argument enters this count. |
| [Divisors](../atoms/finite-fields/fld.finite.divisors.proof.yaml) | `classification` chooses one `IsAlgClosed.lift` into the algebraic closure of the prime field. The range equivalence preserves order under this injection. The images of E and S are K(n) and K(d). Injectivity of mapping subfields gives uniqueness, inclusion gives necessity, and `map_comap_eq_self` on a stage inside the range gives existence by pulling back. Reflection of inclusion gives the comparison of any two subfields. Powers are injective since p exceeds one. |
| [Both counts](../atoms/finite-fields/x.fld.finite.count.solution.yaml) | `both` instantiates `allOrders` with 2¹⁰ and 3⁶. Kernel computation checks each exact divisor set, the image by exponentiation and its cardinality. `listOrders` proves that order is a bijection on the actual subfields and transfers each count. |
| [Counting embeddings](../atoms/finite-fields/fld.finite.count-maps.witness.yaml) | `duplicate` obtains the subfield of order four and computes its degree two. It uses the order assertion of [Theorem 11.13](../atoms/frobenius/fld.frobenius.finite.yaml) via `FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic`. The two homomorphisms are inclusion and inclusion after squaring. Equality would give period one. Surjectivity of the automorphism makes both ranges the original S. This extra result enters only the warning about maps. |
| [Change of base](../atoms/finite-fields/x.fld.finite.over-four.solution.yaml) | `changeBase` starts with **any** B in E of the indicated size. `allOrders` counts all six subfields of GF(4096). The second use of `listOrders` filters by 2 dividing d. Its domain is the actual set of subfields containing B. The last conjunct supplies [the size counterexample](../atoms/finite-fields/fld.finite.threshold.witness.yaml) by taking degree three. |
| [Return to the tower](../study/finite-towers.html) | The question about doubling degrees reuses [the missing cubic](../atoms/finite-fields/fld.finite.eight.yaml), `Arche.FiniteTowers.missingCubic` and `eight`. A generator must occur in a single stage. A comparison with one finite upper field would not suffice to test a union. |

The coverage report binds the four proof records to the import test.
Its hash check covers the statement, proof, certificate, test and pins.
The two solutions and two witnesses have their own Lean links. The
programme report still lists them as unassessed because the import
ledger recognises proof records only. Use the rows above and the
public test to check their scope.

## Check and continue

At `6b5be1cc` the pinned Lake build completed 18,607 jobs using a local
dependency cache. The test imports Arche and TauCeti’s ActionAsFunctor
and Yoneda modules. All five checked declarations reported just
`propext`, `Classical.choice`, and `Quot.sound`. The separate
[Sage 10.10 replay](replays/fld.finite.subfields.sage.json) examined the
fixed sets for exponents 1 to n in one model per size. It also checked the
two equal images and the fields containing B. Exhaustiveness and the
arbitrary-field assertions use the Lean proof.

Use the [study preview setup](../study/README.md) and [pins](two-point-action.md).
From the repository root run

```sh
python3 tools/source.py F.x11.1
python3 tools/source.py fld.finite.count-maps
python3 tools/work.py coverage --edition F --passage F.p212-215 --unit F.x11.1
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests/test_subfields.py tests/test_coverage.py tests/test_source.py
export NODE_PATH="$PWD/build/study/node_modules"
ARCHE_EVIDENCE_READING=subfields node --test tests/subfields.test.cjs tests/finite-towers.test.cjs tests/evidence-notes.test.cjs
mkdir -p build/dot_sage && DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/fld.finite.subfields.sage.py
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean ../tests/subfields.lean
```

All material is draft. Independent mathematical and assembled reading
review on the proposed revision and owner acceptance remain open.
The quoted characteristic, embedding and finite Frobenius results retain
their own teaching obligations.

* **Next** `M047/F.x11.2/primitive/experiment` on PDF 213. Preserve the
  introductory order calculation, parts (a)–(c), the Wilson hint and
  the blue answer together. Check live claims before starting.
* `F.x11.3` on PDF 213 and `F.x11.4` through `F.x11.17` on PDF 214
  stay separate, with all their parts and supplied answers. Together
  with 11.2 these are the sixteen remaining unmapped starts.
* `M047/F.x11.18/splitting-field/irreducible-polynomial` is drafted for
  #327, apart from this exercise. An irreducible polynomial over K(n) has
  a root and [splits in K(dn)](../atoms/finite-fields/fld.finite.splits-in-multiple.yaml).
  Taking n = 1 covers every irreducible over the original base. The
  [common-stage solution](../atoms/finite-fields/x.fld.finite.all-degrees.solution-common-stage.yaml)
  then proves the union algebraically closed. The [coverage record](../../commission/coverage/F.x11.18.json)
  keeps the diagnosis and asks for an independent reading. All three
  four-page surveys stay open.
