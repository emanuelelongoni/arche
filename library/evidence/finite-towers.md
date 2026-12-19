# Which finite fields are actually there?

[Try the question](../study/finite-towers.html) before reading the proof map.
The shared [preview instructions](../study/README.md) include a keyboard route.
The questions, detour and solutions work offline, including with scripting
disabled. Attempts last for this page only.

## Reading the evidence

These are draft arguments for [M047, #210](https://github.com/emanuelelongoni/arche/issues/210).
Read the [source](../../lean/Arche/Lessons/FiniteTowers.lean) in namespace
`Arche.FiniteTowers`. The [public import test](../../tests/finite_towers.lean)
uses `import Arche` and fixes the hypotheses, conclusions and directions.
Its final three examples combine the checks at the actual joins. They put
pairs in the product degree, keep K(3!) out of the entire tower, and put
both bases into every positive common stage.
The [cluster](../clusters/finite-fields.json) records the exact atom IDs.
Every row below uses the [same notation](../atoms/finite-fields/fld.finite.context.yaml).

The base F is any finite field, with q its cardinality. Ω is any chosen
algebraic closure, possibly in another Lean universe. A degree is positive.
A sequence index can be zero. In Lean `K` constructs a fixed field for each
natural argument, but only the positive arguments represent fields of order
qᵈ. `stages` forgets the field structure and takes a literal set union.
No embedding-existence test or abstract isomorphism identifies a subfield here.

| Reading step | Formal route and quoted inputs |
| --- | --- |
| [Count and identify](../atoms/finite-fields/fld.finite.fixed-field.proof.yaml) | `K` is the equaliser of an iterate of `FiniteField.frobeniusAlgHom` and the identity, with inverse closure. `fixed` gives the power equation. `stageCard` uses `FiniteField.card'`, the derivative argument in `galois_poly_separable`, splitting in Ω and `card_rootSet_eq_natDegree`. `uniqueSubfield` takes any subfield, applies `FiniteField.pow_card` to get containment and compares the finite counts. `stageDegree` uses `Module.natCard_eq_pow_finrank`. |
| [Compare two actual stages](../atoms/finite-fields/fld.finite.inclusion.proof.yaml) | `inclusionTest` uses `IntermediateField.finrank_dvd_of_le_right` from the tower law and `repeatBlock` by induction on the number of blocks. |
| [Locate x](../atoms/finite-fields/fld.finite.locate.proof.yaml) · [11.18](../atoms/finite-fields/x.fld.finite.all-degrees.solution.yaml) | `noOrderOne` excludes the printed first term. In `locate` the finite-dimensional instance for adjoining an algebraic element supplies a positive degree. Size and uniqueness identify the field. `allPositive` takes the predecessor as the sequence index. `positiveDirected` gives Roman’s product degree for use in `unionField`. |
| [Test the splitting-field inference](../atoms/finite-fields/fld.finite.splitting.witness.yaml) | `linearCounterexample` uses irreducibility and splitting of X over F. Its coefficients are scalars in every stage. A second splitting field of X over F would have the same dimension as F by uniqueness up to F-isomorphism, contradicting `stageDegree` at 2. |
| [Bring a pair together](../atoms/finite-fields/fld.finite.union-field.proof.yaml) | `unionField` constructs an intermediate field. The local claim `together` supplies the common stage for addition and multiplication. Scalars come from stage zero. Negation and inversion stay at their own stage. The membership equivalence rules out a larger generated field. |
| [Find a generator](../atoms/finite-fields/fld.finite.generator.proof.yaml) · [detect a stage](../atoms/finite-fields/fld.finite.capture.proof.yaml) | `generator` applies `Field.exists_primitive_element_of_finite_top` in the finite field and transports the generated field along its inclusion by `lift_adjoin_simple`. In `captured`, one generator suffices to obtain the listed multiple. A multiple suffices by `inclusionTest`. |
| [Refute 11.19](../atoms/finite-fields/fld.finite.directed-exhaustion.witness.yaml) | `powerDirected` uses the maximum index. `missingCubic` proves strict growth and directedness, then exhibits a generator absent from every stage using `Nat.prime_three.dvd_of_dvd_pow`. Positivity follows by `pow_pos` at every index. `firstSizes` and `eight` specialise the example to q = 2. `largerDegree` directly tests 3! against 8. `factorialStages` states the whole answer on the comparison with factorials. It adds the test for every n! and the degrees 2ⁱ, which exceed every n! while no stage contains K(n!) for n ≥ 3. |
| [Repair 11.19](../atoms/finite-fields/fld.finite.cofinality.proof.yaml) | `repair` applies `captured` to each K(d) in one direction and `locate` before the reverse implication in the other. Neither direction assumes growth or directedness. The three split solutions and [intact solution](../atoms/finite-fields/x.fld.finite.directed-union.solution.yaml) reuse the arguments above. `directed_union`, in [DirectedUnion.lean](../../lean/Arche/Lessons/DirectedUnion.lean), states all parts of the intact solution in one type. |
| [Compare factorials](../atoms/finite-fields/fld.finite.factorials.proof.yaml) · [try a new family](../atoms/finite-fields/x.fld.finite.another-family.solution.yaml) | `factorials` uses `Nat.dvd_factorial`. `shiftedFactorials` checks the strictly increasing variant too. `thirds` applies the generator test and `Nat.dvd_prime_pow` in both directions. `practice` checks growth, directedness, the cubic and the missed quadratic. |
| [Change base](../atoms/finite-fields/x.fld.finite.change-base.solution.yaml) | `commonMultiples` applies `Algebra.IsAlgebraic.tower_top` over each base and `repair` to the positive multiples of mn. For containment of both bases use `inclusionTest` on m and n dividing kmn. |

The nine `fld.finite.quoted-*` statements identify inherited inputs at their
consumers. They record uses of results from the pinned Mathlib. Their
original teaching routes remain separate work. The entry assumes ordinary
field operations, extension degree, divisibility, polynomials, roots and
the meaning of algebraic closure. It offers the inclusion argument as a
detour without inferring readiness or prior completion.

## Source boundaries and continuation

Steven Roman, *Abstract Algebra IV, Field and Galois Theory* 2.0.0.
The public maps carry the F digest, physical and printed pages, headings,
and separate occurrences for each prompt and answer. M001's four existing
11.19 question IDs survive. M047 adds independent solutions and prerequisite
links. The [archive and source report](../sources/README.md) works without a PDF.

| Stable demand | Disposition and residual |
| --- | --- |
| `M047/F.x11.18/positive-degrees/locate` | [PDF 214–215, pp. 221–222](../sources/F.x11.18.json). Both displays start at zero. Repair the range and use a simple extension. The answer says some coefficient field. The witness challenges the inference for an arbitrary such field. It does not refute choosing n = 1 deliberately. The splitting-field route is drafted for #327 in [the common-stage solution](../atoms/finite-fields/x.fld.finite.all-degrees.solution-common-stage.yaml), with polynomials over the union and the splitting field taken over the stage of the coefficients. Degree zero has [its own refuted claim](../atoms/finite-fields/fld.finite.degree-zero.yaml). Theorem 11.17 on PDF 213 cites Theorem 2.24 (PDF 74), whose normality criterion concerns irreducibles already having a root. The answer on PDF 215 makes no such citation. |
| `M047/F.x11.19/exhaustion/generator` | [PDF 215, p. 222](../sources/F.x11.19.json). Retain strict growth and directedness in the witness. The answer uses ordinary size to infer inclusion. The repaired condition is exact for arbitrary lists of positive degrees. Review the printed comparison and the proof map independently. |
| `M047/F.x11.20/common-closure/multiples` | [PDF 215, p. 222](../sources/F.x11.20.json). The next exercise uses a family beginning at degree zero again. Use positive k and a fixed Ω. Equality here makes no claim about independently chosen copies of algebraic closures. |
| `M047/F.p204-207/subfields/splitting` | Open. Reconcile the Frobenius results, finite splitting fields, the printed subfield criterion and multiplicative structure with the quoted inputs and the distinct proof here. |
| `M047/F.p208-211/order/irreducibles` | Open. Preserve the cyclic Galois description, polynomial degree, splitting fields, orders and Example 11.15 continuing on PDF 212. |
| `M047/F.p212-215/closure/splitting` | Partial. The factorial family on PDF 212–213, pp. 219–220, supplies the working comparison. The source proof of Theorem 11.17 via Theorem 2.24, the end of 11.15 and Example 11.16 remain open. |
| `M047/F.x11.1/subfields/count` | Draft [counts and change of base](subfields.md) in #274 use this inclusion test over each prime field. Preserve `F.x11.2` through `F.x11.17` as separate open starts with all parts, hints and answers. |

This accounts for three four-page surveys and twenty exercise starts without
marking any survey complete. Check the live claims before taking the next
demand. M075.q01 can reuse the inclusion argument. Prime-exponent
classification, colimits and the profinite return remain separate inquiries.
Independent mathematical review, reading the assembled route and owner
acceptance are outstanding on this draft.

## Reproduce the checks

Use the [preview setup](../study/README.md) and [shared pins](two-point-action.md).
The [finite Sage replay](replays/fld.finite.eight.sage.json) tests 36 ordered
inclusions in one field of size 4096. Only the Lean proof treats all stages.
The import test was repeated at `f3b4ac90`, after the union field gained its
negation step and the factorial stages their own certificate (#373).
It prints the axiom sets of the principal declarations. On the
pinned toolchain these are `propext`, `Classical.choice` and `Quot.sound`.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/finite-towers.test.cjs
python3 tools/source.py F.x11.18
python3 tools/source.py fld.finite.directed-exhaustion.witness
python3 tools/source.py F.x11.20
python3 tools/validate_atoms.py --report
mkdir -p build/dot_sage && DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/fld.finite.eight.sage.py
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean ../tests/finite_towers.lean
```
