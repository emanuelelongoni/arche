# Who left the product alone?

M044/F.p116-119/fixing/eight · #207 under #170 · Roman IV 2.0.0 · drafts

[Start at the product](../study/fixing.html#diamond) ·
[Try the order question](../study/fixing.html#order) ·
[Exercise 5.3](../study/fixing.html#one) ·
[Change the base](../study/fixing.html#base)

## Which information survives?

A product can forget two signs at once. In ℚ(ζ), with ζ of order eight,
the two factors r = ζ − ζ³ and i = ζ² give three different questions
to ask of the same four automorphisms. The group fixing ri is neither
of the groups fixing the factors. Moving the base to ℚ(i) changes which
questions can distinguish the allowed maps. The final cancellation is
a way to check that change without trusting the drawing.

The [source map](../sources/F.p116-119.fixing.json) anchors this original
task to Roman’s progression. Page pairs below count PDF then print.

* Figure 5.3 on 103/106 gives the two maps. Theorem 5.9 on 104/107
  reverses the order. Theorem 5.10 on 105/108 gives closure operations.
  We extract only extensivity from its first part.
* [The existing field input](../atoms/order-transport/order.transport.field-input.yaml)
  locates 5.14 on 107/110 and 5.24(3) on 113/116. In the first,
  the correspondence uses closed elements. Invoke the second for
  all intermediate fields and subgroups of a finite Galois extension.
  Neither closedness nor surjectivity follows from antitonicity.
* The [degree–index input](../atoms/fixing/fld.fixing.degree-index.yaml)
  is a separate conclusion on 113/116. Theorem 5.24 starts at height
  154.6, part (3) at 301.7. In the first index equation at 461.9,
  take the lower intermediate field to be k and the upper one K.
  This gives [K : k] = [Gal(E/k) : H(K)]. The finite Galois instance
  of Mathlib’s `IntermediateField.finrank_eq_fixingSubgroup_index`
  supplies exactly this step in `quadratic`.
* The Examples heading and 5.35 start on 119/122. Figure 5.10 and the
  fixed fields are on 120/123. Roman uses distinct primes and an earlier
  degree calculation. Our example takes one negative radicand and uses
  the cyclotomic description over ℚ. The labels 3, 5, 7 are exponents
  on ζ, independent of Roman’s subscripts. The combined diagram pairs
  the two nodes at each position. Every line means field inclusion
  upwards and subgroup inclusion downwards. Neither this calculation
  nor the binary bound rule proves the restriction theorem in 5.33.
* In the [exercise map](../sources/F.x5.3.json), printed 137 is PDF
  134. The blue 2 at height 352.5 gives generators after problem 2.
  Black 3 at 364.5 asks for two equality tests. The **next** blue 2,
  at 441.3, tests a single vector and a single coset, in that order.
  Its reference to a quotient group is unnecessary. Use the coset
  set, with I ≤ J arbitrary. Both converse arguments are supplied
  in this lesson. Exercise 4 starts at 502.1. No renumbering of the
  printed answers or extra exercise start is inferred.

## What to bring, and where

* The first prediction assumes field arithmetic, a least generated
  field and the order of an element. The guided entry supplies the
  pointwise interpretation. The short entry keeps both symbols.
  Hint 1 asks for a square root of one. Hint 2 needs substitution
  in a field expression. No completed column is assumed. The given
  facts about ζ are quoted separately from Galois recovery. Use the
  former to construct the maps and list the subgroups, the latter
  to identify the fixed fields and exclude an extra field.
* The order question starts afresh with maps on an arbitrary extension.
  Hint 1 restricts a universal quantifier, hint 2 uses reflexivity.
  The two-element chain needs neither a field nor normality.
  M093 supplies [the notation](../atoms/tower-return/fld.return.fixing.yaml)
  and [the comparison](../atoms/tower-return/fld.return.comparison.proof.yaml).
  Its f is Fix here and its g is H. Its Krull theorem is specific to
  the indicated directed finite-field tower. The paired constant
  maps here defeat an abstract inference even when the comparison
  holds. The witness is not a field counterexample.
* The [bound detour](../study/order-return.html?practice=F.x5.13#fixing)
  uses M095’s [binary result](../atoms/order-transport/x.order.transport.fields.solution.yaml).
  Return to the unfinished drawing by closing the new tab. M095’s
  non-surjective comparison example concerns reflection and missing
  bounds. Keep its failure distinct from our constant maps.
* Exercise 5.3 needs M042’s [degree notation](../atoms/tower-basis/fld.tower.degree-notation.yaml)
  for the one-vector test and the [left coset](../atoms/cosets/grp.cosets.coset.yaml)
  for the single-coset test. Both hints are local. Only the solution
  uses the coset equality criterion. The index-one conclusion is
  already a clause of `grp.cosets.index`. Isolate this clause and
  avoid making the whole index discussion a prerequisite of the
  question. M042’s quadratic argument concerns specified complex
  numbers. Here the index formula computes the degree in an abstract
  cyclotomic field.
* The base task restates the labels and both elements. The first
  hint asks for one generator, the second offers power reduction
  and finite Galois recovery. Cancellation uses i ≠ 0.
  M043’s [embedding test](../study/root-choices.html#maps) explains
  how to constrain one image. Its normality and splitting definitions
  clarify the hypothesis of recovery. No cubic or inseparable example
  is needed here. M047’s [finite stages](../study/finite-towers.html)
  use fixed points of Frobenius powers in a specified closure of a
  finite field. Neither such a stage nor its degree is being used
  for the rational extension.

The [cluster](../clusters/fixing.json) owns the local claims.
The [atoms](../atoms/fixing/) name the exact outgoing dependencies.
The archived order examples, group crosswalk and pending names provide
no replacement for the four labelled automorphisms on this field.
Keep `grp.order.galois-connection` and
`grp.order.galois-closed-elements-correspond` for the general order
theory. The pointwise restriction proof here works directly on field
elements. The original catalogue, pending group work and owner statuses
are unchanged.

## Formal scope

Read [Fixing.lean](../../lean/Arche/Lessons/Fixing.lean) in namespace
`Arche.Fixing` with [the public import test](../../tests/fixing.lean).
The test checks selected whole types and named dependencies, including
the proof terms Lean can extract from a large simplification.

| Reader’s move | What to check in Lean |
| --- | --- |
| Degree one | `degreeOne` uses `finrank_eq_one_iff'` to choose a single nonzero spanning vector. Apply spanning at 1, invert the coefficient and close under multiples. Use 1 in the converse. K is an intermediate field in L, so K = L means K = ⊤. Any inclusion is allowed by taking the small field as base. |
| Index one | `indexOne` tests the cardinality of the **set** J ⧸ I and compares representatives with the identity using `QuotientGroup.mk_eq_one_iff` both ways. Neither normality nor finiteness is assumed. The natural-number conventions for finrank and index give zero for infinite dimension or index, harmless in tests for one. `bothTests` combines the independent equivalences. |
| Checklist | `reversal` restricts the tests on individual members in both directions. [A second proof](../atoms/fixing/fld.fixing.reverse.proof-relation.yaml) derives both reversals from the relation between the two maps. Its certificate is `reversal_from_relation` in [FixingByRelation.lean](../../lean/Arche/Lessons/FixingByRelation.lean). `checklist` reuses `Arche.TowerReturn.testFix` to exchange the two quantifiers and instantiates it twice. The constant maps on Bool in `wrongReturn` meet that comparison yet fail on false. `recover` explicitly calls the inverse laws of `Arche.OrderTransport.fieldInput` on a finite Galois extension. |
| Name the field | `cyclotomicInput` takes the primitive root from Mathlib, finite dimensionality and Galois from the cyclotomic extension, and the degree from irreducibility over ℚ and φ(8). `ambient` checks generation. `σ` is the inverse of `autEquivPow`, a multiplicative equivalence. Its law certifies composition. `labels` checks all units. The local rational algebra instance selects the one on the cyclotomic field. |
| Product | `halfway` excludes +1 using the order. `squares` expands r² and then multiplies the squares. `changes` rules out unchanged negatives. `signs` computes the three powers at ζ, swaps ζ and ζ³, and takes differences, squares and products. `culprit` tests the actual product and both inequalities. |
| Read the columns | `generator` extends the test by induction over generated field expressions for any x. `rows` checks all labels. `baseFixers` checks the forward extremes. `compareGroups`, `groupEq`, `twoForceThird` and `bitPatterns` in `allGroups` test membership at the three extra labels, use all three product implications and classify the surviving patterns. The finite Galois theorem is unnecessary at this stage. |
| Read back | `endpoints` and `partners` invoke the finite Galois equivalence of the two equations. The latter compares every label for an arbitrary proposed subgroup. `allFields` uses the left inverse on the subgroup list. `distinctBranches` excludes both field and subgroup containment for each ordered pair of different extra labels. |
| Bounds | `twoBranches` invokes `Arche.OrderTransport.fields` for the meet and join. `full` excludes every proper possibility for a subgroup containing two different extra labels. The common label must be 1. Recover both fields. `quadratic` checks that the fixer has two members and applies the index formula. `productDiagram` instantiates the result on r and i and checks all three degrees. |
| Move the base | `changeBase` gives the membership test on all labels as automorphisms of E fixing ℚ(i) pointwise, their common fixed field and the cancellation for each such map. The group is represented inside the original group throughout. |

No independent computational replay is claimed. The decisions over
finite label sets are Lean proofs. They use the actual automorphisms
via σ. The correspondence, index formula, cyclotomic description and
general facts about bases and cosets are quoted at their stated scopes.

## Continue the assignment

Keep the 20 passage blocks and 31 starts in
[the original inventory](../../commission/README.md).
The next bounded task is `M044/F.x5.1/fixed/subfield`, PDF 134,
printed 137, before the two blue labels. Retain the intact request,
account for zero, one and the nonzero condition for inverses, and
test the supplied solution. The generated-field argument here works
with a single map and does not discharge that exercise.

Prefix the following passage demands with `M044/`. They mark the next
work at each block, leaving its full occurrence survey open.

| Unit | Demand and route | Scope retained |
| --- | --- | --- |
| F.p084-087 | symmetric/leading | Symmetric functions, elementary examples and Newton’s theorem. [The leading term](../atoms/symmetric-polynomials/fld.symm.leading-exponent.yaml) of a product of elementary symmetric polynomials (Lemma 3.4, part 2) and [one cancellation step](../atoms/symmetric-polynomials/fld.symm.cancel-one-term.yaml) are drafted (#321, [map](../sources/F.p084-087.symmetric.json)). [The independence in 3.7](../atoms/symmetric-polynomials/fld.symm.largest-marked-term.yaml) is drafted with a repaired proof, beside [the refuted inference](../atoms/symmetric-polynomials/fld.symm.every-marked-term-survives.yaml) of the printed one (#383). The general polynomial in 3.3 and Newton’s theorem 3.11, with its induction, integrality clause and part 2, remain |
| F.p088-091 | induction/formulas | Finish the symmetric argument and begin the overview |
| F.p092-095 | formulas/construction | What a formula must express and the allowed steps |
| F.p096-099 | closure/axioms | Finish the overview and begin the closure and fixed-field terminology |
| F.p100-103 | maps/definition | 5.3–8, examples 5.6–7, radicals and the complete Figure 5.3 |
| F.p104-107 | closure/iterations | 5.9–15, diagrams, idempotence, image descriptions, restricted bijection and closed lattices |
| F.p108-111 | degree/comparison | Index and degree arguments through 5.23 and the start of closedness |
| F.p112-115 | closed/criterion | 5.24 with both directions and the subsequent normality argument |
| F.p116-119 | primes/signs | Lifting, 5.33, polynomial groups and Roman’s distinct-prime example from 5.35 |
| F.p120-123 | diagram/finish | Finish 5.35 and Figure 5.10, retain 5.36 and later examples and the generic polynomial |
| F.p124-127 | discriminant/square | Discriminant, alternating group and the first cubic cases |
| F.p128-131 | cubic/realisation | Finish the cubic, examples and the first realisation results |
| F.p132-135 | generators/dihedral | Finish realisation, reconstruct the printed arguments and inspect 5.1–12 |
| F.p136-138 | splitting/cubics | Finish 5.12 and account for 5.13–17, including the final solution continuation |
| F.p216-219 | posets/chains | Appendix A definitions and examples |
| F.p220-223 | maximal/zorn | Zorn, lattices, embeddings and monotonicity |
| F.p224-227 | bounds/repair | A.14, intersection structures and exercises through A.13 |
| F.p228-231 | appendix/finish | Finish A.13–14 and inspect references and symbols for substantive notes |
| F.p232-235 | index/locators | Check symbols, terms and references before disposition |
| F.p236-236 | index/end | Classify the last index entries after checking their mathematical content |

The [numbered starts](../../commission/starts.csv) in this assignment are
`F.x5.1`–`F.x5.17` and `F.xA.1`–`F.xA.14`. This draft maps 5.3.
Keep M095’s [5.13](../sources/F.x5.13.json) and
[A.9](../sources/F.xA.9.json) distinct, including their review and
convention checks. The remaining 28 starts, their subparts, page
continuations and supplied answers all remain open. Cross-check
`M045/F.p139-142/units/eight` for an instructional derivation of the
cyclotomic input. No blanket passage or exercise completion follows.

## Reproduce

From the repository root with [the offline test dependencies](../study/README.md)
installed, use the public files alone.

```sh
python3 tools/source.py F.p116-119.fixing
python3 tools/source.py F.x5.3.answer
python3 tools/source.py fld.fixing.bounds.proof
python3 tools/work.py coverage --edition F --passage F.p116-119
python3 tools/work.py coverage --edition F --unit F.x5.3
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_fixing.py tests/test_coverage.py tests/test_root_choices.py tests/test_tower_basis.py tests/test_order_return.py tests/test_source.py tests/test_atom_sources.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/fixing.test.cjs tests/order-return.test.cjs tests/root-choices.test.cjs
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/fixing-imports.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/fixing.lean
lake env lean --stdin < ../build/fixing-imports.lean
```

Writer checks used an isolated clone of the pinned cache with Lean
4.37.0-rc1, Mathlib `6ebcce37335b` and TauCeti `1ecb9b509a56`.
The supplied copy matched both public map fingerprints. The
[passage](../../commission/coverage/F.p116-119.fixing.json) and
[exercise](../../commission/coverage/F.x5.3.json) import records first
referred to the checks at `8a704402` and, for the two revised proofs, at
`85ed3627`. They now refer to `f3b4ac90`, where the import test was repeated
(#282). The generator proof now names
the least-field convention, and the checklist proof names the translation
from M093. The diagram solution explicitly applies the endpoint pairs
and the quadratic degree calculation now requests the degree–index
identity. These repairs changed no Lean source.

After merging through `c1370001`, the project and both TauCeti targets
built at `85ed3627`. The public test and generated catalogue checks
ran together, including all 24 local declarations and the quoted
Mathlib identity. The five printed axiom sets contain only
`propext`, `Classical.choice` and `Quot.sound`. The import records cover
the 11 proof atoms only. See the table for solutions, witnesses, quotes
and other applications.

The graph and anchors passed. The catalogue reported 46 drafts with
prerequisites, 11 proofs with 11 exact targets and two reasoned links.
All four questions have draft solutions. The 81 focused Python tests
and 24 offline browser tests passed. The browser checks include
independent entry, narrow keyboard use, hints and evidence with notes
preserved. No private copy is needed to read the lesson. The checks
do not grade prose or justify learner credit. Independent mathematical
and teaching readings of the revised material and owner acceptance
are separate gates.
