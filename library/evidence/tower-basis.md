# How long is one letter? · M042 · #205

[Try the message](../study/tower-basis.html) directly in a browser.
This guide contains answers. The [cluster](../clusters/tower-basis.json)
is a draft reading of Roman IV, Theorem 1.11 with two finite bases.

## Three ways in

* **From a field.** Assume field arithmetic and finite sums. Open
  “Explain the key” and write down a candidate ordering. To see why
  zero is enough, visit [the coefficient test](../study/coordinates.html#test).
  There K names any scalar field. On returning, decide first which of
  F and K supplies weights for the row under consideration. Try each
  hint before opening the array. Compare even the zero entry. Check
  your own ordering by distributing, with each weight attached to its
  vector. The reading can end at the two counts.
* **From a basis.** With “I know bases” the explanation of coordinates
  is skipped. Use the same keys or start with [the relay](../study/tower-basis.html#relay).
  For that task 8 is the receiver’s degree. Revisit the message solution
  if the row count itself is unfamiliar. The relay solution links to
  [Roman IV 11.18–19](../study/finite-towers.html). There K(d) denotes a
  particular subfield of a fixed closure of a **finite** base.
  In the relay task K is the proposed intermediate field.
* **From finite fields.** At [the proposal](../study/tower-basis.html#return),
  test whether the same converse survives over ℚ. Read the second hint
  for the two quoted results. Assume complex arithmetic and the
  irrationality of √2. Return to the message and find the exact
  multiplication that would lack its intended meaning.

Keep the original tab open. All links to other readings in the lesson
open separately. Closing the other tab preserves the unfinished question
and all writing in the first. Use Tab and Enter on hints, solutions,
evidence and return links. Editing and clearing are local to the page.
No persistence, grading or readiness assessment is supplied. With
scripts off the same disclosures work but browser Find can open answers.

## Printed sequence and scope

The [map](../sources/F.p017-020.tower.json) uses Roman IV, *Field and
Galois Theory* 2.0.0, physical pages from one and vertical positions
in points. The opening unit is `M042/F.p017-020/tower/rows`. Keep the
step order. In the proof, group by the upper vector, prove independence,
expand twice for spanning and count pairs. We write the scalar first
in each product. The two factors commute in E.

| PDF / printed | Demand and status |
| --- | --- |
| 14 / 15 | Three clauses on extension, intermediate field and tower. Use actual inclusions. The cut ends before the continuation on proper steps. |
| 17 / 18 | Scaling and finite degree, beginning at the heading on vector spaces. |
| 18 / 19 | Basis terminology and Theorem 1.11(1–2). The map has distinct positions for the two assertions and for the three parts of the proof. Only finite bases are treated here. |
| 24 / 25 and 30 / 31 | For the optional comparison use the divisibility direction of 1.23(3) and the simple-extension degree of 1.35(2). Neither full theorem is delivered here. |
| 204 / [211] | Chapter opener without a displayed folio. The next page shows 212. Theorem 11.2(2) leaves a count to the reader. Here the base size is q. Its expression as a prime power, the first part of 11.2 and the rest of the block remain with M047. |

The messages, contrasting receivers and particular choice of the two
quadratic fields are Archē exercises. No numbered exercise has been
consumed. The array and the note about returning to multiplication are
part of the argument, with the same prerequisites as the calculation.

## Argument and imports

Read the [source](../../lean/Arche/Lessons/TowerBasis.lean) in
`Arche.TowerBasis` and the [public check](../../tests/tower_basis.lean).
F, K and E may inhabit different universes. Algebra maps between
fields represent inclusions and `IsScalarTower` identifies the two
routes out of F. The action `b j • a i` multiplies by the image of
the lower vector in E. Both label types are finite, with no restriction
on whether the first basis vector is one in the general argument.

| Consumer | Checked steps |
| --- | --- |
| [Grid](../atoms/tower-basis/fld.tower.grid.yaml) and [Regroup](../atoms/tower-basis/fld.tower.regroup.proof.yaml) | `key_apply` identifies the basis entries. `regroup` splits a sum over pairs, uses scalar associativity and factors each row. |
| [Independence](../atoms/tower-basis/fld.tower.independent.proof.yaml) | `testZero` applies the finite zero test over K to row sums and then over F to each row. |
| [Spanning](../atoms/tower-basis/fld.tower.spanning.proof.yaml) | `fill` takes the lower coordinates of each upper coordinate. Two basis reconstruction equations recover x. `spanning` uses that family for the full span. |
| [Basis](../atoms/tower-basis/fld.tower.product.proof.yaml) | `key` uses `Basis.mk` with the two results. `product` invokes injectivity of independent families and the constructed basis coordinate equivalence for existence and uniqueness. |
| [Degree](../atoms/tower-basis/fld.tower.degree.proof.yaml) and [size](../atoms/tower-basis/fld.tower.count.proof.yaml) | `degrees` counts labels of `key` with `Fintype.card_prod`. `countMessages` chooses a finite basis and proves explicit finiteness by injection into the function space. Count that space via the same bijection. |
| [Message](../atoms/tower-basis/x.fld.tower.message.solution.yaml) | `message` reads rows (1,1), (1,−1), (0,1) of the displayed keys by `regroup`, then specialises `degrees` and `countMessages`. No restriction on characteristic. The size conclusions alone assume finite F. The general part uses the four preceding rows. |
| [Necessity](../atoms/tower-basis/fld.tower.obstruction.proof.yaml) and [relay](../atoms/tower-basis/x.fld.tower.relay.solution.yaml) | `obstruction` uses the actual inclusion between intermediate fields, quotes `FiniteDimensional.left` and `.right` and chooses finite step bases. Apply `degrees` and exhibit the upper degree as quotient. `relay` rejects 3 dividing 8 and applies the count twice. No existence of external extensions needs to be assumed as a theorem. The two fields are inputs. |
| [Quadratic](../atoms/tower-basis/fld.tower.quadratic.proof.yaml) | `quadratic` checks the monic annihilator, uses `minpoly.dvd` for the upper bound and `minpoly.two_le_natDegree_iff` for the lower bound. Transfer by `IntermediateField.adjoin.finrank`. |
| [Failure](../atoms/tower-basis/fld.tower.converse.witness.yaml) and [proposal](../atoms/tower-basis/x.fld.tower.proposal.solution.yaml) | `proposal` checks the complex and real square identities, excludes rationality by imaginary part and `irrational_sqrt_two`, uses `quadratic` twice, and exhibits 2 dividing 2. `nonReal` puts the second field inside the real image by minimality and compares imaginary parts at i. The witness includes both finite-dimensionality claims and the infinite base. |

### Boundaries with other work

* M029 #192 supplies [the coefficient test](../atoms/coordinates/lin.coords.test.yaml)
  for finitely supported families. Here every index set for the two
  keys is finite. We invoke this fact through the coordinate equivalence
  of a basis. No general basis existence proof is repeated. The
  [direct sum](../atoms/linear-maps/lin.maps.concatenate.yaml) uses tagged
  summands, which do not give the pairs needed here.
* M047 #210 already uses [the tower law](../atoms/finite-fields/fld.finite.quoted-tower.yaml)
  and [the size formula](../atoms/finite-fields/fld.finite.quoted-cardinality.yaml).
  This supplies proofs at their finite uses. The [existing inclusion proof](../atoms/finite-fields/fld.finite.inclusion.proof.yaml)
  invokes Mathlib for necessity and repeats a Frobenius block for
  sufficiency. It remains unchanged. Our relay only treats one proposed
  inclusion. The [eight-element example](../atoms/finite-fields/fld.finite.eight.yaml)
  also excludes capture by an entire union.
* M075 [compares automorphisms](../study/frobenius.html) on the two
  towers. M076 [changes stages](../study/cofinal-stages.html) in a
  directed diagram. The degree obstruction alone makes no assertion
  about compatible residues, cofinality or cocones. These are optional
  continuations after the M047 repair. The
  [group index calculation](../atoms/cosets/grp.cosets.index-multiplicative.yaml)
  uses cosets. Its labels cannot substitute for field coordinates.
