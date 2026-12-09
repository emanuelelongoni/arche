# Writer's doubts: `10-representations-and-maschke`

Written by the writer of the lesson on 9 December 2026, before any attack. These are the units the writer was least sure of; nothing here has been checked.

## Least sure of

- Connections section, "The averaging of lesson 05 again", and the front-matter reason of the `same-idea-as` connection: the claim that d(g) = ρ(g)π₀ρ(g)⁻¹ − π₀ is a derivation into the module of maps V → W vanishing on W, and that item 3 of `grp.extensions.order-kills-cohomology` gives a' = π − π₀. Worked once by hand against that lesson's conventions (d(xy) = d(x) + x·d(y), d_a(x) = a − x·a); no script checks it.
- `grp.extensions.false-schur-scalar-in-infinite-dimension`: not in the plan and no script. The witness is C(t)^× acting on C(t) by multiplication. Check irreducibility and that multiplication by t has no eigenvalue.
- `grp.extensions.false-invariant-complement-is-unique`, paragraph "What is true": the bijection between invariant complements and homomorphisms U → W is proved in a parenthesis, uses finite dimension in its last step, and refers forward to Exercise 15 for the fact that a projection along an invariant complement is a homomorphism. The claim that the complement in the pair is unique rests on it.
- `x.grp.extensions.representations-and-maschke.16`: the proof that the group of order 18 (maps x → ±x + b of F_3^2) has no faithful irreducible complex representation is by hand; the script checks only the group, its centre and the relation t a t⁻¹ = a⁻¹. No claim of least order is made.
- `x.grp.extensions.representations-and-maschke.19` (level 4): Step 3, that the lattice has a Z-basis of exactly n vectors which is a Q-basis. The script checks only the 2 × 2 case at the end. The tag `tech.average-over-the-group` is used although nothing is divided.
- `x.grp.extensions.representations-and-maschke.18`: part (d) quotes `grp.linear.finite-subgroups-of-o2`, which is planned and not written. The remarks under "What else a reader might find" (uniqueness of the preserved inner product through Schur's lemma, unitary matrices, rational matrices and the crystallographic restriction) are not proved in the lesson.
- "Comparing the two proofs" after Maschke's theorem: the bullet that Proof A works for a subgroup H of finite index invertible in F, averaging over a transversal, is asserted with a one-line reason and no proof.
- `grp.extensions.eg-regular-representation-of-c3-over-three-fields`, over F_3: the argument that the invariant subspaces are exactly the kernels of the powers of N = ρ(c) − id is compressed. The script confirms the list of four subspaces by brute force.
- `grp.extensions.irreducibles-of-abelian-groups`: the remark that part 1 holds for finite-dimensional irreducible representations of any abelian group over any algebraically closed field is stated, not proved separately; nothing is claimed about part 2 for infinite groups.
- `x.grp.extensions.representations-and-maschke.07`: the closing remark that both decompositions are the only ones; for (a) it uses that the three transpositions act alike on an invariant line.
- `x.grp.extensions.representations-and-maschke.10`, "Where else": that every element of p-power order in GL_n(F_p) is conjugate to an upper unitriangular matrix is asserted from the Sylow theorems without proof.
- `x.grp.extensions.representations-and-maschke.06` (order-lines): the order B, E, G, A, D is meant to be forced by the wording of each line; a checker should test whether another order reads as a valid proof.
- `x.grp.extensions.representations-and-maschke.12` (example-hunt, rule-marked): two answers are given (Q_8 and S_3) and a family of others described; a fixed rule cannot mark it without checking the properties.
- Technique tags that fit the registry's wording loosely: `tech.split-with-a-section` in Proof A of Maschke (the registry speaks of lifting a basis or generators), `tech.interpret-the-fixed-points` in the converse and Exercise 3, `tech.restrict-the-action-to-a-subgroup` in Exercises 13 and 16 (the registry speaks of orbits), `tech.let-the-group-act` in Proof A of the theorem on abelian groups.
- "Where else" pointers to units not yet written (`grp.extensions.character`, `grp.extensions.character-orthogonality`, `grp.extensions.linear-characters`, `grp.linear.finite-subgroups-of-integer-matrices`, `grp.linear.crystallographic-restriction`) describe them from plan gists only.

General claims that the script tests on instances only:

- `grp.extensions.linear-representation`: that permutation and regular representations are homomorphisms (S_3, C_4).
- `grp.extensions.maschke-converse`: C_2, V_4, C_4, S_3 over F_2; C_3, S_3 over F_3.
- `grp.extensions.false-maschke-for-infinite-groups`: ρ(m)ρ(n) = ρ(m + n) for |m|, |n| ≤ 6; the unit is marked `none`.
- Exercise 5: six p-groups. Exercise 10(a): p ≤ 11 (marked `none`). Exercise 14: S_3 on F_5^3 and C_2 on F_3^2. Exercise 17: C_2, V_4, C_4 over F_2 and C_3 over F_3. Exercise 18: only the group H of part (a). Exercise 19: one 2 × 2 case.
- Maschke's theorem, complete reducibility, Schur's lemma, the lemma on commuting maps and the theorem on abelian groups have no script check at all, beyond the examples.

## Departures from the plan

- Added theorem units with proofs: `grp.extensions.kernel-and-image-invariant`, `grp.extensions.commuting-maps-common-eigenvector`.
- The plan's `proof-common-eigenvector` proves part 1 of the theorem on abelian groups only; part 2 (the converse, through the regular representation) is proved once, inside `proof-commuting-operators-are-scalars`.
- Added examples: `eg-one-dimensional-representations`, `eg-standard-representation-of-s3`, `eg-averaging-a-projection`, `eg-invariant-inner-product-for-an-element-of-order-three`, `eg-regular-representation-of-c3-over-three-fields`. Added false statements: `false-invariant-complement-is-unique`, `false-schur-scalar-in-infinite-dimension`.
- The witness of `false-schur-scalar-over-any-field` is the integer matrix M = (0, −1; 1, −1) of order 3, not a rotation matrix with irrational entries; the text says it is the rotation in another basis.
- The proof of the converse of Maschke shows a complement would be a line of fixed vectors directly, without passing through the quotient.
- All eight exercise ideas are used (Exercises 7, 4, 5, 11, 10, 3, 8, 18); eleven more exercises were added, 19 in all, one at level 4. The explore exercise quotes the finite subgroups of O_2 from `grp.linear` and does not use `grp.zoo.euclidean-plane`; `grp.sylow.sylow-of-gl` appears only in the "Where else" of Exercise 10, so that exercise does not really draw on it.
- Techniques: the plan's seven ids are all used; added `tech.reindex-a-product-along-a-bijection` (already proposed by this cluster), `tech.act-on-itself-by-translation`, `tech.count-fixed-points-mod-p`, `tech.abelianise`, `tech.restrict-the-action-to-a-subgroup`, and two new proposals, `tech.commute-with-an-irreducible-action` and `tech.eigenspaces-of-commuting-maps-are-invariant`.
- Assumes: more units than the plan lists (see the front matter), because the added exercises draw on other clusters.

## Overlaps and ids

- `grp.abelian.character` and `grp.abelian.dual-group` already treat one-dimensional complex representations of abelian groups; this lesson cites them and does not redefine "character". Lesson 11 of this cluster plans `grp.extensions.character` for the trace; the two uses of the word will need a sentence there.
- Exercise 18 overlaps `x.grp.linear.plane-isometries.16` and the planned `grp.linear.finite-subgroups-of-o2`; Exercise 19 is the step before the planned `grp.linear.finite-subgroups-of-integer-matrices`.
- Exercise 14 overlaps `grp.pgroups.elementary-abelian-complements` (the case of no group acting) and sits beside `grp.extensions.schur-zassenhaus-abelian-kernel`.
- Wanted but not citable (said in words instead): any unit of linear algebra (extension of a basis, rank formula, existence of an eigenvalue over an algebraically closed field, Gram–Schmidt, perpendicular complement); a unit saying that an element of p-power order in GL_n(F_p) is conjugate to a unitriangular matrix; a unit for the fixed points of a normal subgroup being permuted by the group (`grp.actions.fixed-point-set` is planned, its content unknown to the writer, so it is not cited).
