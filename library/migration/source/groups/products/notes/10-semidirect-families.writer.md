# Writer's doubts: `10-semidirect-families`

Written by the writer of the lesson on 9 December 2026, before any attack. These are the units the writer was least sure of; nothing here has been checked.

## Least sure of

- `grp.products.euclidean-group.proof-subtract-the-image-of-the-origin`, step 3: the linearity argument says "expand and compare term by term" without writing the terms out, and the script does not touch this theorem.
- `x.grp.products.semidirect-families.03` (a), (b), (d): the geometric arguments are checked only by a model inside D_4 for (a) and (b), and not at all for (d), whose answer is D_∞ × C_2.
- `grp.products.point-stabiliser-normal-complement.proof-stabiliser-acts-on-the-complement` and Exercise 21: new arguments not in the plan; the script checks only the matching step for n = 3, 4 and instances in affine groups.
- "Where else" pointers to units planned but not written were checked against their blueprint gists only.
- The `script` mark on `eg-generalised-dihedral-small`, `eg-affine-maps-of-z4`, `eg-dihedral-element-orders` and Exercise 1 covers their concrete claims; each also holds one general sentence checked on instances only.

## Departures from the plan

- `tech.rewrite-to-a-normal-form` is in the plan but not tagged: no proof or solution makes that move.
- Proofs added: `generalised-dihedral.proof-multiply-out-the-pairs`, `affine-group-classes.proof-centraliser-is-a-point-stabiliser`, `sn-as-semidirect.proof-sign-and-centre`, `point-stabiliser-normal-complement.proof-stabiliser-acts-on-the-complement`.
- `generalised-dihedral` gains a part 4; `affine-group-classes` is stated for any field; `point-stabiliser-normal-complement` is stated as an "if and only if n ≤ 4".
- False statements added: `false-inverting-element-gives-dihedral`, `false-affine-fixed-point-over-rings`, `false-isometry-with-nontrivial-linear-part-has-fixed-point`.
- Exercise 21 (level 4) is not in the plan's themes.

## Overlaps and ids

- `grp.linear.affine-group` is the same definition (linked `equivalent-to`); `grp.linear.euclidean-group-decomposition` is the case n = 2 of `euclidean-group`; `grp.permutations.s4-modulo-v4` is part 3 of `sn-as-semidirect`; `grp.permutations.regular-normal-subgroup` (planned) is the general form of Proof B and Exercise 21.
- Several `grp.zoo` units on dihedral groups reappear as Exercises 4, 5, 17 and 18 (a); `grp.zoo.dn-normal-form` writes elements in the other order.
- `grp.classification.dihedral-from-inverting-involution` overlaps the Q_8 false statement.
- Wanted but not citable: a definition of "sharply 2-transitive", "faithful action" as a unit of its own, frieze groups, Wilson's theorem.
