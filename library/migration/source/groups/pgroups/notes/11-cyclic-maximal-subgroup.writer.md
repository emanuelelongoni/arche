# Writer's doubts: `11-cyclic-maximal-subgroup`

Written by the writer of the lesson on 9 December 2026, before any attack. These are the units the writer was least sure of; nothing here has been checked.

## Least sure of

Proved for all n but scripted only for small cases:

- `grp.pgroups.cyclic-index-p-normal-form`, part 4: the central-quotient construction is tested only at orders 8, 16 and 27.
- `grp.pgroups.units-mod-prime-power.proof-binomial-expansion-of-1-plus-p` and Exercise 19: the exponent inequalities.
- `grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup`, cases (ii) and (iii) at p = 2, and every use of n ≥ 4 for M_(2^n).
- Exercises 16 (c), 17 and 20: scripted for n = 4, 5, 6 (Exercise 20 for n = 4, 5). The answers of Exercise 20 are 2^(2n−3), 2^(2n−3), 2^(2n−4) and 2^n.

Further:

- `grp.pgroups.two-groups-of-maximal-class-data` says the dihedral, quaternion and semidihedral groups are 2-groups of maximal class and cites `grp.nilpotent.dihedral-nilpotent`; the lesson does not prove the class, and says the converse is not proved here.
- The connection from `grp.pgroups.cyclic-index-p-normal-form` to `grp.extensions.h2-of-cyclic` uses `specialises`; the choice of `rel` is a judgement.
- All nine proofs, the normal-form theorem and Exercises 9 and 14 are `check=none`.

## Departures from the plan

- Theorem added: `grp.pgroups.cyclic-index-p-normal-form`, on which both definitions and every proof rest. Existence is proved by a central quotient of Z/N ⋊ Z/pN.
- Proofs added: `cyclic-index-p-normal-form.proof-cosets-and-a-central-quotient`, `cyclic-maximal-subgroup.proof-kernel-of-the-p-th-power-map`, `units-mod-prime-power.proof-solve-x-squared-equals-one`, `modular-group-properties.proof-sum-a-geometric-series`.
- False statements added: `false-cyclic-index-p-always-splits`, `false-index-two-cyclic-outside-2-groups`.
- The units theorem is stated modulo p^m, not p^n.
- The plan's technique ids `tech.adjust-the-generator`, `tech.n-over-c`, `tech.count-involutions` and `tech.separate-by-an-invariant` are not in the registry; registry ids for the same moves are used.
- Two planned `assumes` are not listed: `grp.homs.n-over-c` and `grp.pgroups.non-abelian-order-p-cubed-odd`.
- Exercise 3 is done for all n ≥ 4; Exercises 6, 17, 18, 19, 20 and 21 go beyond the plan's themes.
