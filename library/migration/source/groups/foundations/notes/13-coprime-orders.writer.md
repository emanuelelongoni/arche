# Writer's doubts: `13-coprime-orders`

Written by the writer of the lesson on 9 December 2026, before any attack. These are the units the writer was least sure of; nothing here has been checked.

## Least sure of

- `grp.foundations.coprime-factorisation.proof-count-the-products-then-squeeze`: the uniqueness step relies on x' commuting with g and hence with x and y. Worked by hand only.
- `grp.foundations.primary-factorisation-of-element`: the uniqueness induction and the exponent conditions are script-tested only in Z/N for N ≤ 60.
- `x.grp.foundations.coprime-orders.16`, second solution: the chain H_i with |H_i| = r^i is an unchecked proof.
- `x.grp.foundations.coprime-orders.20` (a): the valuation argument is tested on instances only, so the exercise is marked `none`.
- `grp.foundations.eg-sums-in-z12-against-the-bounds`: the remark that c = d in every cyclic group is tested for Z/n, n ≤ 60, and argued in one sentence.
- `grp.foundations.false-element-of-order-exponent`: "no smaller witness" depends on Exercise 12 and a short argument that groups of order at most 5 are abelian.

## Departures from the plan

- `grp.foundations.torsion` is not redefined (it is a unit of lesson 04); the lesson adds `grp.foundations.mixed-group`.
- `grp.foundations.order-of-commuting-product` gains a part with c = |⟨a⟩ ∩ ⟨b⟩| and a second proof, `proof-measure-the-shared-powers`.
- Theorems added: `pairwise-coprime-orders-product`, `primary-factorisation-of-element`, `exponent-and-element-orders`.
- Proofs added: `coprime-factorisation.proof-count-the-products-then-squeeze`, `element-of-lcm-order.proof-element-of-largest-order`.
- False statements added: `false-order-lcm-forces-trivial-intersection`, `false-factorisation-without-coprimality`, `false-factorisation-unique-without-commuting`.
- `assumes` differs from the blueprint: `powers-of-a-power` is not used; several units of earlier lessons are added.
- Themes only partly covered: the torsion of GL_2(Z) is not treated; Q/Z appears only as the rationals modulo 1.
- The blueprint says `hard: false`; the lesson was written with the care asked of a hard one.

## Overlaps and ids

- `grp.abelian.element-of-lcm-order`, `grp.abelian.exponent-of-a-group` and `grp.abelian.maximal-order-and-exponent` state nearly the same things; the `grp.foundations` ids are kept and linked with `equivalent-to`.
- Wanted but not citable, said in words: a unit for the Prüfer group in the zoo, one for the torsion-free group of the glide-reflection example, and one for "disjoint cycles commute".
- `tech.argue-one-prime-at-a-time` is tagged where one element is split into its p-parts, which is narrower than the registry's wording.
