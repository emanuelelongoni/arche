# Group theory written to close gaps in the index of Roman

The [index of Roman's *Group Theory*](../index/RG/README.md) lists places in
the book whose mathematics the library held only in part, or not at all. The
atoms below close some of them. They are Archē's own work for the tickets
named here, in our own words and with our own arguments. Each atom gives this
page as its source.

## ℤ cannot be cancelled

Ticket #396, unit `RG.n9.infinite-cyclic-not-cancellable`. The book says in
one sentence that infinite cyclic groups cannot be cancelled, and gives no
example. The two groups come from the gap recorded in the index. The change of
basis and both halves of the argument are not from the book.

* [The claim that ℤ can be cancelled](../atoms/products/grp.products.false-infinite-cyclic-is-cancellable.yaml)
* [The witness, with both halves](../atoms/products/grp.products.false-infinite-cyclic-is-cancellable.witness.yaml)

## Orders of products of several commuting elements

Ticket #400, units `RG.t2.28.lcm` and `RG.t2.28.converse`. The library had
both facts for two factors. The atoms state them for any finite number, with
the hypothesis, left out in the book, that the orders are finite.

* [The order divides the least common multiple](../atoms/foundations/grp.foundations.order-of-several-commuting-product.yaml), with its [proof](../atoms/foundations/grp.foundations.order-of-several-commuting-product.proof-raise-to-the-common-multiple.yaml)
* [If the order is the product of the orders, these are coprime in pairs](../atoms/foundations/grp.foundations.product-order-forces-pairwise-coprime.yaml), with its [proof](../atoms/foundations/grp.foundations.product-order-forces-pairwise-coprime.proof-a-smaller-common-multiple.yaml)

## Alternating groups and finitary permutations

Ticket #397, units `RG.x11.17`, `RG.x11.24` and `RG.x11.18.a`. Each unit is an
exercise, so a problem sets it in full.

* [How transitive the alternating group is](../atoms/permutations/grp.permutations.alternating-exact-transitivity.yaml), its [proof](../atoms/permutations/grp.permutations.alternating-exact-transitivity.proof-swap-the-two-targets-left-over.yaml), and the [problem](../atoms/permutations/x.grp.permutations.alternating-transitivity.yaml) for exercise 17
* [Sets of n − 2 points](../atoms/permutations/grp.permutations.alternating-moves-large-subsets.yaml), the [proof](../atoms/permutations/grp.permutations.alternating-moves-large-subsets.proof-list-the-points.yaml), and the [problem](../atoms/permutations/x.grp.permutations.alternating-on-large-subsets.yaml) for exercise 24
* [The finitary groups inside the symmetric group](../atoms/permutations/grp.permutations.finitary-groups-in-the-symmetric-group.yaml), the [proof](../atoms/permutations/grp.permutations.finitary-groups-in-the-symmetric-group.proof-relabel-then-shift-a-sequence.yaml), and the [problem](../atoms/permutations/x.grp.permutations.finitary-groups-compared.yaml) for exercise 18(a)

The printed answer to exercise 17 multiplies transpositions that match the
two lists point by point. This fails when the lists overlap. Our proof chooses
one permutation that carries the whole list, and corrects its parity with the
two targets that are left over.

## Three facts about normality

Ticket #398, units `RG.x8.31`, `RG.x8.37` and `RG.n13.self-normalising`. The
first two are exercises, so a problem sets each in full.

* [A subgroup of prime index with one more two-sided coset is normal](../atoms/cosets/grp.cosets.prime-index-one-two-sided-coset.yaml), its [proof](../atoms/cosets/grp.cosets.prime-index-one-two-sided-coset.proof-enlarge-to-the-normaliser.yaml), and the [problem](../atoms/cosets/x.grp.cosets.prime-index-one-two-sided-coset.yaml) for exercise 31
* [The subgroups of finite index meet in a normal subgroup](../atoms/cosets/grp.cosets.finite-index-intersection-normal.yaml), its [proof](../atoms/cosets/grp.cosets.finite-index-intersection-normal.proof-conjugation-permutes-the-family.yaml), and the [problem](../atoms/cosets/x.grp.cosets.finite-index-intersection-normal.yaml) for exercise 37
* [Self-normalising subgroups](../atoms/cosets/grp.cosets.self-normalising.yaml), with [an example and a non-example](../atoms/cosets/grp.cosets.eg-transposition-self-normalising-or-not.yaml)

The printed answer to exercise 37 uses that a conjugate of the intersection
has finite index. That can fail. Our proof conjugates the members of the
family instead.

## Full actions and actions of infinite groups

Ticket #399, units `RG.n12.full`, `RG.t12.5`, `RG.x12.3.b` and `RG.x12.17`.

* [Full and fully faithful actions](../atoms/actions/grp.actions.full-action.yaml)
* [The fixed-point congruence for any p-group](../atoms/actions/grp.actions.p-group-fixed-point-congruence.yaml), its [proof](../atoms/actions/grp.actions.p-group-fixed-point-congruence.proof-pass-to-the-quotient-by-the-kernel.yaml), and the [problem](../atoms/actions/x.grp.actions.p-group-fixed-point-congruence.yaml) for exercise 3(b)
* [The Frattini argument for a finite normal subgroup](../atoms/sylow/grp.sylow.frattini-finite-normal-subgroup.yaml), its [proof](../atoms/sylow/grp.sylow.frattini-finite-normal-subgroup.proof-correct-by-an-element-of-the-normal-subgroup.yaml), and the [problem](../atoms/sylow/x.grp.sylow.frattini-finite-normal-subgroup.yaml) for exercise 17

## Diffie–Hellman key agreement

Ticket #402, unit `RG.n4.diffie-hellman`. No statement about security is
proved. Each is worded as an assumption or as quoted background.

* [The key agreement](../atoms/foundations/grp.foundations.diffie-hellman.yaml), with [an example modulo 29](../atoms/foundations/grp.foundations.eg-diffie-hellman-mod-29.yaml)
* [Both parties find the same key](../atoms/foundations/grp.foundations.diffie-hellman-keys-agree.yaml), with its [proof](../atoms/foundations/grp.foundations.diffie-hellman-keys-agree.proof-multiply-the-exponents.yaml)
* [What the security assumes](../atoms/foundations/grp.foundations.diffie-hellman-assumption.yaml)
