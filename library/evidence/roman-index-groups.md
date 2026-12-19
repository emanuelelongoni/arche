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
basis and both halves of the argument are ours.

* [The claim that ℤ can be cancelled](../atoms/products/grp.products.false-infinite-cyclic-is-cancellable.yaml)
* [The witness, with both halves](../atoms/products/grp.products.false-infinite-cyclic-is-cancellable.witness.yaml)

A short script multiplied out the map of the witness and its inverse on a
range of elements. That is a check of the formulas, not a proof.

## Orders of products of several commuting elements

Ticket #400, units `RG.t2.28.lcm` and `RG.t2.28.converse`. The library had
both facts for two factors. The atoms state them for any finite number, with
the hypothesis, left out in the book, that the orders are finite.

* [The order divides the least common multiple](../atoms/foundations/grp.foundations.order-of-several-commuting-product.yaml), with its [proof](../atoms/foundations/grp.foundations.order-of-several-commuting-product.proof-raise-to-the-common-multiple.yaml)
* [If the order is the product of the orders, these are coprime in pairs](../atoms/foundations/grp.foundations.product-order-forces-pairwise-coprime.yaml), with its [proof](../atoms/foundations/grp.foundations.product-order-forces-pairwise-coprime.proof-a-smaller-common-multiple.yaml)

A script tested both statements on 6,400 random lists of one to four residues
modulo 12, 30, 36 and 60.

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

A script listed all even permutations for n from 2 to 7. It found
k-transitivity exactly for k ≤ n − 2, and every set of n − 2 points among the
images of one of them.
