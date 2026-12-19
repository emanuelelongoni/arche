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
