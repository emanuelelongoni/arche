# Building categories and diagrams: gaps in the index of Smith

The index of Peter Smith's *Introducing Category Theory* (third edition 3.4a,
edition code `S`) lists places in the book whose mathematics the library held
only in part, or not at all. The atoms below close some of them. They are
Archē's own work for the tickets named here, in our own words. Each atom gives
this page as its source. Pages are PDF pages. The printed number is 18 lower.

## Monoids as categories with one object

Ticket #481, units `S.c1`, `S.c3.1`, `S.c3.2`, `S.n5.1.composition-is-data`,
`S.n5.4.one`, `S.n5.4.other-order`, `S.n9.5.group-as-category` and
`S.n9.1.nat-int`.

* [Monoids form a category](../atoms/cat-group/cat.group.monoids.yaml), with its [proof](../atoms/cat-group/cat.group.monoids.proof.yaml), for C1 on page 60
* [Monoids and categories with one object](../atoms/cat-group/cat.group.monoid.yaml), with its [proof](../atoms/cat-group/cat.group.monoid.proof.yaml), for C3, the remark after it and footnote 7 on page 61. The book asks the reader to check the axioms, so a [problem](../atoms/cat-group/x.cat.group.one-object.yaml) sets this
* [Groups and invertible arrows](../atoms/cat-group/cat.group.invertible.yaml), with its [proof](../atoms/cat-group/cat.group.invertible.proof.yaml), for page 98
* [Composition is part of the data](../atoms/cat-group/cat.group.composition-is-data.yaml), with a [witness](../atoms/cat-group/cat.group.composition-is-data.witness.yaml), for remark (ii) on page 57
* [The category with one arrow](../atoms/cat-group/cat.group.one-arrow.yaml), with its [proof](../atoms/cat-group/cat.group.one-arrow.proof.yaml), for C5 on page 62
* [The natural numbers in the integers](../atoms/cat-group/cat.group.nat-int.yaml), with its [proof](../atoms/cat-group/cat.group.nat-int.proof.yaml), for page 93

The book asserts the converse of C3 without an argument, and it names no
example for the remark on page 57. The round trips, the two multiplication
tables and the uniqueness of the functor are ours. For the natural numbers the
book treats −1 first and then goes down step by step. We use the same
cancellation for every −n at once, so no induction is needed.
