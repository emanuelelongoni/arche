---
id: dev.grp.sylow.simple-orders.what-a-number-forbids
title: How can a number forbid a simple group?
status: draft
commission: the entry "forbids" in docs/vision/maps/one-prime.md (inquiry "one prime at a time", the spine)
checks: dev.grp.sylow.simple-orders.what-a-number-forbids/checks/
purpose: >-
  A group with twenty elements is never simple, and only its order was looked at. The reader sees how far
  this goes: most orders below sixty are settled by the Sylow counts alone, and the six that are not are
  settled by letting the group move its Sylow subgroups or by counting elements. At sixty every such
  argument falls silent, and the reader learns what that silence means.
assumes:
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.normal-iff-unique, capability: apply}
  - {atom: grp.sylow.elements-of-order-p, capability: read}
  - {atom: grp.homs.kernel-normal, capability: apply}
  - {atom: grp.pgroups.centre-nontrivial, capability: state}
---

Take a group with twenty elements. Its Sylow $5$-subgroups are $1$ modulo $5$ in number, and their number divides $4$. So there is one, and it is normal. Every group with twenty elements has a normal subgroup with five.

Nobody told us which group it was. The number $20$ was enough. A group is called *simple* when it has no normal subgroups except itself and $\lbrace e \rbrace$, and is not trivial. So no group with twenty elements is simple, and one can know this without having seen any of them.

How many numbers behave like this? Try some.

::live counts n=20

A prime number never forbids: the group $C_p$ is simple, and it is the only group of its order. A higher power of a prime always does, because the centre of such a group is not trivial. A group with other elements than those of its centre has the centre as a normal subgroup, and an abelian group has too many subgroups.

For the numbers that are left, below $60$, the counts usually settle the matter as they did for $20$: [for some prime only $1$ is allowed][^largest]. There are six exceptions,

$$12, \quad 24, \quad 30, \quad 36, \quad 48, \quad 56 .$$

[^largest]: The largest prime is the one to try first. If $p$ is larger than what is left of the number when its powers of $p$ are taken out, then no divisor except $1$ can be $1$ modulo $p$.

For each of these, every prime has a second possibility. We shall have to use the Sylow subgroups, and not only their number.

## Too few to move

Suppose that a group with $12$ elements is simple. For the prime $2$ the allowed numbers are $1$ and $3$, and $1$ is excluded, because the one subgroup would be normal. So there are three Sylow $2$-subgroups. What can a group of twelve do with three things?

It moves them, by conjugation, and that is a homomorphism from $G$ to the permutations of three things. There are only six of those. So [two elements of $G$ make the same move][^kernel], and some element other than $e$ makes no move at all. Those that make no move form a normal subgroup. It is not all of $G$, since any one of the three can be carried to any other. So $G$ is not simple.

[^kernel]: ![kernel]
  Twelve elements and six moves. Whatever the homomorphism is, something besides $e$ falls on the identity.

:::atom grp.sylow.sylow-count-factorial | A few Sylow subgroups
Suppose that a finite group $G$ has $k$ Sylow $p$-subgroups, with $k > 1$. Then conjugation gives a homomorphism from $G$ to $S_k$ that is not trivial. If $|G|$ does not divide $k!$, its kernel is a normal subgroup different from $G$ and from $\lbrace e \rbrace$, so $G$ is not simple.
:::

The same three things dispose of $24$ and $48$, for which $n_2$ can only be $1$ or $3$. For $36$ take the prime $3$: the number is $1$ or $4$, and $S_4$ has only $24$ elements.

::check check-01

## Too many to fit

For $30$ this does not work. The numbers allowed are $6$ for the prime $5$ and $10$ for the prime $3$, and in $S_6$ and $S_{10}$ there is room enough. But now the subgroups are many, and they have elements.

Suppose that a group with $30$ elements is simple. Two different subgroups of order $5$ have only $e$ in common, so six of them hold $6 \cdot 4 = 24$ elements of order $5$. In the same way the ten subgroups of order $3$ hold $20$ elements of order $3$. That makes $44$. There are $30$.

:::pause
Try $56 = 8 \cdot 7$. If $n_7$ is not $1$, what is it, and how many elements are left when the elements of order $7$ are taken away? What are they?
+++
The number $n_7$ divides $8$ and is $1$ modulo $7$, so it is $8$. The eight subgroups hold $8 \cdot 6 = 48$ elements of order $7$, and eight elements are left. A Sylow $2$-subgroup has eight elements, and none of them has order $7$. So it consists of [exactly the eight that are left][^room]. There is no room for a second one, so it is normal.
:::

[^room]: ![room]
  The $48$ elements of order $7$, in eight rows. The column at the left is all that a Sylow $2$-subgroup can use.

So for $56$ we do not learn which prime has only one Sylow subgroup, but we learn that one of them has.

::check check-02

## Count only what you have

It is tempting to do such counts for every prime. Suppose there are $n_p$ Sylow subgroups with $p^a$ elements each. Do they hold $n_p(p^a - 1)$ elements besides $e$?

In $S_4$ there are three Sylow $2$-subgroups with eight elements each, and the formula gives $21$. But $S_4$ has eight elements of order $3$, and $e$, so only $15$ others. The three subgroups [overlap][^overlap]: each contains the same four elements

$$e, \quad (1\,2)(3\,4), \quad (1\,3)(2\,4), \quad (1\,4)(2\,3) .$$

[^overlap]: ![overlap]
  Three subgroups of eight, with four elements in common: $4 + 3 \cdot 4 = 16$ elements in all.

Two different subgroups of prime order cannot do this, because a subgroup of prime order is generated by any of its elements other than $e$. That is what we used for $30$, and for the prime $7$ in $56$. There the prime divides the order only once. When it divides the order twice, the Sylow subgroups may share something, and then the formula counts elements that are not there.

Notice that in $56$ we never counted the elements of the Sylow $2$-subgroups. We counted the places that were left for them.

::check check-03

## Sixty

We now have all that is needed.

:::atom grp.sylow.no-simple-below-60 | No simple group below sixty
A simple group with fewer than $60$ elements has prime order, so it is cyclic.
:::

::check check-04

What happens at $60$? Suppose a group with $60$ elements is simple. For the prime $5$ there must be six Sylow subgroups. For the prime $3$ the numbers $4$ and $10$ are allowed, and $4$ is too few, since $S_4$ has only $24$ elements. So there are ten. For the prime $2$ the number $3$ is too few, and there may be $5$ or $15$. Nothing is too few any more. And nothing is too many: the elements of order $5$ and $3$ are $24 + 20 = 44$, and there is room for them.

So every argument we have is silent. Is there a simple group with $60$ elements, then? We do not know. A silent argument is not evidence. It says that this road does not lead to a contradiction, and nothing about whether there is a group at its end. The number $30$ shows the danger: our first argument was silent there as well, for all three primes, and yet the second one excluded it.

:::pause
Then how could one ever show that there is a simple group with $60$ elements?
+++
By showing one. The even permutations of five things form the group $A_5$, with $60$ elements. A normal subgroup of any group contains with an element all its conjugates, so it is made of whole conjugacy classes. Those of $A_5$ have

$$1, \quad 12, \quad 12, \quad 15, \quad 20$$

elements. A normal subgroup contains the class of $e$ and perhaps some of the others, and its order divides $60$. Try the sums that begin with $1$: they are $13$, $16$, $21$, $25$, $28$, $33$, $36$, $40$, $45$, $48$ and $60$. Of these only $60$ divides $60$. So [$A_5$ is simple][^simple].
:::

[^simple]: See [[grp.permutations.a5-simple]], where there are other proofs.

That is how it stands between a number and a group. The number can say no. When it says nothing, somebody has to find a group, and here somebody did.

## What to take with you

- To exclude a simple group, try the largest prime first. If only $1$ is allowed, the Sylow subgroup is normal, and unless it is the whole group there is nothing more to do.
- If the Sylow subgroups are few, let the group move them. It may have more elements than there are moves.
- If they are many, count what they hold. But count in this way only for primes that divide the order once. For another prime, count the room that is left.
- When no argument gives a contradiction, you have learned about the arguments. To know that something exists, look for it.

## Problems

In the last one, the argument proves too much. Something in it must be wrong.

::problem x.grp.sylow.no-simple-below-60.01

::problem x.grp.sylow.no-simple-below-60.08

::problem x.grp.sylow.no-simple-below-60.09

::problem x.grp.sylow.no-simple-below-60.07
