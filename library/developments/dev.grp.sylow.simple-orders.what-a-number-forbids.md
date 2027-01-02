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
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.normal-iff-unique, capability: apply}
  - {atom: grp.sylow.elements-of-order-p, capability: read}
  - {atom: grp.homs.kernel-normal, capability: apply}
  - {atom: grp.pgroups.centre-nontrivial, capability: state}
  - {atom: grp.permutations.sign, capability: apply}
mathematics: dev.grp.sylow.simple-orders.what-a-number-forbids/mathematics.yaml
---

Take a group with twenty elements. Its Sylow $5$-subgroups are $1$ modulo $5$ in number, and their number divides $4$. So there is one, and it is normal. Every group with twenty elements has a normal subgroup with five.

Nobody told us which group it was. The number $20$ was enough. A group is called *simple* when it has no normal subgroups except itself and $\lbrace e \rbrace$, and is not trivial. So no group with twenty elements is simple, and one can know this without having seen any of them.

:::write guess short | A guess
How many numbers behave like this? Do you think that one can exclude every order below one hundred, except the primes, by looking only at the number? What could go wrong?
:::

Try some.

::live counts n=20

A prime number never forbids: the group $C_p$ is simple, and it is the only group of its order. A higher power of a prime always does. The centre of such a group is not trivial. Either it is smaller than the group, and then it is a normal subgroup of the kind we want, or the group is abelian, and then all its subgroups are normal and there are some besides the two trivial ones.

For the numbers that are left, below $60$, the counts usually settle the matter as they did for $20$: [for some prime only $1$ is allowed][^largest]. There are [six exceptions][^below],

$$12, \quad 24, \quad 30, \quad 36, \quad 48, \quad 56 .$$

[^below]: ![below-sixty]
  The numbers from $2$ to $60$. The larger dots are the primes. The small dots are orders that a power of a prime or a single Sylow number excludes. The numbers that are written out need more. The number $60$ has a ring, and we shall see why.

[^largest]: The largest prime is the one to try first. If $p$ is larger than what is left of the number when its powers of $p$ are taken out, then no divisor except $1$ can be $1$ modulo $p$.

One can go through the numbers with the tool above. For each of these six, the two conditions leave a second number at every prime that divides the order. We shall have to use the Sylow subgroups, and not only their number.

## Too few to move

Suppose that a group with $12$ elements is simple. Let $n_p$ be the number of its Sylow $p$-subgroups. For the prime $2$ the allowed numbers are $1$ and $3$, and $1$ is excluded, because the one subgroup would be normal. So there are three Sylow $2$-subgroups. What can a group of twelve do with three things?

It moves them, by conjugation, and that is a homomorphism from $G$ to the permutations of three things. There are only six of those. So [two different elements $g$ and $h$ of $G$ make the same move][^kernel], and then $g^{-1}h$ makes no move at all, and it is not $e$. Those that make no move form a normal subgroup. It is not all of $G$, since any one of the three can be carried to any other. So $G$ is not simple.

[^kernel]: ![kernel]
  Above, twelve elements, and below, six moves. This is one possible case. Whatever the homomorphism is, something besides $e$ goes to the identity, the dark point below.

:::atom grp.sylow.sylow-count-factorial | A few Sylow subgroups
Suppose that a finite group $G$ has $k$ Sylow $p$-subgroups, with $k > 1$. Then conjugation gives a homomorphism from $G$ to $S_k$ that is not trivial. If $|G|$ does not divide $k!$, its kernel is a normal subgroup different from $G$ and from $\lbrace e \rbrace$, so $G$ is not simple.
:::

The same three things dispose of $24$ and $48$, for which $n_2$ can only be $1$ or $3$. For $36$ take the prime $3$: the number is $1$ or $4$, and $S_4$ has only $24$ elements.

::drills few

## Too many to fit

For $30$ this does not work. Besides $1$, the allowed numbers are $6$ for the prime $5$, $10$ for the prime $3$, and $3$, $5$ and $15$ for the prime $2$. For the prime $2$ the number $3$ is too few, since $30$ does not divide $3!$. But $30$ divides $5!$, and so also the factorials of $6$, $10$ and $15$. So for each prime some number remains, and there is no contradiction. But now the subgroups are many, and they have elements.

Suppose that a group with $30$ elements is simple. Two different subgroups of order $5$ have only $e$ in common, so six of them hold $6 \cdot 4 = 24$ elements of order $5$. In the same way the ten subgroups of order $3$ hold $20$ elements of order $3$. That makes $44$. There are $30$.

:::pause
Try $56 = 8 \cdot 7$. If $n_7$ is not $1$, what is it, and how many elements are left when the elements of order $7$ are taken away? What are they?
+++
The number $n_7$ divides $8$ and is $1$ modulo $7$, so it is $8$. The eight subgroups hold $8 \cdot 6 = 48$ elements of order $7$, and eight elements are left. A Sylow $2$-subgroup has eight elements, and none of them has order $7$. So it consists of [exactly the eight that are left][^room]. There is no room for a second one, so it is normal.
:::

[^room]: ![room]
  The $48$ elements of order $7$, in eight rows. The column at the left is all that a Sylow $2$-subgroup can use.

So for $56$ we do not learn which prime has only one Sylow subgroup, but we learn that one of them has.

::drills many

## Count only what you have

It is tempting to do such counts for every prime. Suppose there are $n_p$ Sylow subgroups with $p^a$ elements each. Do they hold $n_p(p^a - 1)$ elements besides $e$?

In $S_4$ there are three Sylow $2$-subgroups with eight elements each, and the formula gives $21$. But $S_4$ has eight elements of order $3$, and $e$, so only $15$ others. The three subgroups [overlap][^overlap]: each contains the same four elements

$$e, \quad (1\,2)(3\,4), \quad (1\,3)(2\,4), \quad (1\,4)(2\,3) .$$

Two of them [cannot have more in common](/atom/grp.sylow.false-sylow-subgroups-meet-trivially.witness): the order of what they share divides $8$, and if it were $8$, they would be equal.

[^overlap]: ![overlap]
  Three subgroups of eight, with four elements in common: $4 + 3 \cdot 4 = 16$ elements in all.

Two different subgroups of prime order cannot do this, because a subgroup of prime order is generated by any of its elements other than $e$. That is what we used for $30$, and for the prime $7$ in $56$. There the prime divides the order only once. When it divides the order more than once, the Sylow subgroups may share something, and then the formula counts the shared elements several times.

Notice that in $56$ we never counted the elements of the Sylow $2$-subgroups. We counted the places that were left for them.

::drills overlap

::live grp-sylow/own-sylows show=overlap

## Two sharper tests

We let a simple group move $k$ things and used that there are only $k!$ permutations. One can save a factor $2$.

:::pause
Let $G$ be simple and not abelian, and suppose that it acts on $k$ things, and that some element moves one of them. Can some elements of $G$ make even permutations and others odd ones?
+++
No. The elements that make even permutations would form a subgroup of index $2$. A subgroup of index $2$ is normal. It would not be $\lbrace e \rbrace$, since then $G$ would have two elements and be abelian. So all elements make even permutations.
:::

A group moves its Sylow $p$-subgroups by conjugation, and the $k$ cosets of a subgroup by multiplication. If $k > 1$, not everything stays in place. The elements that move nothing form a normal subgroup, and it is not $G$. So in a simple group only $e$ moves nothing, and different elements give different permutations.

:::atom grp.sylow.simple-embeds-in-alternating | Only even permutations
Let $G$ be a finite simple group that is not abelian. If $G$ has $k > 1$ Sylow $p$-subgroups, or a subgroup of index $k > 1$, then $G$ is isomorphic to a subgroup of $A_k$. So $|G|$ divides $\frac{k!}{2}$.
:::

The same idea works with a set that every group has: the group itself. Let $G$ have $2u$ elements, where $u$ is odd and greater than $1$. By Cauchy's theorem there is an element $t$ of order $2$. Multiply all elements of $G$ by $t$ from the left. No element stays where it is, and they [change places in pairs][^swaps]. There are $u$ pairs, so this permutation is odd. So some elements of $G$ make [odd permutations][^elsewhere]. The others form a normal subgroup of index $2$, and $G$ is not simple.

[^elsewhere]: The sign is the determinant of the map $x \mapsto tx$, written as a matrix with one row and one column for each element of $G$. For numbers instead of group elements the determinant of $x \mapsto \alpha x$ is [the norm](/read/dev.nt.whole.norm.what-ordinary-integers-know).

[^swaps]: ![swaps]
  A group with ten elements, multiplied by an element of order $2$. There are five exchanges, and five is odd.

:::atom grp.sylow.twice-odd-order | Twice an odd number
A group whose order is twice an odd number has a subgroup of index $2$, and it is normal. If the order is greater than $2$, the group is not simple.
:::

So $30$ falls once more, and with it $42$, $66$, $70$, $78$ and infinitely many others. The count of elements for $30$ used the elements of order $3$ and $5$. This argument does not need them, and it works for all these numbers at once.

::proofs two-proofs

::drills sharper

## Sixty

We now have all that is needed.

:::atom grp.sylow.no-simple-below-60 | No simple group below sixty
A simple group with fewer than $60$ elements has prime order, so it is cyclic.
:::

::drills sixty

What happens at $60$? Suppose a group with $60$ elements is simple. For the prime $5$ there must be six Sylow subgroups. For the prime $3$ the numbers $4$ and $10$ are allowed, and $4$ is too few, since $S_4$ has only $24$ elements. So there are ten. For the prime $2$ the number $3$ is too few, and there may be $5$ or $15$. Nothing is too few any more. And nothing is too many: the elements of order $5$ and $3$ are $24 + 20 = 44$, and there is room for them.

So every argument we have is silent. Is there a simple group with $60$ elements, then? We do not know. A silent argument is not evidence. It says that this road does not lead to a contradiction, and nothing about whether there is a group at its end. The number $30$ shows the danger: the argument with few subgroups left some number for each of the three primes there as well, and yet the count of elements excluded it.

:::pause
Then how could one ever show that there is a simple group with $60$ elements?
+++
By showing one. The even permutations of five things form the group $A_5$, with $60$ elements. A normal subgroup of any group contains with an element all its conjugates, so it is made of whole conjugacy classes. Those of $A_5$ have

$$1, \quad 12, \quad 12, \quad 15, \quad 20$$

elements. The order of a normal subgroup is a sum of some of these numbers with the $1$ among them, and it divides $60$. Apart from $1$ alone and all five together, no such sum does. So [$A_5$ is simple][^simple].
:::

[^simple]: See [[grp.permutations.a5-simple]], where there are other proofs.

That is how it stands between a number and a group. The number can say no. When it says nothing, somebody has to find a group or a better argument. Here somebody found a group.

## Beyond sixty

The tests can be put in order, the cheapest first. Let $n$ be the order of a finite simple group that is not abelian.

1. $n$ is not a power of a prime.
2. $n$ is not twice an odd number.
3. For each prime $p$ that divides $n$, some number greater than $1$ is allowed for the Sylow $p$-subgroups.
4. For each such $p$, $n$ divides $\frac{k!}{2}$ for one of these allowed numbers $k > 1$.

If one runs them for all numbers from $2$ to $200$, eight are left: $56$, $60$, $105$, $120$, $132$, $144$, $168$ and $180$. We have excluded $56$ by counting elements, which is not among the four tests. For $60$ there is a simple group. The other six need work of their own. One of them, $168$, is the order of [a simple group too](/atom/grp.linear.orders-of-simple-psl): the group $PSL_2(\mathbb{F}_7)$, made from the matrices of size $2$ over the field with seven elements.

::live grp-sylow/forbid

:::recall guess
Where did you expect the method to stop, and why? Apart from the primes, the first number at which all our arguments are silent is $60$. Was it the arguments that failed, or was there nothing to prove?
:::

## What to take with you

- A simple group with fewer than $60$ elements has prime order.
- To exclude a simple group, try the largest prime first. If only $1$ is allowed, the Sylow subgroup is normal, and unless it is the whole group there is nothing more to do.
- If the Sylow subgroups are few, let the group move them. It may have more elements than there are moves. If it is simple and not abelian, only the even moves count.
- If they are many, count what they hold. But count in this way only for primes that divide the order once. For another prime, count the room that is left.
- When no argument gives a contradiction, you have learned about the arguments. To know that something exists, look for it.

:::write whole-proof proof | Order 36, from memory
Prove that no group with $36$ elements is simple.
+++ hint
Which numbers of subgroups of order $9$ are allowed? What can the group do with them?
+++
The number of Sylow $3$-subgroups divides $4$ and is $1$ modulo $3$. So it is $1$ or $4$.

If it is $1$, the one subgroup of order $9$ is normal, and it is neither $\lbrace e \rbrace$ nor the whole group.

If it is $4$, the group permutes the four subgroups by conjugation. This is a homomorphism to $S_4$, which has $24$ elements. As $36 > 24$, two elements have the same image, and so the kernel is not $\lbrace e \rbrace$. The kernel is not the whole group either, because any one of the four can be carried to any other. So it is a normal subgroup that a simple group does not have.
:::

## Problems

In the last one, the argument proves too much. Something in it must be wrong.

::problem x.grp.sylow.no-simple-below-60.01

::problem x.grp.sylow.no-simple-below-60.08

::problem x.grp.sylow.no-simple-below-60.09

::problem x.grp.sylow.no-simple-below-60.07
