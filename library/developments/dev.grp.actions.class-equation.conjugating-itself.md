---
id: dev.grp.actions.class-equation.conjugating-itself
title: What does a group learn by conjugating itself?
status: draft
commission: the entry "classes" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", the spine)
checks: dev.grp.actions.class-equation.conjugating-itself/checks/
purpose: >-
  Let a group act on its own elements by conjugation. The orbits are the conjugacy classes, and the sum
  of their sizes is the class equation. The sizes alone show that A_4 has no subgroup of order 6 and
  that A_5 is simple. When the order is a power of a prime, they show that some element other than the
  identity commutes with everything.
assumes:
  - {atom: grp.actions.orbit-equation, capability: apply}
  - {atom: grp.actions.fixed-point-exists, capability: apply}
  - {atom: grp.actions.conjugation-action, capability: read}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: read}
---

Two people look at the same triangle, and each has numbered its corners. The first describes a turn as $(1\,2\,3)$. For the second, who has the numbers $1$ and $2$ the other way round, the same turn is $(2\,1\,3)$. They mean the same motion, and [each can translate what the other says][^translate]: if $g$ changes the first numbering into the second, then what the first calls $x$ is called $gxg^{-1}$ by the second.

So conjugating by $g$ means saying the same thing in a different numbering. An element and its conjugates are the same kind of motion, seen from different places.

[^translate]: ![translate]
  Go back by $g^{-1}$ to the old names, do $x$ there, and return by $g$. If $x$ sends $i$ to $j$, then $gxg^{-1}$ sends $g(i)$ to $g(j)$.

::check check-01

Collect the elements of $S_3$ by kind. The identity is alone. The three swaps are one kind, and the two turns another. So

$$6 = 1 + 3 + 2 .$$

For the [eight symmetries of a square][^square] we may conjugate only by symmetries of the square. The quarter turns to the left and to the right go together. The half turn stays alone, since it looks the same from every corner. And there are two kinds of reflection. One can carry a diagonal to the other diagonal, but no symmetry carries a diagonal to a line through the middles of two sides. So

$$8 = 1 + 1 + 2 + 2 + 2 .$$

[^square]: ![square]
  The four mirrors of a square. The two diagonals are one kind, and the other two another.

## The class equation

A group $G$ acts on its own elements by $g \cdot x = gxg^{-1}$, and we have been listing the orbits. They are the *conjugacy classes*. The three words that go with an action all have a meaning here that interests us.

- The orbit of $x$ consists of its conjugates.
- The stabiliser of $x$ consists of the $g$ with $gxg^{-1} = x$, that is, with $gx = xg$. It is the *centraliser* $C_G(x)$: all that commutes with $x$.
- A fixed point is an element that commutes with everything. The fixed points form the *centre* $Z(G)$.

:::atom grp.actions.class-equation | The class equation
Let $G$ be a finite group, and choose one element $a$ from each conjugacy class that has more than one. Then

$$|G| = |Z(G)| + \sum_a \, [G : C_G(a)] .$$
:::

The more an element commutes with, the fewer conjugates it has. In $A_4$ the element $(1\,2\,3)$ commutes only with its own three powers, so it has $12/3 = 4$ conjugates. There are eight elements of its kind in $A_4$, and [they fall into two classes][^split].

[^split]: In $S_4$ they are one class. The permutations that would carry $(1\,2\,3)$ to $(1\,3\,2)$ are all odd, and $A_4$ does not have them.

::check check-02

## What the sizes decide

A subgroup $N$ is normal when conjugation does not lead out of it. In other words, once $N$ contains an element, it contains the whole class.

:::atom grp.actions.normal-subgroup-is-union-of-classes | Whole classes
A subgroup is normal exactly when it is a union of conjugacy classes. Its order is then a sum of class sizes, and one of them is the $1$ of the identity.
:::

This is a strong condition, and one can work with it when nothing but the numbers is known. The classes of $A_4$ have the sizes $1, 3, 4, 4$. Does $A_4$ have a subgroup of order $6$? A subgroup that is half of the group is normal, so it would be a union of classes.

:::pause
Try to write $6$ as a sum of some of the numbers $1, 3, 4, 4$, with the $1$ among them.
+++
What is missing is $5$, and neither $3$ nor $4$, nor any sum of them, is $5$. So there is no such subgroup, although $6$ divides $12$.
:::

:::atom grp.permutations.a4-no-subgroup-of-order-6 | A divisor without a subgroup
The group $A_4$ has $12$ elements and no subgroup of order $6$.
:::

A larger case is just as short. The sixty elements of $A_5$ fall into [classes of sizes][^a5] $1, 12, 12, 15, 20$. Suppose $N$ is a normal subgroup. Its order is $1$ plus a sum of some of the others, and it divides $60$. Go through the sums: $13$, $16$, $21$, $25$, $28$, $33$, $36$, $40$, $45$, $48$. None of them divides $60$, so nothing is left except $1$ and the whole $60$.

[^a5]: The fifteen products of two swaps, the twenty $3$-cycles, and the twenty-four $5$-cycles in two halves: [[grp.permutations.classes-of-a5]].

:::atom grp.permutations.a5-simple | Nothing in between
The only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$.
:::

For $A_4$ the same test lets one number through, $1 + 3 = 4$, and there is indeed a normal subgroup of order $4$. But in general a sum that fits is only a candidate.

::check check-03

## The second one

Return to the square. Its class equation has two ones, the identity and the half turn. Could a group of order $8$ have had only one?

The other classes have sizes that divide $8$, so they are even. Together with a single $1$ they would add up to an odd number. So there must be a second $1$. Nothing in this depends on the square, and very little on the number $8$.

:::atom grp.pgroups.centre-nontrivial | A centre that is not trivial
Let $p$ be a prime, and let $G$ be a group of order $p^n$ with $n \ge 1$. Then $p$ divides the order of the centre $Z(G)$. So at least $p$ elements of $G$ commute with everything.
:::

It is worth seeing what does the work. A group of order $p^n$ acts on a set with $p^n$ points. The number of fixed points is therefore a multiple of $p$, and this alone would allow it to be zero. But we know one fixed point without looking, the identity. So there are at least $p$.

:::pause
A group also acts on its own elements by multiplication, $g \cdot x = gx$. The set and the group are the same as before. What does the congruence give this time?
+++
Nothing. If $g \ne e$, then $gx = x$ never happens, so there are no fixed points, and $0 \equiv p^n$ is true and useless. The choice of the action matters: conjugation has a fixed point that we can name.
:::

The prime matters too. In $S_3$ the class sizes are $1, 2, 3$, and the $2$ and the $3$ have no common factor, so there is room for a single $1$. The centre of $S_3$ is trivial. Finiteness matters as well: there are infinite groups in which every element has order a power of $p$ and [only the identity is central][^infinite].

[^infinite]: One is described in [[grp.pgroups.false-infinite-p-group-has-centre]].

Now we know that a group of order $8$ has at least two ones in its class equation. That excludes a good deal.

::check check-04

## The same count in a normal subgroup

The argument used $G$ twice, as the group that acts and as the set. Only the first has to be the whole group. Let $N$ be a normal subgroup of $G$, not trivial. Then $G$ acts on $N$ by conjugation, the size of $N$ is a multiple of $p$, and the identity is again fixed.

:::atom grp.pgroups.normal-meets-centre | A normal subgroup meets the centre
Let $G$ be a group of order $p^n$, and let $N$ be a normal subgroup other than $\lbrace e \rbrace$. Then $p$ divides the order of $N \cap Z(G)$. So $N$ contains an element other than $e$ that commutes with all of $G$.
:::

::check check-05

## No room

The centre has at least $p$ elements. In a group of order $p^2$ that is already a good part of the whole, and it leads to a surprise.

Suppose $x$ is not in the centre. Its centraliser contains the centre, and it contains $x$ as well, so it is larger than the centre. And it is not all of $G$, because $x$ is not central. So [the order of $C_G(x)$ lies strictly between][^between] a multiple of $p$ and $p^2$, and it divides $p^2$. There is no such number.

[^between]: ![between]
  The centre has at least $p$ elements, and a centraliser would have to fit between it and the group. But $p^2$ has no divisor there.

:::atom grp.pgroups.order-p-squared | Order $p^2$
Every group of order $p^2$, where $p$ is a prime, is abelian.
:::

At $p^3$ there is room, and the symmetries of the square use it: $8 = 2^3$, the centre has order $2$, and the centralisers in between have order $4$.

## What to take with you

- To conjugate is to change the names. A conjugacy class holds the elements of one kind.
- The class of $x$ is as large as the index of what commutes with $x$.
- To look for normal subgroups, add up class sizes: include the $1$, and ask whether the sum divides the order.
- In a group of order $p^n$ with $n \ge 1$ the count of central elements is a multiple of $p$, and the identity makes sure that it is not zero.

## Problems

The third needs no finiteness. The last takes the idea of the centre one step further.

::problem x.grp.actions.class-equation.01

::problem x.grp.actions.class-equation.14

::problem x.grp.actions.class-equation.09

::problem x.grp.pgroups.centre.09
