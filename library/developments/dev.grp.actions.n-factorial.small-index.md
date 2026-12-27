---
id: dev.grp.actions.n-factorial.small-index
title: When does a subgroup of small index force a normal one?
status: draft
commission: small-index in docs/proposals/levels/designs/index.yaml
checks: dev.grp.actions.n-factorial.small-index/checks/
purpose: >-
  For a reader who knows that the action on the cosets of a subgroup forgets its core: how the number of cosets alone
  bounds the core from both sides, when this produces a normal subgroup, and what it leaves undecided.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.actions.kernel-of-left-coset-action, capability: apply}
  - {atom: grp.cosets.core, capability: apply}
  - {atom: grp.actions.quotient-acts-faithfully, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
  - {atom: grp.homs.simple-group, capability: state}
  - {atom: grp.permutations.normal-subgroups-of-sn, capability: state}
---

Suppose that a group of order $36$ has a subgroup $H$ of order $9$. We know nothing else about the group. Yet it must have a normal subgroup that is neither $\lbrace e \rbrace$ nor the whole group.

For $H$ has $36 / 9 = 4$ left cosets, and the group moves them: $g$ carries $xH$ to $gxH$. Four things can be moved in only $24$ ways. There are $36$ elements, so two of them must move the cosets in the same way.

:::pause
Let $N$ consist of the elements that move no coset. It is a normal subgroup, and it lies in $H$. Which orders can it have?
+++
If $g$ and $h$ are different and move the cosets in the same way, then $g^{-1}h$ moves none. So $N$ contains more than $e$. Its order divides $9$ and is not $1$, so it is $3$ or $9$.
:::

We found this normal subgroup without knowing how the elements multiply. Let us see how far such counting goes.

:::write guess short | A guess
What made this work? Say in one or two sentences which numbers were compared. Then guess: would the same work for a subgroup of order $6$ in a group of order $24$? And for a subgroup with four cosets in an infinite group?
:::

::drills too-many-elements

## Between $n$ and $n!$

Let $H$ be a subgroup of any group $G$, and let it have finitely many left cosets, $n$ of them. The elements that move no coset form a subgroup $N$, the *core* of $H$. It is the largest normal subgroup of $G$ inside $H$. Two elements move the cosets in the same way exactly when they lie in the same coset of $N$. So $[G : N]$ is the number of different permutations of the cosets that occur.

[^chain]: ![chain]
  From $G$ down to the core $N$. The index of $H$ is $n$, and that of $N$ divides $n!$.

:::pause
What can you say about $[G : N]$ if you know only $n$? Look for one fact that holds because $N$ lies in $H$, and for one that holds because the cosets are $n$ things.
+++
Go down from $G$ to $H$ and from $H$ to $N$. Indices multiply, so $[G : N] = n \cdot [H : N]$. It is a multiple of $n$.

The permutations that occur form a subgroup of the group of all permutations of $n$ things, which has $n!$ elements. By Lagrange's theorem, $[G : N]$ divides $n!$.
:::

:::atom grp.actions.n-factorial | The index of the core
Let $H$ be a subgroup of finite index $n$ in $G$, and let $N$ be its core. Then $G/N$ is isomorphic to a subgroup of $S_n$. The index $[G : N]$ is a multiple of $n$ and divides $n!$.

The group $G$ may be infinite.
:::

:::aloud
$[G : N]$ | the index of N in G
$n!$ | n factorial
$S_n$ | S n, the symmetric group on n things
:::

Why may $G$ be infinite, if we used Lagrange's theorem? Because we used it in $S_n$, which is always finite.

::drills from-both-sides

## The same count inside $H$

[Go down from $G$ to $N$][^chain] once more, $[G : N] = n \cdot [H : N]$. Since it divides $n!$, the number $[H : N]$ divides $(n - 1)!$. Now $(n - 1)!$ is also the order of a group, that of all permutations of $n - 1$ things. Which things?

:::pause
Let only the elements of $H$ move the cosets of $H$. Is there a coset that none of them moves?
+++
Yes, $H$ itself, since $hH = H$ for every $h$ in $H$. So $H$ permutes [the other $n - 1$ cosets][^others] among themselves.
:::

[^others]: ![others]
  Four cosets. The elements of $H$ leave one in its place and permute the other three.

:::atom grp.actions.coset-stabiliser-core-factorial-index | The step from $H$ to its core
Let $H$ have finite index $n$ in $G$, and let $N$ be its core. Then $[H : N]$ divides $(n - 1)!$.

For $H$ permutes the $n - 1$ cosets other than $H$. The elements of $H$ that move none of them move no coset at all, since they leave $H$ in its place too. So they are those of $N$. So $H/N$ is isomorphic to a subgroup of $S_{n-1}$.
:::

For $n = 2$ this says that $[H : N]$ divides $1$. So $H$ is its own core. In other words, a subgroup of index two is always normal.

If $H$ is finite, then $[H : N]$ also divides $|H|$. Often the two numbers $(n - 1)!$ and $|H|$ have little in common.

Take a subgroup of order $25$ in a group of order $75$. Its index is $3$, so $[H : N]$ divides $2$ and $25$. Nothing is left but $1$. So in a group of order $75$ every subgroup of order $25$ is normal.

::drills inside-h

## A group that does not fit

How can one be sure that the core is more than $\lbrace e \rbrace$? If it were $\lbrace e \rbrace$, then $G$ itself would be isomorphic to a subgroup of $S_n$. We say that $G$ *fits* into $S_n$. So it is enough to see that $G$ does not fit. An infinite group never does. And if $n > 1$, the core is not all of $G$, because it lies in $H$.

:::atom grp.actions.core-nontrivial-criterion | A normal subgroup from a small index
Let $H$ be a subgroup of finite index $n > 1$ in $G$. In each of these two cases the core of $H$ is a normal subgroup of $G$ other than $\lbrace e \rbrace$ and $G$:

- $G$ is finite, and $|G|$ does not divide $n!$;
- $G$ is infinite.
:::

If $|G|$ divides $n!$, this test does not decide whether the core is $\lbrace e \rbrace$.

:::recall guess
For order $24$ and four cosets the count forces nothing, since $24$ divides $4!$. In $S_4$ the six permutations that leave $4$ in its place have the core $\lbrace e \rbrace$. In the infinite group the same argument does work.
:::

A group is called *simple* if it has more than one element and no normal subgroups except $\lbrace e \rbrace$ and itself. In such a group the core of a subgroup other than $G$ can only be $\lbrace e \rbrace$. So the group must fit.

:::atom grp.actions.simple-group-index-bound | How small an index can be in a simple group
If a simple group $G$ has a subgroup of finite index $n > 1$, then $G$ is finite, isomorphic to a subgroup of $S_n$, and $|G|$ divides $n!$.
:::

:::pause
Let $G$ be a simple group of order $60$. Can it have a subgroup of order $15$? And one of order $20$, or $12$?
+++
A subgroup of order $15$ has index $4$, and $60$ does not divide $24$. A subgroup of order $20$ has index $3$, and $60$ does not divide $6$. So there is neither.

A subgroup of order $12$ has index $5$, and $60$ divides $120$. The count does not exclude it, and it occurs: the group $A_5$ is simple of order $60$, and the elements that leave the point $5$ in its place form a subgroup of order $12$.
:::

::drills fit

::live grp-actions/fit

## What the count leaves open

The index of the core lies between $n$ and $n!$. It is $n$ exactly when $H$ is normal. One might think that there is nothing in between:

*"If $H$ has index $n$ and is not normal, then $G/N$ is isomorphic to $S_n$."*

For $n = 3$ this is so. The only multiples of $3$ that divide $6$ are $3$ and $6$. If $H$ is not normal, then $[G : N]$ is $6$, and $G/N$ is isomorphic to $S_3$.

::drills neither-nor

For $n = 4$ [the group of the square][^square] shows what may happen.

:::atom grp.actions.false-non-normal-index-n-gives-all-of-sn.witness | Neither normal nor everything
In the group $D_4$ of the eight symmetries of a square let $r$ be a quarter turn and $s$ a reflection, and let $H = \lbrace e, s \rbrace$. Its index is $4$. It is not normal, since $rsr^{-1} = r^2s$ does not lie in it. The core is $\lbrace e \rbrace$, and its index is $8$. This is neither $4$ nor $24$.
:::

[^square]: ![square]
  Let $s$ be the reflection in the broken line through the corners $1$ and $3$. It exchanges $2$ and $4$. A coset of $\lbrace e, s \rbrace$ consists of the symmetries that carry corner $1$ to a given corner. So there are four cosets, and they are moved like the corners. Of the $24$ permutations of the corners only eight are symmetries.

And not every number that the two conditions allow needs to occur. For $n = 5$ [they allow][^allowed] $40$, which is a multiple of $5$ and divides $120$. But the permutations of the five cosets that occur form a group that is isomorphic to a subgroup of $S_5$.

[^allowed]: ![allowed]
  The sixteen divisors of $120$. The multiples of $5$ among them are dark. The two conditions allow these, but the number $40$, with a ring, never occurs. Nor do $15$ and $30$.

:::atom grp.permutations.false-sn-has-subgroups-of-every-order.witness | An order that is missing
The group $S_5$ has $120$ elements, and $40$ divides $120$. But $S_5$ has no subgroup of order $40$.
:::

:::pause
Prove this by letting $S_5$ move the cosets of such a subgroup. You may use that the [only normal subgroups of $S_5$](/atom/grp.permutations.normal-subgroups-of-sn) have the orders $1$, $60$ and $120$.
+++
A subgroup of order $40$ would have index $3$. So the index of its core would be $3$ or $6$, and the core would have $40$ or $20$ elements. There is no such normal subgroup.
:::

## What to take with you

- If you know a subgroup of finite index $n > 1$, let the group move its cosets, and compare the order of the group with $n!$. If the group does not fit, it has a normal subgroup other than $\lbrace e \rbrace$ and itself.
- To use Lagrange's theorem, look for the group in which it says something. Here it was $S_n$.
- When a number is squeezed between two conditions, list what they allow. Then ask which of these values really occur.

:::write whole-proof proof | A proof from memory
Let $H$ be a subgroup of index $n > 1$ in a finite group $G$, and suppose that $|G|$ does not divide $n!$. Prove that $G$ has a normal subgroup other than $\lbrace e \rbrace$ and $G$.
+++ hint
Let $G$ move the $n$ left cosets of $H$. What do you know about the elements that move none of them?
+++
Each $g$ in $G$ permutes the $n$ left cosets of $H$ by $xH \mapsto gxH$. Sending $g$ to this permutation is a homomorphism from $G$ to the group of permutations of the $n$ cosets. Let $N$ be its kernel. It is a normal subgroup of $G$.

An element $g$ of $N$ leaves the coset $H$ in its place, so $gH = H$ and $g$ lies in $H$. So $N \subseteq H$. Since $n > 1$, $H$ is not $G$, and so $N \neq G$.

By the first isomorphism theorem $G/N$ is isomorphic to a subgroup of a group with $n!$ elements. By Lagrange's theorem $[G : N]$ divides $n!$. If $N$ were $\lbrace e \rbrace$, then $|G|$ would divide $n!$, and it does not. So $N \neq \lbrace e \rbrace$.
:::

## Problems

::problem x.grp.actions.n-factorial.01

::problem x.grp.actions.n-factorial.07

::problem x.grp.actions.n-factorial.10

::problem x.grp.actions.n-factorial.11
