---
id: dev.grp.actions.n-factorial.small-index
title: When does a subgroup of small index force a normal one?
status: draft
commission: small-index in docs/proposals/levels/designs/index.yaml
checks: dev.grp.actions.n-factorial.small-index/checks/
purpose: >-
  For a reader who knows that the action on the cosets of a subgroup forgets its core: how the number of cosets alone
  bounds the core from both sides, when this produces a normal subgroup, and what it leaves undecided.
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

For $H$ has $36 / 9 = 4$ cosets, and the group moves them. Four things can be moved in only $24$ ways. There are $36$ elements, so two of them must move the cosets in the same way.

:::pause
Let $K$ consist of the elements that move no coset. It is a normal subgroup, and it lies in $H$. Which orders can it have?
+++
Its order divides $9$, and it is not $1$. So it is $3$ or $9$.
:::

This normal subgroup has been found without multiplying any two elements. Let us see how far such counting goes. Here is a second case.

::check check-01

## Between $n$ and $n!$

Let $H$ be a subgroup of any group $G$, and let it have $n$ cosets. The elements that move no coset form the core $N$ of $H$, which is the largest normal subgroup of $G$ inside $H$. Two elements move the cosets in the same way exactly when they lie in the same coset of $N$. So $[G : N]$ is the number of different permutations of the cosets that occur.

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

Why may $G$ be infinite, if we used Lagrange's theorem? Because we used it in $S_n$ and not in $G$.

::check check-07

It is enough to know the two orders, and that $H$ is not normal. We do not know which group it is.

## The same count inside $H$

Write $[G : N] = n \cdot [H : N]$ once more. Since it divides $n!$, the number $[H : N]$ divides $(n - 1)!$. This number is the order of a group too: of all permutations of $n - 1$ things. Which things?

:::pause
Let only the elements of $H$ move the cosets of $H$. Is there a coset that none of them moves?
+++
Yes, $H$ itself, since $hH = H$ for every $h$ in $H$. So $H$ permutes [the other $n - 1$ cosets][^others] among themselves.
:::

[^others]: ![others]
  Four cosets. The elements of $H$ leave one in its place and permute the other three.

:::atom grp.actions.coset-stabiliser-core-factorial-index | The step from $H$ to its core
Let $H$ have finite index $n$ in $G$, and let $N$ be its core. Then $[H : N]$ divides $(n - 1)!$.

For $H$ permutes the $n - 1$ cosets other than $H$, and the elements that move none of them are those of $N$.
:::

For $n = 2$ this says that $[H : N]$ divides $1$. So $H$ is its own core. In other words, a subgroup of index two is always normal.

If $H$ is finite, then $[H : N]$ also divides $|H|$. Often the two numbers $(n - 1)!$ and $|H|$ have little in common.

::check check-05

In the third row nothing is left but $1$. So in a group of order $75$ every subgroup of order $25$ is normal.

## A group that does not fit

If the core were $\lbrace e \rbrace$, then $G$ itself would be isomorphic to a subgroup of $S_n$. So one only has to see that $G$ does not fit into $S_n$.

:::atom grp.actions.core-nontrivial-criterion | A normal subgroup from a small index
Let $H$ be a subgroup of finite index $n > 1$ in $G$. In each of these two cases the core of $H$ is a normal subgroup of $G$ other than $\lbrace e \rbrace$ and $G$:

- $G$ is finite, and $|G|$ does not divide $n!$;
- $G$ is infinite.
:::

::check check-06

If $|G|$ divides $n!$, the count says nothing. The core may be $\lbrace e \rbrace$, and it need not be.

A group is called *simple* if it has more than one element and no normal subgroups except $\lbrace e \rbrace$ and itself. For such a group we read the statement in the other direction.

:::atom grp.actions.simple-group-index-bound | Simple groups have no small index
If a simple group $G$ has a subgroup of finite index $n > 1$, then $G$ is finite, isomorphic to a subgroup of $S_n$, and $|G|$ divides $n!$.
:::

:::pause
Let $G$ be a simple group of order $60$. Can it have a subgroup of order $15$? And one of order $20$, or $12$?
+++
A subgroup of order $15$ has index $4$, and $60$ does not divide $24$. A subgroup of order $20$ has index $3$, and $60$ does not divide $6$. So there is neither.

A subgroup of order $12$ has index $5$, and $60$ divides $120$. The count does not exclude it.
:::

## What the count leaves open

The index of the core lies between $n$ and $n!$. It is $n$ exactly when $H$ is normal. Is it $n!$ in all other cases?

For $n = 3$ this is so. The only multiples of $3$ that divide $6$ are $3$ and $6$. But not for $n = 4$.

:::atom grp.actions.false-non-normal-index-n-gives-all-of-sn.witness | Neither normal nor everything
In the group $D_4$ of the eight symmetries of a square let $r$ be a quarter turn and $s$ a reflection, and let $H = \lbrace e, s \rbrace$. Its index is $4$. It is not normal, since $rHr^{-1} = \lbrace e, r^2s \rbrace$. The core is $\lbrace e \rbrace$, and its index is $8$. This is neither $4$ nor $24$.
:::

::check check-08

And not every number that the two conditions allow needs to occur. The permutations of the cosets form a subgroup of $S_n$, and a divisor of $n!$ need not be the order of a subgroup.

:::atom grp.permutations.false-sn-has-subgroups-of-every-order.witness | An order that is missing
The group $S_5$ has $120$ elements, and $40$ divides $120$. But $S_5$ has no subgroup of order $40$.
:::

:::pause
You can prove this by the method of this page. You may use that the [only normal subgroups of $S_5$](/atom/grp.permutations.normal-subgroups-of-sn) have the orders $1$, $60$ and $120$.
+++
A subgroup of order $40$ would have index $3$. So the index of its core would be $3$ or $6$, and the core would have $40$ or $20$ elements. There is no such normal subgroup.
:::

## What to take with you

- If you know a subgroup, let the group move its cosets, and compare the order of the group with $n!$. If the group does not fit, there is a normal subgroup.
- To use Lagrange's theorem, look for the group in which it says something. Here it was not $G$ but $S_n$.
- When a number is squeezed between two conditions, list what they allow. Then ask which of these values really occur.

## Problems

::problem x.grp.actions.n-factorial.01

::problem x.grp.actions.n-factorial.07

::problem x.grp.actions.n-factorial.10

::problem x.grp.actions.n-factorial.11
