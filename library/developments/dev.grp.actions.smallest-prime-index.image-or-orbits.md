---
id: dev.grp.actions.smallest-prime-index.image-or-orbits
title: Why is a subgroup of smallest prime index normal?
status: draft
commission: smallest-prime in docs/proposals/levels/designs/index.yaml
checks: dev.grp.actions.smallest-prime-index.image-or-orbits/checks/
purpose: >-
  For a reader who knows that index two forces normality and has bounded the core of a subgroup by its index: what the
  smallest prime dividing the order has in common with two, proved once by the orbits of the subgroup on its own cosets
  and once by the size of its core, and what each proof shows.
assumes:
  - {atom: grp.actions.left-coset-action-transitive, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.coset-stabiliser-core-factorial-index, capability: apply}
  - {atom: grp.cosets.core, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.permutations.a4-no-subgroup-of-order-6, capability: state}
---

A subgroup of index two is always normal. A subgroup of index three need not be.

::check check-01

And yet, in a group of order $15$ every subgroup of index three is normal, and the same is true in a group of order $45$. What is different there?

## Where can the other cosets go?

Let $H$ be a subgroup of $G$, and let only the elements of $H$ move the left cosets of $H$. The coset $H$ stays where it is. What do the others do?

:::pause
Suppose that $H$ moves none of them: $haH = aH$ for every $h$ in $H$ and every $a$ in $G$. What does this say about $H$?
+++
The equation $haH = aH$ says that $a^{-1}ha$ lies in $H$. If this holds for all $h$ and $a$, then $H$ is normal. And one can read it backwards.
:::

:::atom grp.actions.normality-on-the-coset-space | Normality, seen on the cosets
A subgroup $H$ of $G$ is normal exactly when every element of $H$ leaves every left coset of $H$ in its place.
:::

Now look at index two again. There is $H$, which stays, and one other coset. It has nowhere to go. So $H$ is normal.

At index three two cosets are left, and they might be exchanged.

::check check-05

In $S_3$ [they are exchanged][^orbits]. The two cosets form an orbit of $H$. But the size of an orbit divides the order of the group that acts. Here $H$ acts, and it has two elements. If $H$ had an odd number of elements, there could be no orbit of two.

[^orbits]: ![orbits]
  The cosets of a subgroup $H$ of order two, and what $H$ does with them: above in $S_3$, below in the group $D_5$ of the symmetries of a pentagon.

This is what is different in a group of order $15$ or $45$. The subgroup of index three has $5$ or $15$ elements. The two cosets cannot be exchanged, and so $H$ is normal.

:::pause
Do the same for other primes. Let $H$ have index $p$ in a finite group $G$. Which orbits of $H$ on the other $p - 1$ cosets are possible? What has to be true of $|G|$, so that all of them are single cosets?
+++
An orbit has at most $p - 1$ cosets, and their number divides $|H|$, and so $|G|$. Suppose that an orbit has more than one coset. Then a prime $q$ divides its size. So $q$ is smaller than $p$ and divides $|G|$.

If no prime smaller than $p$ divides $|G|$, this cannot happen.
:::

:::atom grp.actions.smallest-prime-index | The smallest prime index
Let $G$ be a finite group with more than one element, and let $p$ be the smallest prime that divides $|G|$. Then every subgroup of index $p$ is normal in $G$.
:::

So $2$ has no special power. If it divides the order of the group, it is the smallest prime that does.

::check check-03

## The same theorem from the core

There is another way to measure how much $H$ moves its cosets. Let $N$ be the core of $H$. It consists of the elements that move no coset. So $[H : N]$ is the number of different permutations of the cosets that the elements of $H$ produce. And $H$ is normal exactly when there is only one, that is, when $[H : N] = 1$.

We know that $[H : N]$ divides $(p - 1)!$, because $H$ permutes only the $p - 1$ other cosets.

::check check-04

:::atom grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points.comparison | Two measurements
Both proofs let $H$ move its own cosets, and both end with a number greater than $1$ that divides $|G|$ and has a prime factor smaller than $p$.

In the first proof this number is the size of an orbit. We needed only to count the cosets that are left. And we saw what normality means for the action.

In the second proof it is the order of a group of permutations. This needs more preparation. But it also says something when the number does not come out as $1$: for any subgroup of finite index $n$, finite or not, $[H : N]$ divides $(n - 1)!$.
:::

:::atom grp.actions.prime-index-quotient | How many permutations?
Let $H$ have prime index $p$ in any group $G$, and let $N$ be its core. Then $[G : N]$ is $p$ times a divisor of $(p - 1)!$. It is $p$ exactly when $H$ is normal.
:::

## Did we need a prime?

Go through the first proof again. The index was used as a number of cosets, and never as a prime. And what the orbit sizes divide is $|H|$.

:::atom grp.actions.small-primes-missing-from-h | An index that is not prime
Let $H$ be a finite subgroup of finite index $n \ge 2$ in $G$. If no prime smaller than $n$ divides $|H|$, then $H$ is normal in $G$.
:::

For example, a subgroup of order $35$ in a group of order $140$ has index $4$. The primes smaller than $4$ are $2$ and $3$, and they do not divide $35$. So it is normal, although $4$ is not a prime.

If some small prime does divide $|H|$, one can still compute the greatest common divisor of $(n - 1)!$ and $|H|$. The number $[H : N]$ divides it.

::check check-09

If the index is a prime, this gives nothing new. But a prime index says something else, and says it in every group.

:::atom grp.cosets.prime-index-maximal | Nothing in between
If $[G : H]$ is a prime, then no subgroup lies strictly between $H$ and $G$.
:::

For if $H \le M \le G$, then $[G : M] \cdot [M : H]$ is the prime $[G : H]$. So one of the factors is $1$.

## Where the proofs break

If a smaller prime divides $|H|$, there may be longer orbits. Then the index can be as good a prime as one likes.

::check check-07

Here $5$ is the largest prime that divides the order, and not the smallest.

What if $G$ is infinite? For index two the theorem is still true. One might hope that index three behaves well too, since there is no order that a smaller prime could divide.

:::atom grp.actions.false-index-three-is-normal-in-an-infinite-group.witness | Index three in an infinite group
Let $G$ consist of the maps $x \mapsto x + k$ and $x \mapsto -x + k$ of the integers, for all integers $k$. They move the three remainders modulo $3$. The maps that keep the remainder $0$ are those for which $3$ divides $k$. They form a subgroup $H$ of index three.

The map $x \mapsto -x$ lies in $H$, and it exchanges the remainders $1$ and $2$. So $H$ is not normal.
:::

The proof breaks at the same place. Two cosets are exchanged. In a finite group the order of $H$ could forbid it. Here $H$ is infinite and forbids nothing.

And the theorem does not promise that there is a subgroup of index $p$.

:::atom grp.actions.false-smallest-prime-index-exists.witness | No subgroup to speak of
The group $A_4$ has $12$ elements. The smallest prime that divides $12$ is $2$, but $A_4$ has no subgroup of index two.
:::

## What to take with you

- To find out whether $H$ is normal, let $H$ move its own cosets, and ask whether anything moves.
- An orbit has two limits: its size divides the order of the group that acts, and it must fit among the points that are there. Together they often leave only size one.
- After a proof, go back and ask of each hypothesis where it was used. The prime was not used as a prime, and so the theorem says more.

## Problems

::problem x.grp.actions.n-factorial.03

::problem x.grp.actions.n-factorial.04

::problem x.grp.actions.n-factorial.06

::problem x.grp.actions.n-factorial.09
