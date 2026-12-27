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
raised: 2026-12-27
mathematics-changed: no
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

A subgroup of index two is always normal. A subgroup of index three need not be. In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$. It has index three, and $(1\,3)H(1\,3)^{-1} = \lbrace e, (2\,3) \rbrace$ is not $H$.

And yet, in a group of order $15$ every subgroup of index three is normal, and the same is true in a group of order $45$. What is different there?

:::write guess short | A guess
Compare the orders $6$, $15$ and $45$, and the orders $2$, $5$ and $15$ of the subgroup of index three. What could decide whether it must be normal? Which index would you try first in a group of order $77$?
:::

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

At index three two other cosets remain. For our $H$ in $S_3$ [they are exchanged][^orbits], as the element $(1\,2)$ carries $(1\,3)H$ to $(2\,3)H$. The two cosets form an orbit of $H$. But the size of an orbit divides the order of the group that acts. Here $H$ acts, and it has two elements. If $H$ had an odd number of elements, there could be no orbit of two.

[^orbits]: ![orbits]
  The three cosets of $H$. Above, $H$ has order two in $S_3$, and its element $(1\,2)$ exchanges two of them. Below, $H$ has order five in a group of order $15$, and no element of $H$ moves any of them.

This is what is different in a group of order $15$ or $45$. The subgroup of index three has $5$ or $15$ elements. The two cosets cannot be exchanged, and so $H$ is normal.

:::pause
Do the same for other primes. Let $H$ have index $p$ in a finite group $G$. Which orbits of $H$ on the other $p - 1$ cosets are possible? Which condition on $|G|$ ensures that all of them are single cosets?
+++
An orbit has at most $p - 1$ cosets, and [their number divides $|H|$][^limits], and so $|G|$. Suppose that an orbit has more than one coset. Then a prime $q$ divides its size. So $q$ is smaller than $p$ and divides $|G|$.

If no prime smaller than $p$ divides $|G|$, this cannot happen.
:::

:::atom grp.actions.smallest-prime-index | The smallest prime index
Let $G$ be a finite group with more than one element, and let $p$ be the smallest prime that divides $|G|$. Then every subgroup of index $p$ is normal in $G$.
:::

[^limits]: ![limits]
  Index $7$, so six cosets are left. Above, $|H| = 55$, below, $|H| = 10$. A dark dot is a size that the two limits allow for an orbit. Whether it occurs is another question.

For finite groups, index two is now one case of a theorem about all primes. If $2$ divides the order, it is the smallest prime that does.

The theorem says nothing about subgroups of other indices. They may be normal, or not.

:::recall guess
Was it the order of $G$, the order of $H$, or the index? You need two of them.
:::

In a group of order $77$ the theorem speaks of index $7$.

::drills two-limits

## The same theorem from the core

There is another way to measure how much $H$ moves its cosets. Let $H$ have index $p$ in $G$, where $p$ is again the smallest prime that divides $|G|$, and let $N$ be the core of $H$. It consists of the elements that move no coset. So $[H : N]$ is the number of different permutations of the cosets that the elements of $H$ produce. And $H$ is normal exactly when there is only one, that is, when $[H : N] = 1$.

We know that $[H : N]$ divides $(p - 1)!$, because $H/N$ is isomorphic to a subgroup of $S_{p-1}$: the elements of $H$ permute only the $p - 1$ other cosets.

:::aloud
$[H : N]$ | the index of N in H
$(p - 1)!$ | p minus one, factorial
:::

::drills two-facts

So $[H : N] = 1$. This proves the theorem a second time.

:::atom grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points.comparison | Two measurements
Both proofs let $H$ move its own cosets. Both show that if $H$ were not normal, there would be a number greater than $1$ that divides $|G|$ and has a prime factor smaller than $p$.

In the first proof this number is the size of an orbit. We needed only to count the cosets that are left.

In the second proof it is the order of a group of permutations. This needs more preparation. But it also says something when the number does not come out as $1$: for any subgroup of finite index $n$, finite or not, $[H : N]$ divides $(n - 1)!$.
:::

With $[G : N] = p \cdot [H : N]$ the second proof also counts the permutations that all of $G$ produces, and here $p$ may be any prime.

:::atom grp.actions.prime-index-quotient | How many permutations?
Let $H$ have prime index $p$ in any group $G$, and let $N$ be its core. Then $[G : N]$ is $p$ times a divisor of $(p - 1)!$. It is $p$ exactly when $H$ is normal.
:::

## Did we need a prime?

Go through the first proof again. The index was used as a number of cosets, and never as a prime. And what the orbit sizes divide is $|H|$.

:::atom grp.actions.small-primes-missing-from-h | An index that is not prime
Let $H$ be a subgroup of index $n \ge 2$ in a finite group $G$. If no prime smaller than $n$ divides $|H|$, then $H$ is normal in $G$.
:::

For example, a subgroup of order $35$ in a group of order $140$ has index $4$. The primes smaller than $4$ are $2$ and $3$, and they do not divide $35$. So it is normal, although $4$ is not a prime.

So we do not need the prime in order to see that $H$ is normal. What a prime index does say is something else, and it says it in every group.

:::atom grp.cosets.prime-index-maximal | Nothing in between
If $[G : H]$ is a prime, then no subgroup lies strictly between $H$ and $G$.
:::

For if $H \le M \le G$, then $[G : M] \cdot [M : H]$ is the prime $[G : H]$. So one of the factors is $1$, and $M$ is $G$ or $H$.

::drills no-prime-needed

::live grp-actions/limits

## Where the proofs break

If a smaller prime divides $|H|$, there may be longer orbits. Then $H$ need not be normal, even if its index is a prime.

::drills it-breaks

In this group of the [symmetries of a pentagon][^pentagon] the index is $5$. This is the largest prime that divides the order $10$, and not the smallest. And the subgroup is not normal.

[^pentagon]: ![pentagon]
  The five cosets of $\lbrace e, s \rbrace$ are moved like the corners of the pentagon. The reflection $s$ leaves the dark corner in its place, which belongs to the coset $\lbrace e, s \rbrace$ itself, and exchanges the others in pairs.

What if $G$ is infinite? For index two the theorem is still true. One might hope that index three behaves well too, since there is no order that a smaller prime could divide.

:::atom grp.actions.false-index-three-is-normal-in-an-infinite-group.witness | Index three in an infinite group
Let $G$ consist of the maps $x \mapsto x + k$ and $x \mapsto -x + k$ of the integers, for all integers $k$. They move the three remainders modulo $3$. The maps that keep the remainder $0$ are those for which $3$ divides $k$. They form a subgroup $H$ of index three.

A left coset $gH$ consists of the maps that send $0$ to the same remainder as $g$ does. So $H$ moves its cosets as it moves the remainders. The map $x \mapsto -x$ lies in $H$, and it [exchanges the remainders $1$ and $2$][^mirror]. So $H$ is not normal.
:::

[^mirror]: ![mirror]
  The integers from $-4$ to $4$ with their remainders modulo $3$. The map $x \mapsto -x$ turns the row around. Remainder $0$ is dark, $1$ is light, $2$ is hollow. Each $0$ goes to a $0$, each $1$ to a $2$ and each $2$ to a $1$. Two of the pairs are joined.

The proof breaks at the same place. Two cosets are exchanged. In a finite group the order of $H$ could forbid it. Here $H$ is infinite, and there is no order to argue with. That alone does not mean that an exchange occurs, but in this group it does.

And the theorem does not promise that there is a subgroup of index $p$.

:::atom grp.actions.false-smallest-prime-index-exists.witness | A subgroup that is missing
The group $A_4$ has $12$ elements. The smallest prime that divides $12$ is $2$, but $A_4$ has no subgroup of index two.
:::

For such a subgroup $M$ would be normal, and in the group $A_4/M$ of two elements every square is the identity. So $M$ would contain every square. But each of the eight three-cycles $c$ is a square, since $c = (c^2)^2$, and $M$ has only six elements.

## What to take with you

- To find out whether $H$ is normal, let $H$ move its own cosets, and ask whether anything moves.
- If a finite group acts, an orbit has two limits: its size divides the order of the group, and it must fit among the points that are there. Together they often leave only size one.
- After a proof, go back and ask of each hypothesis where it was used. The prime was not used as a prime, and so a stronger theorem holds.

:::write whole-proof proof | A proof from memory
Let $G$ be a finite group with more than one element, let $p$ be the smallest prime that divides $|G|$, and let $H$ be a subgroup of index $p$. Prove that $H$ is normal in $G$. Then say what changes in the proof if the index is $4$ and $|H|$ is odd and not divisible by $3$.
+++ hint
Let $H$ move its own left cosets. How many cosets can an orbit have, other than the orbit of the coset $H$?
+++
Let $H$ move the $p$ left cosets of $H$ by $aH \mapsto haH$. The coset $H$ stays in its place. So every other orbit lies among the remaining $p - 1$ cosets.

The size of an orbit divides $|H|$, and so $|G|$. If an orbit had more than one coset and at most $p - 1$, its size would have a prime divisor smaller than $p$, and this prime would divide $|G|$. There is no such prime. So every orbit has one coset.

This says that $haH = aH$, and so $a^{-1}ha \in H$, for all $h$ in $H$ and all $a$ in $G$. So $H$ is normal.

For index $4$ there are three other cosets, and an orbit among them could have size $1$, $2$ or $3$. Neither $2$ nor $3$ divides $|H|$. So the same proof works. It is not needed that the index is a prime.
:::

## Problems

::problem x.grp.actions.n-factorial.03

::problem x.grp.actions.n-factorial.04

::problem x.grp.actions.n-factorial.06

::problem x.grp.actions.n-factorial.09
