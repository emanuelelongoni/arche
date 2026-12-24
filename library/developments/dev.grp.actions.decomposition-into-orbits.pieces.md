---
id: dev.grp.actions.decomposition-into-orbits.pieces
title: What is an arbitrary action made of?
status: draft
commission: pieces in docs/proposals/levels/designs/coset-actions.yaml
purpose: >-
  For a reader who can list the transitive actions of a small group: how every action is put together from them, how
  this counts all actions on a given number of points, and why the fixed points of the single elements are not enough
  to recognise an action.
assumes:
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.transitive-is-coset-action, capability: apply}
  - {atom: grp.actions.coset-actions-isomorphic-iff-conjugate, capability: apply}
  - {atom: grp.actions.eg-transitive-actions-of-s3, capability: read}
---

In how many ways can $S_3$ act on four points? We do not care how the points are named: two actions count as one if a renaming of the points turns the one into the other.

One could look for all homomorphisms from $S_3$ to $S_4$. But it is easier to look at the orbits. The points fall into orbits, and nothing moves from one orbit to another. So each orbit can be looked at by itself, and there the action is transitive. The transitive actions of $S_3$ are known.

:::atom grp.actions.eg-transitive-actions-of-s3 | Four to build with
Up to renaming the points, $S_3$ has four transitive actions.

- One point, which nothing moves.
- Two points, which the odd permutations exchange and the even ones leave in their places.
- Three points: the numbers $1, 2, 3$.
- Six points: $S_3$ moves its own elements by left multiplication.
:::

:::pause
Put four points together from pieces of the sizes $1$, $2$, $3$ and $6$. In how many ways can this be done?
+++
In four ways: $3 + 1$, $\ 2 + 2$, $\ 2 + 1 + 1$ and $1 + 1 + 1 + 1$.
:::

[^four]: ![four]
  The four actions of $S_3$ on four points. The lines join the points of one orbit.

So there should be [four actions][^four]. But have we the right to count in this way? We must know that nothing gets lost when we take an action apart, and that different collections of pieces really give different actions.

## Taking apart and putting together

:::atom grp.actions.decomposition-into-transitive-actions | Orbit by orbit
Let $G$ act on a set $X$. Every orbit is carried to itself, and $G$ acts transitively on it. If we know the action on each orbit, we know the action on $X$.

Conversely, let $G$ act transitively on each of some sets, no two of which have a point in common. Then $G$ acts on their union, and these sets are the orbits.
:::

Every transitive action is an action on the cosets of a subgroup. So each orbit is a copy of some $G/H$, where $H$ is the stabiliser of one of its points. Another point of the same orbit has a conjugate stabiliser.

Say that two orbits have the same *type* if a stabiliser in the one is conjugate to a stabiliser in the other. This is the case exactly when the actions on the two orbits are isomorphic. So an orbit has a class of conjugate subgroups as its type.

:::atom grp.actions.decomposition-into-orbits | The pieces of an action
Let $G$ act on $X$. Choose one point $x$ in each orbit. Then $X$ is isomorphic to the disjoint union of the coset spaces $G/G_x$, one for each chosen point.

Two actions are isomorphic exactly when their orbits can be matched, each with one of the same type. If there are finitely many orbits, this means that each type occurs equally often in both.
:::

:::atom grp.actions.decomposition-into-orbits.proof-orbit-by-orbit | Match the orbits
On the orbit of $x$ the map $gG_x \mapsto g \cdot x$ is an isomorphism. All these maps together give the first statement.

Let $f \colon X \to Y$ be an isomorphism. It carries the orbit of $x$ onto the orbit of $f(x)$, and $x$ and $f(x)$ have the same stabiliser. So it matches the orbits, and matched orbits have the same type.

Conversely, suppose that the orbits are matched, and matched orbits have the same type. Then there is an isomorphism from each orbit to its partner. Put these together. The result respects the action, because $g \cdot y$ lies in the same orbit as $y$, and there one uses one and the same isomorphism.
:::

So our count was right. To know all actions of a group, it is enough to know its subgroups up to conjugation. Each action is a list that says how often each type occurs.

:::pause
Let $G$ be a cyclic group with four elements. How many actions has it on four points, up to renaming? Remember that in an abelian group every subgroup is conjugate only to itself.
+++
The subgroups have $4$, $2$ and $1$ elements, and there is one of each. So the pieces have $1$, $2$ and $4$ points. From these, four points can be put together as $4$, $\ 2 + 2$, $\ 2 + 1 + 1$ and $1 + 1 + 1 + 1$. There are four actions.
:::

For a cyclic group this is something well known. An action of a cyclic group with four elements is given by a permutation $\sigma$ with $\sigma^4 = e$, and the orbits are its cycles. In the same way any permutation $\sigma$ gives an action of the integers, in which $k$ moves the points by $\sigma^k$. Its orbits are the cycles, and the type of a cycle of length $m$ is the subgroup of the multiples of $m$. That two permutations are conjugate in $S_n$ exactly when they have the same cycle lengths is a case of the theorem.

:::pause
Let $V_4 = \lbrace e, a, b, c \rbrace$ be the group in which $a$, $b$ and $c$ have order two. How many actions of $V_4$ on two points are there, up to renaming the points?
+++
Four. Either both points stay in their places, or the two points form one orbit, and this orbit has one of three types: the stabiliser is $\langle a \rangle$, $\langle b \rangle$ or $\langle c \rangle$.
:::

So the sizes of the orbits are not enough. Different types can have the same number of points.

## Can one recognise an action by counting?

Suppose that you want to know whether two actions are isomorphic, and you do not want to look for stabilisers. It is easy to count, for each element, how many points it leaves in their places. An isomorphism does not change these numbers. Do they determine the action?

There is some hope. The identity tells us the number of points. The average of all the numbers is the number of orbits, by [the orbit-counting theorem](/atom/grp.actions.orbit-counting). What more could one want?

:::atom grp.actions.false-equal-fixed-point-counts-isomorphic | Are the fixed points of the elements enough?
*"If a finite group acts on two finite sets, and every element leaves equally many points in their places in both, then the two actions are isomorphic."*

Let $V_4$ act on [two sets with six points][^six]. The first consists of three orbits with two points, with the stabilisers $\langle a \rangle$, $\langle b \rangle$ and $\langle c \rangle$. The second consists of one orbit with four points, and two single points.

In the first set $a$ leaves the two points of the first orbit in their places and moves all others. In the second it leaves the two single points in their places and moves all others. So the count is $2$ both times. For $b$ and $c$ it is the same. But the orbits have different sizes.
:::

[^six]: ![six]
  Above the first set, below the second. The dark points are those that $a$ leaves in their places.

:::pause
Find a number that tells these two actions apart, and that is again a number of points left in place by something.
+++
Count the points that are left in their places by *all* elements of $V_4$ at once. In the first set there are none, in the second there are two.
:::

So one must ask not only the elements but also the subgroups. For a subgroup $L$ let $X^L$ be the set of points that every element of $L$ leaves in their places. A point that $a$ and $b$ leave in their places is seen by $a$, and it is seen by $b$. But the two counts do not tell us that it is the same point.

If the group is cyclic, every subgroup is generated by one element, and the numbers for the elements are the numbers for all subgroups. For every finite group the numbers $|X^L|$, for all subgroups $L$, determine an action on a finite set. So for a finite cyclic group the numbers for the elements are enough. The last problem shows for $S_3$ how this works.

## What to take with you

- To understand an action, look at its orbits first. Then ask for each orbit what leaves one of its points in place.
- To count objects up to renaming, find the pieces of which they are made, and make sure that the pieces are determined by the object.
- When you have found numbers that do not change under isomorphism, ask whether they are enough. Try to build two different objects with the same numbers.

## Problems

::problem x.grp.actions.actions-on-cosets.15

::problem x.grp.actions.actions-on-cosets.11

::problem x.grp.actions.actions-on-cosets.18
