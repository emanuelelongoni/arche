---
id: dev.grp.actions.decomposition-into-orbits.pieces
title: What is an arbitrary action made of?
status: draft
commission: pieces in docs/proposals/levels/designs/coset-actions.yaml
purpose: >-
  For a reader who can list the transitive actions of a small group: how every action is put together from them, how
  this counts all actions on a given number of points, and why the fixed points of the single elements are not enough
  to recognise an action.
mathematics: dev.grp.actions.decomposition-into-orbits.pieces/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.transitive-is-coset-action, capability: apply}
  - {atom: grp.actions.coset-actions-isomorphic-iff-conjugate, capability: apply}
  - {atom: grp.actions.eg-transitive-actions-of-s3, capability: read}
---

In how many ways can $S_3$ act on four points? We do not care how the points are named: two actions count as one if a renaming of the points turns the one into the other, that is, if they are isomorphic.

:::write guess line
Guess the number. And guess how one could find it without trying all homomorphisms from $S_3$ to $S_4$.
:::

It is easier to look at the orbits. The points fall into orbits, and nothing moves from one orbit to another. So each orbit can be looked at by itself, and there the action is transitive. The transitive actions of $S_3$ are known. They come from its subgroups up to conjugation, which are $S_3$, $A_3$, $\langle (1\,2) \rangle$ and $\lbrace e \rbrace$.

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

Conversely, let $G$ act transitively on each of some non-empty sets, no two of which have a point in common. Then $G$ acts on their union, and these sets are the orbits.
:::

Every transitive action is an action on the cosets of a subgroup. So each orbit is a copy of some $G/H$, where $H$ is the stabiliser of one of its points. Another point of the same orbit has a conjugate stabiliser.

Say that two orbits have the same *type* if a stabiliser in the one is conjugate to a stabiliser in the other. This is the case exactly when the actions on the two orbits are isomorphic. So an orbit has a class of conjugate subgroups as its type.

:::atom grp.actions.decomposition-into-orbits | The pieces of an action
Let $G$ act on $X$. Choose one point $x$ in each orbit. Then $X$ is isomorphic to the disjoint union of the coset spaces $G/G_x$, one for each chosen point.

Two actions are isomorphic exactly when their orbits can be matched one to one, each with one of the same type. If there are finitely many orbits, this means that each type occurs equally often in both.
:::

:::atom grp.actions.decomposition-into-orbits.proof-orbit-by-orbit | Match the orbits
On the orbit of $x$ the map $gG_x \mapsto g \cdot x$ is an isomorphism. All these maps together give the first statement.

Let $f \colon X \to Y$ be an isomorphism. It carries the orbit of $x$ onto the orbit of $f(x)$, and $x$ and $f(x)$ have the same stabiliser. So it [matches the orbits][^matching], and matched orbits have the same type.

Conversely, suppose that the orbits are matched, and matched orbits have the same type. Then there is an isomorphism from each orbit to its partner. Put these together. The result respects the action, because $g \cdot y$ lies in the same orbit as $y$, and there one uses one and the same isomorphism.
:::

[^matching]: ![matching]
  Two actions of $S_3$ on eight points. In both there are two orbits with three points and two single points. The arrows show one of the ways to match them.

:::recall guess
There are four actions. Was this your number?
:::

So our count was right. To know all actions of a group up to renaming the points, it is enough to know its subgroups up to conjugation. Each action is given by a list that says how often each type occurs.

::drills build

::live grp-actions/own-pieces

:::pause
Let $G$ be a cyclic group with four elements. How many actions has it on four points, up to renaming? Remember that in an abelian group every subgroup is conjugate only to itself.
+++
The subgroups have $4$, $2$ and $1$ elements, and there is one of each. So the pieces have $1$, $2$ and $4$ points. From these, four points can be put together as $4$, $\ 2 + 2$, $\ 2 + 1 + 1$ and $1 + 1 + 1 + 1$. There are four actions.
:::

For a cyclic group this is something well known. Choose a generator. Then an action of a cyclic group with four elements is given by a permutation $\sigma$ with $\sigma^4 = e$, and the orbits are its cycles. In the same way any permutation $\sigma$ of a finite set gives an action of the integers, in which $k$ moves the points by $\sigma^k$. Its orbits are the cycles, and the type of a cycle of length $m$ is the subgroup of the multiples of $m$. These are the $k$ for which [$\sigma^k$][^powers] leaves the points of the cycle in their places. That two permutations are conjugate in $S_n$ exactly when each cycle length occurs equally often in both is a case of the theorem: an isomorphism between their actions is a permutation $f$ with $f\sigma f^{-1} = \tau$, if the other permutation is $\tau$.

[^powers]: ![powers]
  A cycle of length six and two of its powers. The two colours show the two cycles of $\sigma^2$. The points come back only with $\sigma^6$ and its powers.

::drills cycles

:::pause
Let $V_4 = \lbrace e, a, b, c \rbrace$ be the group in which $a$, $b$ and $c$ have order two. How many actions of $V_4$ on two points are there, up to renaming the points?
+++
Four. Either both points stay in their places, or the two points form one orbit, and this orbit has one of [three types][^three]: the stabiliser is $\langle a \rangle$, $\langle b \rangle$ or $\langle c \rangle$.
:::

So the sizes of the orbits are not enough. Different types can have the same number of points.

[^three]: ![three-types]
  Below each pair is the stabiliser of its points, above it the elements that exchange them.

::drills sizes

## Can one recognise an action by counting?

Suppose that you want to know whether two actions of a finite group on finite sets are isomorphic, and you do not want to look for stabilisers. It is easy to count, for each element, how many points it leaves in their places. An isomorphism does not change these numbers. Do they determine the action?

There is some hope. The identity tells us the number of points. The average of all the numbers is the number of orbits, by [the orbit-counting theorem](/atom/grp.actions.orbit-counting). What more could one want?

:::atom grp.actions.false-equal-fixed-point-counts-isomorphic | Are the fixed points of the elements enough?
*"If a finite group acts on two finite sets, and every element leaves equally many points in their places in both, then the two actions are isomorphic."*

Let $V_4$ act on [two sets with six points][^six]. The first consists of three orbits with two points, with the stabilisers $\langle a \rangle$, $\langle b \rangle$ and $\langle c \rangle$. The second consists of one orbit with four points, and two single points.

In the first set $a$ leaves the two points of the first orbit in their places and moves all others. In the second it leaves the two single points in their places and moves all others, since only $e$ leaves any of the four points in its place. So the count is $2$ both times. For $b$ and $c$ it is the same, and $e$ leaves all six points. But the orbits have different sizes.
:::

[^six]: ![six]
  Above the first set, with the stabiliser over each pair, and below the second. Lines join points of one orbit. The dark points are those that $a$ leaves in their places.

:::pause
Find a number that tells these two actions apart, and that is again a number of points left in place by something.
+++
Count the points that are left in their places by *all* elements of $V_4$ at once. In the first set there are none, in the second there are two.
:::

So one must ask not only the elements but also the subgroups. For a subgroup $L$ let $X^L$ be the set of points that every element of $L$ leaves in their places. ::drills one-by-one

So the counts for $a$ and for $b$ do not say how many points both of them leave in their places.
If the group is cyclic, every subgroup is generated by one element, and the numbers for the elements are the numbers for all subgroups. For every finite group the numbers $|X^L|$, for all subgroups $L$, determine an action on a finite set. So for a finite cyclic group the numbers for the elements are enough. The last problem proves this for $S_3$, which is not cyclic, with the numbers for its subgroups.

::live grp-actions/own-pieces show=twin

## What to take with you

- To understand an action, look at its orbits first. Then ask for each orbit what leaves one of its points in place.
- To count objects up to renaming, find the pieces of which they are made, and make sure of three things: that the object determines the pieces, that the pieces determine the object, and that each collection of pieces that you count does occur.
- When you have found numbers that do not change under isomorphism, ask whether they are enough. Try to build two different objects with the same numbers.

:::write whole-proof proof | The theorem from memory
Let $G$ act on $X$ and on $Y$. Suppose that the orbits of $X$ can be matched with those of $Y$, one to one, so that whenever two orbits are matched, a stabiliser of a point in the one is conjugate to a stabiliser of a point in the other. Prove that the two actions are isomorphic.
+++ hint
First find an isomorphism between two matched orbits. To do so, choose the points in such a way that their stabilisers are not only conjugate, but equal.
+++
Let the orbit of $x$ be matched with the orbit of $y$. Then $G_x = aG_ya^{-1}$ for some $a$ in $G$. This is the stabiliser of $a \cdot y$, which lies in the same orbit as $y$. So we may take $a \cdot y$ for $y$ and suppose that $G_x = G_y$.

Send $g \cdot x$ to $g \cdot y$. If $g \cdot x = g' \cdot x$, then $g^{-1}g'$ lies in $G_x = G_y$, and so $g \cdot y = g' \cdot y$. So this is a map. In the same way $g \cdot y \mapsto g \cdot x$ is a map, and it undoes the first. And $k \cdot (g \cdot x) = kg \cdot x$ goes to $kg \cdot y = k \cdot (g \cdot y)$. So we have an isomorphism from the one orbit to the other.

Do this for every orbit. Each point of $X$ lies in exactly one orbit, and each point of $Y$ too. So all these maps together are a bijection from $X$ to $Y$. It respects the action, because $k \cdot z$ lies in the same orbit as $z$.
:::

## Problems

::problem x.grp.actions.actions-on-cosets.15

::problem x.grp.actions.actions-on-cosets.11

::problem x.grp.actions.actions-on-cosets.18
