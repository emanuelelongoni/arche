---
id: dev.grp.actions.coset-spaces.conjugate-subgroups
title: When do two subgroups give the same action?
status: draft
commission: conjugate-subgroups in docs/proposals/levels/designs/coset-actions.yaml
checks: dev.grp.actions.coset-spaces.conjugate-subgroups/checks/
purpose: >-
  For a reader who knows that a transitive action is the action on the cosets of a point stabiliser: which subgroups
  give isomorphic actions, why these are the conjugate ones and not all isomorphic ones, and how this lists the
  transitive actions of a group.
assumes:
  - {atom: grp.actions.transitive-is-coset-action, capability: apply}
  - {atom: grp.actions.left-coset-action-transitive, capability: apply}
  - {atom: grp.actions.equivariant-map, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.permutations.conjugacy-is-cycle-type, capability: apply}
  - {atom: grp.permutations.a4-no-subgroup-of-order-6, capability: state}
---

The group $S_3$ has three subgroups of order two. One contains $(1\,2)$, one $(1\,3)$ and one $(2\,3)$. Each has three cosets, and $S_3$ moves them. Are these three actions, or is it one action, seen three times?

Let $S_3$ permute the numbers $1, 2, 3$. The elements that leave $3$ in its place are $e$ and $(1\,2)$. Those that leave $2$ in its place are $e$ and $(1\,3)$, and those that leave $1$ are $e$ and $(2\,3)$. So the three subgroups are the stabilisers of three points of a single action. A transitive action is isomorphic to the action on the cosets of the stabiliser of any of its points. So here it is one action, seen from three points.

::check check-01

What happens to the stabiliser when we go to another point?

:::pause
Let $y = g \cdot x$. Suppose that $a$ leaves $x$ in its place. Build from $a$ and $g$ an element that leaves $y$ in its place.
+++
Go back to $x$, apply $a$, and return: $gag^{-1}$ carries $y$ to $x$, to $x$, and to $y$. Every element $b$ with $b \cdot y = y$ arises in this way, from $a = g^{-1}bg$.
:::

:::atom grp.actions.stabilisers-conjugate | Going to another point
Let $G$ act on a set. Then

$$G_{g \cdot x} = g\,G_x\,g^{-1} .$$

So points in the same orbit have conjugate stabilisers.
:::

Now start with a subgroup $H$ and an element $a$. Among the cosets of $H$, the coset $H$ has the stabiliser $H$, and the coset $aH$ has the stabiliser $aHa^{-1}$. It is one action, so $G/H$ and $G/aHa^{-1}$ are isomorphic. Conjugate subgroups give the same action.

Do other subgroups do so too?

## A guess that fails

If the actions are the same, the two subgroups must have the same index. They must even be isomorphic as groups. Is this enough?

Let $V_4 = \lbrace e, a, b, c \rbrace$ be the group in which each of $a, b, c$ has order two and the product of any two of them is the third. The subgroups $\langle a \rangle$ and $\langle b \rangle$ both have two elements.

::check check-02

:::atom grp.actions.false-isomorphic-stabilisers-isomorphic-actions.witness | Isomorphic subgroups, different actions
On the cosets of $\langle a \rangle$ the element $a$ [leaves both points in their places][^klein], and $b$ exchanges them. On the cosets of $\langle b \rangle$ it is the other way round. So the two actions are not isomorphic.
:::

[^klein]: ![klein]
  Beside each arrow stand the elements that move the points in this way.

A stabiliser is not only a group. It is a certain set of elements of $G$, and an isomorphism of actions keeps this very set. To say that $\langle a \rangle$ and $\langle b \rangle$ are isomorphic is to forget which elements they consist of.

## Conjugate, and nothing else

Suppose now that $f \colon G/H \to G/K$ is an isomorphism of actions. What does it tell us about $H$ and $K$?

:::pause
The map $f$ sends the coset $H$ to some coset $aK$. Compare the stabilisers of these two points.
+++
An isomorphism keeps the stabiliser of every point. The coset $H$ has the stabiliser $H$, and $aK$ has the stabiliser $aKa^{-1}$. So $H = aKa^{-1}$.
:::

The subgroups are conjugate, and the isomorphism itself has shown us an element that does it. The argument also tells us how to find $f$, if $H = aKa^{-1}$ is given. It has to send $H$ to $aK$. And since it respects the action, it has to send $gH$ to $gaK$.

:::atom grp.actions.coset-actions-isomorphic-iff-conjugate | When two subgroups give the same action
Let $H$ and $K$ be subgroups of $G$. The actions on $G/H$ and on $G/K$ are isomorphic exactly when $K = a^{-1}Ha$ for some $a$ in $G$. In that case

$$gH \longmapsto gaK$$

is an isomorphism.
:::

Note where the $a$ stands. The group acts on the left, and the map multiplies on the right. If one puts $a$ elsewhere, the rule may depend on the name of the coset.

::check check-04

Several elements $a$ may do.

::check check-03

Here $H$ is the stabiliser of $3$ and $K$ is that of $1$. A coset of $H$ consists of all permutations that send $3$ to a given point $p$. The isomorphism sends it to the set of all permutations that send $1$ to the same $p$. Both are names for $p$.

## All transitive actions of a group

Every transitive action is an action on cosets, and we know when two of these are the same. So to list the transitive actions of a group, list its subgroups, and keep one from each class of conjugate subgroups.

:::atom grp.actions.eg-transitive-actions-of-s3 | The four transitive actions of $S_3$
Up to isomorphism there are four.

- The subgroup $S_3$ gives one point, which nothing moves.
- The subgroup $A_3$ of the even permutations gives two points. The odd permutations exchange them.
- The three subgroups of order two give one action, on three points: $S_3$ permutes $1, 2, 3$.
- The subgroup $\lbrace e \rbrace$ gives six points: $S_3$ moves its own elements by multiplication on the left.
:::

In an abelian group a subgroup has no conjugate but itself. So there every subgroup gives an action of its own.

::check check-07

The number of points is the index of a subgroup, so in a finite group it divides the order. But not every divisor need occur.

::check check-08

## How many conjugates?

One action hides as many subgroups as there are conjugates of $H$. How many are there? This is again a question about an action. Let $G$ move its subgroups by conjugation: $a$ carries $H$ to $aHa^{-1}$.

:::atom grp.actions.conjugation-on-subgroups | A group moves its subgroups
The rule $a \cdot H = aHa^{-1}$ is an action of $G$ on the set of its subgroups. The orbit of $H$ consists of its conjugates. The stabiliser of $H$ consists of all $a$ with $aHa^{-1} = H$. It is called the *normaliser* of $H$ and written $N_G(H)$, and it contains $H$.
:::

The points of an orbit are counted by the index of a stabiliser.

:::atom grp.actions.number-of-conjugates | How many conjugates
A subgroup $H$ has $[G : N_G(H)]$ conjugates. If $H$ has finite index, their number divides $[G : H]$.
:::

In $S_3$ the subgroup $\lbrace e, (1\,2) \rbrace$ has three conjugates, as many as its index. So its normaliser is no larger than itself. In $V_4$ every subgroup has one conjugate, and the normaliser is the whole group.

To decide whether two given subgroups are conjugate, one can look for an $a$ that does it. To show that there is none, look for something that conjugation does not change. In $S_n$, conjugate permutations have cycles of the same lengths.

::check check-10

In other groups one can count the points that an element leaves in place.

::check check-09

## What to take with you

- When something was found by making a choice, ask what another choice would have given. Here the choice was a point, and the other choices give the conjugates.
- To see whether two actions are the same, compare the stabilisers as sets of elements, not as groups.
- A map that respects a transitive action is known from what it does to one point. Decide that, and the rest is forced.

## Problems

::problem x.grp.actions.actions-on-cosets.08

::problem x.grp.actions.actions-on-cosets.04

::problem x.grp.actions.actions-on-cosets.09
