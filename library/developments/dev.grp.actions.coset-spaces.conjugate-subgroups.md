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
mathematics: dev.grp.actions.coset-spaces.conjugate-subgroups/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.actions.transitive-is-coset-action, capability: apply}
  - {atom: grp.actions.left-coset-action-transitive, capability: apply}
  - {atom: grp.actions.equivariant-map, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.permutations.conjugacy-is-cycle-type, capability: apply}
  - {atom: grp.permutations.a4-no-subgroup-of-order-6, capability: state}
---

The group $S_3$ has three subgroups of order two. One contains $(1\,2)$, one $(1\,3)$ and one $(2\,3)$. Each has three left cosets, and $S_3$ moves them by multiplication on the left. Are these three actions, or is it one action, seen three times? We call two actions the same if they are isomorphic, so that one becomes the other when the points are renamed.

:::write guess short | A guess
Guess the answer for $S_3$. And then in general: what must two subgroups of a group have in common, so that the group moves their cosets in the same way? Is it enough that they have the same number of elements, or that they are isomorphic?
:::

Let $S_3$ permute the numbers $1, 2, 3$. The elements that leave $3$ in its place are $e$ and $(1\,2)$. Those that leave $2$ in its place are $e$ and $(1\,3)$, and those that leave $1$ are $e$ and $(2\,3)$. So the three subgroups are [the stabilisers of three points][^three] of a single action. A transitive action is isomorphic to the action on the cosets of the stabiliser of any of its points. So here it is one action, seen from three points.

[^three]: ![three-points]
  Beside each point stand the elements that leave it in its place.

Why did the stabiliser change, and how? Let $G$ act on a set $X$, and go from a point $x$ to another point of its orbit.

:::pause
Let $y = g \cdot x$. Suppose that $a$ leaves $x$ in its place. Build from $a$ and $g$ an element that leaves $y$ in its place.
+++
[Go back to $x$, apply $a$, and return][^detour]. So take $gag^{-1}$: here $g^{-1}$ carries $y$ to $x$, then $a$ leaves $x$ in its place, and $g$ carries $x$ to $y$. Every element $b$ with $b \cdot y = y$ arises in this way, from $a = g^{-1}bg$.
:::

:::atom grp.actions.stabilisers-conjugate | Going to another point
Let $G$ act on a set, let $x$ be a point with stabiliser $G_x$, and let $g$ be an element of $G$. Then

$$G_{g \cdot x} = g\,G_x\,g^{-1} .$$
:::

:::aloud
$gHg^{-1}$ | g H g inverse, the conjugate of H by g
:::

[^detour]: ![detour]
  From $y$ back to $x$ by $g^{-1}$, then $a$, then by $g$ to $y$.

::drills another-point

A subgroup $gHg^{-1}$ is called a *conjugate* of $H$. So points in the same orbit have conjugate stabilisers.

Now start with a subgroup $H$ and an element $a$. Among the cosets of $H$, the coset $H$ has the stabiliser $H$, and the coset $aH$ has the stabiliser $aHa^{-1}$. A transitive action is isomorphic to the action on the cosets of the stabiliser of any of its points. So $G/H$ and $G/aHa^{-1}$ are isomorphic. Conjugate subgroups give the same action.

Do other subgroups do so too?

## A guess that fails

If the actions are the same, the two subgroups must have the same index, since it is the number of points. Conjugate subgroups are even isomorphic as groups, by $h \mapsto ghg^{-1}$. Would it be enough that $H$ and $K$ are isomorphic?

Let $V_4 = \lbrace e, a, b, c \rbrace$ be the group in which each of $a, b, c$ has order two and the product of any two of them is the third. The subgroups $\langle a \rangle$ and $\langle b \rangle$ both have two elements.

::drills two-actions

:::atom grp.actions.false-isomorphic-stabilisers-isomorphic-actions.witness | Isomorphic subgroups, different actions
On the cosets of $\langle a \rangle$ the element $a$ [leaves both points in their places][^klein], and $b$ exchanges them. On the cosets of $\langle b \rangle$ it is the other way round. An isomorphism of actions would match the points that $a$ leaves in their places. So the two actions are not isomorphic.
:::

[^klein]: ![klein]
  In each picture the two points are the two cosets. Beside each line stand the elements that move the points in this way. The identity is left out, since it leaves every point in its place in both actions.

If $f$ is an isomorphism of actions, then $x$ and $f(x)$ have the same stabiliser, element for element. That $\langle a \rangle$ and $\langle b \rangle$ are isomorphic says nothing about which elements they contain, and the action depends on this.

## Conjugate, and nothing else

Suppose now that $f \colon G/H \to G/K$ is an isomorphism of actions. What does it tell us about $H$ and $K$?

:::pause
The map $f$ sends the coset $H$ to some coset $aK$. Compare the stabilisers of these two points.
+++
An isomorphism keeps the stabiliser of every point. The coset $H$ has the stabiliser $H$, and $aK$ has the stabiliser $aKa^{-1}$. So $H = aKa^{-1}$.
:::

So the subgroups are conjugate, by an element that we read off from $f$. Now let $H = aKa^{-1}$ be given, and let us look for an isomorphism. We choose to send $H$ to $aK$, for these two points have the same stabiliser. From here on nothing is free. If the map is to respect the action, it has to send $gH$ to $gaK$. Does this rule depend on the name $g$?

Let $g$ and $g'$ be names of one coset of $H$, so that $g^{-1}g'$ lies in $H$. Then $(ga)^{-1}(g'a) = a^{-1}(g^{-1}g')a$ lies in $a^{-1}Ha = K$. So $gaK = g'aK$, and the rule is good. In the same way $gK \mapsto ga^{-1}H$ is a map, and it undoes the first. And the rule respects the action, for $k \cdot gH = kgH$ goes to $kgaK = k \cdot gaK$.

:::atom grp.actions.coset-actions-isomorphic-iff-conjugate | When two subgroups give the same action
Let $H$ and $K$ be subgroups of $G$. The actions on $G/H$ and on $G/K$ are isomorphic exactly when $H$ and $K$ are conjugate. If $K = a^{-1}Ha$, then

$$gH \longmapsto gaK$$

is an isomorphism.
:::

Note where the $a$ stands. The group acts on the left, and the map multiplies on the right. If one puts $a$ elsewhere, the rule may depend on the name of the coset.

::drills where-a-stands

The element $a$ need not be the only one with $K = a^{-1}Ha$. In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (2\,3) \rbrace$. Then $a = (1\,3)$ will do, and so will $a = (1\,3\,2)$. These are the two permutations that send $1$ to $3$.

Here $H$ is the stabiliser of $3$ and $K$ is that of $1$. A coset of $H$ consists of all permutations that send $3$ to a given point $p$. The isomorphism sends it to the set of all permutations that send $1$ to the same $p$. Both elements $a$ give this same map.

::drills same-map

::live grp-actions/own-cosets show=alike

:::recall guess
Compare this with what you guessed at the beginning.
:::

## All transitive actions of a group

Every transitive action is an action on cosets, and we know when two of these are the same. So to list the transitive actions of a group, list its subgroups, and keep one from each class of conjugate subgroups.

:::atom grp.actions.eg-transitive-actions-of-s3 | The four transitive actions of $S_3$
Up to isomorphism there are four on non-empty sets, for by Lagrange’s theorem there are no other subgroups than these.

- The subgroup $S_3$ gives one point, which nothing moves.
- The subgroup $A_3$ of the even permutations gives two points. The odd permutations exchange them.
- The three subgroups of order two give one action, on three points: $S_3$ permutes $1, 2, 3$.
- The subgroup $\lbrace e \rbrace$ gives six points: $S_3$ moves its own elements by multiplication on the left.
:::

In an abelian group a subgroup has no conjugate but itself. So there every subgroup gives an action of its own.

The number of points is the index of a subgroup, so in a finite group it divides the order. But not every divisor need occur.

::drills list-them

## How many conjugates?

The action on the cosets of $H$ could have been found from any conjugate of $H$. How many are there? This is again a question about an action, but another one. Now the points are the subgroups of $G$, and $a$ [carries $H$ to $aHa^{-1}$][^moved].

[^moved]: ![moved-subgroups]
  What $(1\,2)$ does to the three subgroups of order two in $S_3$.

:::atom grp.actions.conjugation-on-subgroups | A group moves its subgroups
Let $a$ in $G$ carry the subgroup $H$ to $aHa^{-1}$. This is an action of $G$ on the set of its subgroups. The orbit of $H$ consists of its conjugates. The stabiliser of $H$ consists of all $a$ with $aHa^{-1} = H$. It is called the *normaliser* of $H$ and written $N_G(H)$. It contains $H$, since $hHh^{-1} = H$ for $h$ in $H$.
:::

:::aloud
$N_G(H)$ | the normaliser of H in G
:::

The points of an orbit are counted by the index of a stabiliser.

:::atom grp.actions.number-of-conjugates | How many conjugates
A subgroup $H$ has $[G : N_G(H)]$ conjugates. If $H$ has finite index, their number divides $[G : H]$.
:::

The number divides $[G : H]$ because $H$ lies in its normaliser, and indices multiply along the way from $G$ down to $H$.

In $S_3$ the subgroup $\lbrace e, (1\,2) \rbrace$ has three conjugates, as many as its index. So it is its own normaliser. In $V_4$ every subgroup has one conjugate, and the normaliser is the whole group.

::drills how-many-conjugates

::live grp-actions/own-cosets show=conjugates

To decide whether two given subgroups are conjugate, one can look for an $a$ that does it. To show that there is none, look for something that conjugation does not change. In $S_n$, conjugate permutations have cycles of the same lengths. Or compare the two actions themselves, and count for some element how many cosets it leaves in their places.

::drills tell-them-apart

## What to take with you

- When something was found by making a choice, ask what another choice would have given. Here the choice was a point, and the other points of the same orbit give the conjugates.
- To see whether two transitive actions are the same, compare a stabiliser in one with a stabiliser in the other. The actions are the same exactly when these two are conjugate. That they are isomorphic is not enough.
- A map that respects a transitive action is known from what it does to one point. If you know this one value, the rest is forced.

:::write whole-proof proof | The theorem from memory
Let $H$ and $K$ be subgroups of $G$. Prove that the actions of $G$ on $G/H$ and on $G/K$ are isomorphic if and only if $H = aKa^{-1}$ for some $a$ in $G$.
+++ hint
In one direction look at the image of the coset $H$, and compare stabilisers. In the other direction the image of $H$ has to be $aK$, and this forces the whole map.
+++
Let $f \colon G/H \to G/K$ be an isomorphism of actions, and let $f(H) = aK$. An isomorphism does not change stabilisers. The stabiliser of the coset $H$ is $H$, and that of $aK$ is $aKa^{-1}$. So $H = aKa^{-1}$.

Now let $H = aKa^{-1}$. Define $f(gH) = gaK$. If $gH = g'H$, then $g^{-1}g'$ lies in $H$, so $(ga)^{-1}(g'a) = a^{-1}(g^{-1}g')a$ lies in $a^{-1}Ha = K$, and $gaK = g'aK$. So $f$ is well defined. In the same way $gK \mapsto ga^{-1}H$ is well defined, because $K = a^{-1}Ha$. Each of the two maps undoes the other. And $f(k \cdot gH) = kgaK = k \cdot f(gH)$. So $f$ is an isomorphism of actions.
:::

## Problems

Here $D_4$ is the group of the eight symmetries of a square with the corners $1, 2, 3, 4$ in order. We write $r = (1\,2\,3\,4)$ and $s = (2\,4)$. An action is *faithful* if only $e$ leaves every point in its place. The *quaternion group* $Q_8$ has the elements $\pm 1, \pm i, \pm j, \pm k$, with $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$.

::problem x.grp.actions.actions-on-cosets.08

::problem x.grp.actions.actions-on-cosets.04

::problem x.grp.actions.actions-on-cosets.09
