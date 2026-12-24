---
id: dev.grp.actions.coset-spaces.kernel-is-the-core
title: What does the action on cosets forget?
status: draft
commission: kernel in docs/proposals/levels/designs/coset-actions.yaml
checks: dev.grp.actions.coset-spaces.kernel-is-the-core/checks/
purpose: >-
  For a reader who knows how a group moves the cosets of a subgroup: which elements move no coset, why they form the
  largest normal subgroup inside the given one, and what this says at the two ends, where the subgroup is normal and
  where it is trivial (Cayley's theorem).
assumes:
  - {atom: grp.actions.left-coset-action-transitive, capability: apply}
  - {atom: grp.actions.transitive-is-coset-action, capability: apply}
  - {atom: grp.actions.permutation-representation, capability: state}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: state}
  - {atom: grp.homs.kernel-normal, capability: state}
  - {atom: grp.permutations.conjugation-relabels, capability: apply}
---

Four things can be split into two pairs [in three ways][^splittings]. If one permutes the four things, one permutes the three splittings as well. So $S_4$ acts on a set of three points.

[^splittings]: ![splittings]
  The splittings $12|34$, $13|24$ and $14|23$.

But there are $24$ permutations of four things, and only $6$ of three. So there are different permutations that move the splittings in the same way. Something is forgotten.

:::pause
Which permutations of $1, 2, 3, 4$ move none of the three splittings?
+++
There are four: $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$. For instance, $(1\,2)(3\,4)$ exchanges the two pairs of $13|24$, and that is the same splitting.

A transposition such as $(1\,2)$ moves $13|24$ to $14|23$. A cycle of three moves all of them, and a cycle of four moves two.
:::

We had to look at all three splittings. The action is transitive, however, and so it is known from the stabiliser of a single point. It should be possible to find the four elements there.

## The elements that move nothing

Let a group $G$ act on a set $X$. The elements that leave every point in its place form the *kernel* of the action. If it contains only $e$, then nothing is forgotten, and the action is called *faithful*.

:::atom grp.actions.kernel-is-intersection-of-stabilisers | The kernel of an action
The kernel is the intersection of the stabilisers of all points. It is a normal subgroup of $G$.
:::

It is normal because an action is a homomorphism from $G$ to the permutations of $X$, and this is its kernel.

It is tempting to look for the kernel among the stabilisers. But it need not be one of them. If $S_3$ permutes three things, each thing has a stabiliser of order two, and these three subgroups are different. So the kernel is smaller than each of them.

Now let $G$ act on the cosets of a subgroup $H$.

::check check-01

:::atom grp.actions.false-kernel-of-coset-action-is-h | Whatever lies in $H$ moves nothing?
*"The kernel of the action on the cosets of $H$ is $H$."*

The elements of $H$ leave the coset $H$ in its place. They may well move the others. In the exercise, $(1\,2)$ lies in $H$ and moves two of the three cosets.
:::

The stabiliser of the coset $xH$ is $xHx^{-1}$. So the kernel consists of the elements that lie in every conjugate of $H$.

## The largest normal subgroup inside

What sort of subgroup is this intersection? It lies in $H$, which is one of the conjugates. And it is normal, since it is a kernel. But there may be other normal subgroups of $G$ inside $H$.

:::pause
Let $N$ be any normal subgroup of $G$ that lies in $H$. Show that its elements leave every coset $xH$ in its place.
+++
Let $n$ lie in $N$. We may write $nx = x(x^{-1}nx)$. Since $N$ is normal, $x^{-1}nx$ lies in $N$, and so in $H$. Hence

$$nxH = x(x^{-1}nx)H = xH .$$
:::

So every normal subgroup inside $H$ lies in the kernel. The kernel is the largest of them.

:::atom grp.cosets.core | The core of a subgroup
The *core* of $H$ in $G$ is the intersection of all conjugates $xHx^{-1}$. It is a normal subgroup of $G$, it lies in $H$, and it contains every normal subgroup of $G$ that lies in $H$.
:::

:::atom grp.actions.kernel-of-left-coset-action | What the action on cosets forgets
The kernel of the action of $G$ on the cosets of $H$ is the core of $H$.
:::

This holds for every transitive action. It is isomorphic to the action on the cosets of a stabiliser $H = G_x$, and an isomorphism does not change which elements move nothing. So its kernel is the core of $G_x$, for any one point $x$.

The core has two descriptions, and they work from two sides. Each conjugate that you intersect with $H$ can only make the result smaller or leave it as it is, and the core is contained in it. Each normal subgroup that you see inside $H$ is contained in the core. When the two meet, you have found it.

::check check-02

::check check-03

Let us go back to the splittings, and find the four elements from one splitting only.

:::atom grp.actions.eg-s4-on-cosets-of-d4 | Four elements out of eight
Eight permutations carry the splitting $13|24$ to itself. They form the subgroup

$$\begin{aligned} H = \lbrace\, & e,\ (1\,2\,3\,4),\ (1\,3)(2\,4),\ (1\,4\,3\,2), \\ & (1\,3),\ (2\,4),\ (1\,2)(3\,4),\ (1\,4)(2\,3) \,\rbrace . \end{aligned}$$

The four elements $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ form a subgroup $V$ of $H$. It is normal in $S_4$, because a conjugate of a permutation has cycles of the same lengths, and $V$ contains all products of two disjoint transpositions. So $V$ lies in the core.

The core cannot be larger. By Lagrange's theorem its order is a multiple of $4$ and divides $8$, so otherwise it would be $H$. But $H$ itself is not normal in $S_4$: conjugating $(1\,2\,3\,4)$ by $(1\,2)$ gives $(1\,3\,4\,2)$. So the core is $V$.
:::

The other two splittings were not needed.

::check check-08

## Two ends

The core lies between $\lbrace e \rbrace$ and $H$. When is it all of $H$? If $H$ is normal, then $H$ is itself the largest normal subgroup inside $H$. And if the core is $H$, then $H$ is normal, since the core is. So for normal subgroups, and for no others, the claim that we refuted is true.

::check check-04

At the other end the core is $\lbrace e \rbrace$, and nothing is forgotten. This can happen for larger subgroups, as we saw in $S_3$. It certainly happens when $H$ itself is $\lbrace e \rbrace$.

::check check-05

So the points are the elements of $G$, and $g$ carries $x$ to $gx$. That different elements act differently can be seen without any cosets.

:::pause
Let $\lambda(g)$ be the permutation $x \mapsto gx$ of the set $G$. Somebody tells you the permutation, but not $g$. How do you find $g$?
+++
Ask where $e$ goes. It goes to $ge = g$.
:::

:::atom grp.permutations.cayley | Cayley's theorem
Every group $G$ is isomorphic to a group of permutations of some set. One can take the set $G$ itself, and let $g$ act by $x \mapsto gx$.

A group with $n$ elements is isomorphic to a subgroup of $S_n$.
:::

So the group axioms, which mention no set that is moved, describe nothing but groups of permutations.

## What is left

Two elements $g$ and $g'$ move the points in the same way exactly when $g^{-1}g'$ moves nothing, that is, when they lie in the same coset of the kernel. So one can let the cosets of the kernel act instead.

:::atom grp.actions.quotient-acts-faithfully | The group that is seen
Let $G$ act on $X$ with kernel $K$. Then $G/K$ acts on $X$ by $(gK) \cdot x = g \cdot x$, and this action is faithful.

If $X$ has $n$ points, then $[G : K]$ is finite and divides $n!$.
:::

The last statement is Lagrange's theorem in the group of all permutations of $X$, which has $n!$ elements and contains a copy of $G/K$.

For the splittings, $S_4/V$ has $24/4 = 6$ elements and acts faithfully on three points. There are only six permutations of three points. So all of them occur, and $S_4/V$ is a copy of $S_3$.

::check check-06

Cayley's theorem uses as many points as the group has elements. Often one can do with fewer. Let us ask for a single orbit.

:::atom grp.actions.faithful-transitive-iff-trivial-core | On how many points?
Let $n \ge 1$. A group $G$ acts faithfully and transitively on some set of $n$ points exactly when it has a subgroup of index $n$ with trivial core.
:::

In one direction, let $G$ act on the cosets of the subgroup. In the other, take the stabiliser of a point. Its cosets correspond to the $n$ points, and its core is the kernel.

::check check-09

## What to take with you

- An action shows a group from outside. Ask first what it does not show: which elements move nothing?
- To find what a transitive action forgets, take one stabiliser and look for normal subgroups of the whole group inside it.
- To find a subgroup that you cannot see at once, close in on it from both sides: with subgroups that contain it, and with subgroups that it contains.

## Problems

::problem x.grp.actions.actions-on-cosets.05

::problem x.grp.actions.actions-on-cosets.02

::problem x.grp.permutations.cayley.09
