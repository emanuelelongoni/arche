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
raised: 2026-12-27
mathematics-changed: no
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

We looked at the splittings one by one. The action is transitive, however, and so it is known from the stabiliser of a single point. It should be possible to find the four elements there.

## The elements that move nothing

Let a group $G$ act on a set $X$. The elements that leave every point in its place form the *kernel* of the action. If it contains only $e$, then nothing is forgotten, and the action is called *faithful*.

:::atom grp.actions.kernel-is-intersection-of-stabilisers | The kernel of an action
The kernel is the intersection of the stabilisers of all points. It is a normal subgroup of $G$.
:::

It is normal because an action is a homomorphism from $G$ to the permutations of $X$, and this is its kernel.

Now let $G$ act on the cosets of a subgroup $H$.

:::write guess line
An element of $H$ leaves the coset $H$ in its place, for $hH = H$. Guess: does it leave the other cosets of $H$ in their places as well? Always, never, or sometimes?
:::

Let us try it with $H = \lbrace e, (1\,2) \rbrace$ in $S_3$.

::drills one-coset-stays

:::atom grp.actions.false-kernel-of-coset-action-is-h | Whatever lies in $H$ moves nothing?
*"The kernel of the action on the cosets of $H$ is $H$."*

The elements of $H$ leave the coset $H$ in its place. They may well move the others. With $H = \lbrace e, (1\,2) \rbrace$ in $S_3$ the element $(1\,2)$ lies in $H$, and it [moves two of the three cosets][^stays]. So the kernel need not be one of the stabilisers. Here it is smaller than each of them.
:::

[^stays]: ![one-stays]
  What $(1\,2)$ does to the three cosets of $\lbrace e, (1\,2) \rbrace$.

The stabiliser of the coset $xH$ is $xHx^{-1}$. So the kernel consists of the elements that lie in every conjugate of $H$.

## The largest normal subgroup inside

What sort of subgroup is the intersection of all conjugates? It lies in $H$, which is one of the conjugates. And it is normal, since it is a kernel. But there may be other normal subgroups of $G$ inside $H$.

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

So we know the kernel of every transitive action. Such an action is isomorphic to the action on the cosets of a stabiliser $H = G_x$, and an isomorphism does not change which elements move nothing. So its kernel is the core of $G_x$, for any one point $x$.

:::aloud
$xHx^{-1}$ | x H x inverse, a conjugate of H
$n!$ | n factorial
:::

Why look at the core at all, and not only at the kernel? The kernel is found by watching points. The core is found inside the group, and no point is needed. That the two agree lets us use whichever is easier.

The core has two descriptions, and they work from two sides. Each conjugate that you intersect with $H$ can only make the result smaller or leave it as it is, and the core is contained in it. Each normal subgroup that you see inside $H$ is contained in the core. When the two meet, you have found it.

::drills inside

::live grp-actions/own-cosets show=forgets

Let us go back to the splittings, and find the four elements from one splitting only.

:::atom grp.actions.eg-s4-on-cosets-of-d4 | Four elements out of eight
The three splittings form one orbit, so $24/3 = 8$ permutations carry the splitting $13|24$ to itself. They form the subgroup

$$\begin{aligned} H = \lbrace\, & e,\ (1\,2\,3\,4),\ (1\,3)(2\,4),\ (1\,4\,3\,2), \\ & (1\,3),\ (2\,4),\ (1\,2)(3\,4),\ (1\,4)(2\,3) \,\rbrace . \end{aligned}$$

The four elements $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ form a subgroup $V$ of $H$, for the product of two of the last three is the third. It is normal in $S_4$, because a conjugate of a permutation has cycles of the same lengths, and $V$ contains all products of two disjoint transpositions. So $V$ lies in the core.

The core [cannot be larger][^between]. By Lagrange's theorem its order is a multiple of $4$ and divides $8$, so otherwise it would be $H$. But $H$ itself is not normal in $S_4$: conjugating $(1\,2\,3\,4)$ by $(1\,2)$ gives $(1\,3\,4\,2)$, which is not in $H$. So the core is $V$.
:::

[^between]: ![between]
  The subgroups with their orders, and beside each line the index. The light dot is the core of $H$.

The other two splittings were not needed. Had we used them, we would have intersected [three subgroups with eight elements each][^petals].

[^petals]: ![petals]
  The stabilisers of the three splittings. Each dot is a permutation. Each stabiliser has eight elements, and any two of them share the same four. These are the elements of $V$.

::drills pinched

## Two ends

The core lies between $\lbrace e \rbrace$ and $H$. When is it all of $H$? If $H$ is normal, then $H$ is itself the largest normal subgroup inside $H$. And if the core is $H$, then $H$ is normal, since the core is. So for normal subgroups, and for no others, the claim that we refuted is true.

:::recall guess
This is what you guessed. What decides between “always” and “not always”?
:::

At the other end the core is $\lbrace e \rbrace$, and nothing is forgotten. This can happen although $H$ has other elements, as we saw in $S_3$. It certainly happens when $H$ itself is $\lbrace e \rbrace$. Then each coset $x\lbrace e \rbrace$ has the single element $x$. So the points are [the elements of $G$][^triangles], and $g$ carries $x$ to $gx$. That different elements act differently can be seen without any cosets.

[^triangles]: ![two-triangles]
  $S_3$ moves its own six elements. This is what $(1\,2\,3)$ does to them, by multiplication on the left. Products are read from right to left.

:::pause
Let $\lambda(g)$ be the permutation $x \mapsto gx$ of the set $G$. Somebody tells you the permutation, but not $g$. How do you find $g$?
+++
Ask where $e$ goes. It goes to $ge = g$. So $g \mapsto \lambda(g)$ is injective. It is also a homomorphism, since $g(kx) = (gk)x$, and so $G$ is isomorphic to its image.
:::

:::atom grp.permutations.cayley | Cayley's theorem
Every group $G$ is isomorphic to a group of permutations of some set. One can take the set $G$ itself, and let $g$ act by $x \mapsto gx$.

A group with $n$ elements is isomorphic to a subgroup of $S_n$.
:::

So the group axioms, which mention no set that is moved, describe nothing but groups of permutations, up to isomorphism.

We have two proofs. In one, the theorem is the end $H = \lbrace e \rbrace$ of a statement about all subgroups. In the other, one looks at where $e$ goes. They rest on the same fact: only $e$ leaves the point $e$ in its place. The second proof uses it directly, without cosets and the core, and so it is shorter. The first also covers the cosets of larger subgroups.

::drills cayley

## What is left

Two elements $g$ and $g'$ move the points in the same way exactly when $g^{-1}g'$ moves nothing, that is, when they lie in the same coset of the kernel. So one can let the cosets of the kernel act instead.

:::atom grp.actions.quotient-acts-faithfully | The group that is seen
Let $G$ act on $X$ with kernel $K$. Then $G/K$ acts on $X$ by $(gK) \cdot x = g \cdot x$, and this action is faithful.

If $X$ has $n$ points, then $[G : K]$ is finite and divides $n!$.
:::

The last statement is Lagrange's theorem in the group of all permutations of $X$, which has $n!$ elements and contains a copy of $G/K$.

For the splittings, $S_4/V$ has $24/4 = 6$ elements and acts faithfully on three points. There are only six permutations of three points. So [all of them occur][^six], and $S_4/V$ is a copy of $S_3$.

[^six]: ![six-ways]
  The $24$ elements of $S_4$ in the six cosets of $V$. Below, the six permutations of the splittings. The elements of one coset all act as the same permutation.

::drills seen

::live grp-actions/own-cosets show=seen

Cayley's theorem uses as many points as the group has elements. Often one can do with fewer. Let us keep the single orbit, and ask which numbers of points are possible.

:::atom grp.actions.faithful-transitive-iff-trivial-core | On how many points?
Let $n \ge 1$. A group $G$ acts faithfully and transitively on some set of $n$ points exactly when it has a subgroup of index $n$ with trivial core.
:::

In one direction, let $G$ act on the cosets of the subgroup. In the other, take the stabiliser of a point. Its cosets correspond to the $n$ points, and its core is the kernel, which is $\lbrace e \rbrace$.

::drills on-how-many-points

## What to take with you

- An action shows a group from outside. Ask first what it does not show: which elements move nothing?
- To find what a transitive action forgets, take one stabiliser and look for the largest normal subgroup of the whole group inside it.
- To find a subgroup that you cannot see at once, close in on it from both sides: with subgroups that contain it, and with subgroups that it contains.

:::write whole-proof proof | The theorem from memory
Let $H$ be a subgroup of $G$, and let $K$ be the set of all $g$ in $G$ that leave every left coset of $H$ in its place. Prove that $K$ is a normal subgroup of $G$, that it lies in $H$, and that it contains every normal subgroup of $G$ that lies in $H$.
+++ hint
For the first part, find a homomorphism. For the second, look at one coset. For the third, write $nx = x(x^{-1}nx)$.
+++
Each $g$ permutes the cosets by $xH \mapsto gxH$, and to act by $gk$ is to act by $k$ and then by $g$. So this is a homomorphism from $G$ to the permutations of the cosets. Its kernel is $K$. So $K$ is a normal subgroup.

If $g$ lies in $K$, then $gH = H$, and so $g$ lies in $H$.

Let $N$ be a normal subgroup of $G$ that lies in $H$, let $n$ be in $N$, and let $xH$ be any coset. Then $x^{-1}nx$ lies in $N$, and so in $H$. Hence $nxH = x(x^{-1}nx)H = xH$. So $n$ leaves every coset in its place, and it lies in $K$.
:::

## Problems

In the problems $G/H$ is the set of the left cosets of $H$, whether $H$ is normal or not. To *fix* a coset is to leave it in its place. We write $\mathrm{Sym}(G)$ for the group of all permutations of the set $G$.

::problem x.grp.actions.actions-on-cosets.05

::problem x.grp.actions.actions-on-cosets.02

::problem x.grp.permutations.cayley.09
