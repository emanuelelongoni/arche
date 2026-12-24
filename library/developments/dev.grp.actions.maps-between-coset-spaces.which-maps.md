---
id: dev.grp.actions.maps-between-coset-spaces.which-maps
title: Which maps respect the action?
status: draft
commission: maps in docs/proposals/levels/designs/coset-actions.yaml
purpose: >-
  For a reader who knows that transitive actions are actions on cosets: how all equivariant maps out of a coset space
  are found by looking for fixed points, and what the symmetries of an action are.
assumes:
  - {atom: grp.actions.coset-action, capability: apply}
  - {atom: grp.actions.equivariant-map, capability: apply}
  - {atom: grp.actions.transitive-is-coset-action, capability: apply}
  - {atom: grp.actions.conjugation-on-subgroups, capability: read}
  - {atom: grp.cosets.quotient-group, capability: apply}
---

Number [the corners of a square][^square] $1, 2, 3, 4$ in order. The eight symmetries of the square move the corners. Now look for other permutations of the four corners, whether or not they come from a symmetry: those that commute with every symmetry of the square. That is, it should make no difference whether one first applies the symmetry and then the permutation, or the other way round.

[^square]: ![square]
  The reflection in the dashed line leaves the two dark corners in their places, and exchanges the other two.

There are $24$ permutations and eight symmetries, so one could try them all. But there is a way to see the answer at once.

:::pause
Let $f$ be such a permutation. The reflection in the line through $1$ and $3$ leaves the corner $1$ in its place. What does this say about the corner $f(1)$?
+++
Let $t$ be the reflection. Then $t(f(1)) = f(t(1)) = f(1)$. So $t$ leaves $f(1)$ in its place too, and $f(1)$ is $1$ or $3$.
:::

And once $f(1)$ is known, the rest follows. If a rotation carries $1$ to $2$, it carries $f(1)$ to $f(2)$. So there are at most two such permutations. If $f(1) = 1$, nothing moves. If $f(1) = 3$, every corner goes to the opposite one. This does commute with all symmetries, for they carry opposite corners to opposite corners.

## One value decides

A map $f$ from a set $X$ to a set $Y$ is *equivariant* if $f(g \cdot x) = g \cdot f(x)$ for all $g$ in the group $G$ that acts on both. What we have done with the square works whenever $X$ has a single orbit.

:::atom tech.determine-an-equivariant-map-at-one-point | Look at one point
Let $G$ act transitively on $X$, and in any way on $Y$. Choose a point $x_0$ of $X$.

An equivariant map $f$ is known as soon as $f(x_0)$ is known, for every point of $X$ is some $g \cdot x_0$, and $f(g \cdot x_0) = g \cdot f(x_0)$.

And a point $y$ can be the value $f(x_0)$ exactly when every element that leaves $x_0$ in its place also leaves $y$ in its place.
:::

The last condition is necessary, as with the reflection. Why is it sufficient? We should like to define $f(g \cdot x_0) = g \cdot y$. But the point $g \cdot x_0$ may have another name $g' \cdot x_0$. Then $g^{-1}g'$ leaves $x_0$ in its place. So it also leaves $y$ in its place, and $g \cdot y = g' \cdot y$.

Take for $X$ the cosets of a subgroup $H$, and for $x_0$ the coset $H$. Its stabiliser is $H$. Write $X^H$ for the set of points of a set $X$ that every element of $H$ leaves in their places.

:::atom grp.actions.maps-between-coset-spaces | Maps out of a coset space
Let $H$ be a subgroup of $G$, and let $G$ act on $X$. For every point $x$ in $X^H$ there is exactly one equivariant map $f \colon G/H \to X$ with $f(H) = x$, namely

$$f(gH) = g \cdot x .$$

There are no other equivariant maps. So they correspond to the points in $X^H$.
:::

The name $X^H$ stands for a set of points, and we have found that it is also a set of maps. To look for maps out of $G/H$, look for points that $H$ does not move.

:::pause
Let $X = G/K$ be the cosets of another subgroup. When does $H$ leave the coset $aK$ in its place?
+++
The stabiliser of $aK$ is $aKa^{-1}$. So $H$ must be contained in $aKa^{-1}$. This is the same as $a^{-1}Ha \subseteq K$.
:::

:::atom grp.actions.cosets-fixed-by-a-subgroup | The cosets that a subgroup leaves in place
Let $H$ and $K$ be subgroups of $G$. Every element of $H$ leaves the coset $aK$ in its place exactly when $a^{-1}Ha \subseteq K$.
:::

So there is an equivariant map from $G/H$ to $G/K$ exactly when $H$ is contained in a conjugate of $K$, and the maps are $gH \mapsto gaK$ with $a^{-1}Ha \subseteq K$.

What if we begin at another coset $bH$? Its stabiliser is $bHb^{-1}$, so its image must be a point that $bHb^{-1}$ leaves in its place. This gives the same maps. Only the point at which we read them is another one.

## Rules on a cube

The $24$ rotations of a cube move its corners, its faces and its long diagonals. An equivariant map from corners to diagonals is a rule that chooses a diagonal for every corner, and does so in the same way everywhere on the cube.

:::atom grp.actions.eg-cube-and-its-coset-spaces | What can be assigned to a corner?
Let $v$ be [a corner of the cube][^corner]. Its stabiliser consists of the three rotations about the diagonal through $v$.

- They leave this one diagonal in its place and permute the other three. So there is exactly one rule from corners to diagonals: the diagonal through the corner.
- They leave no face in its place. So there is no rule from corners to faces.
- They leave two corners in their places, $v$ and the opposite corner $-v$. So there are exactly two rules from corners to corners: stay, or go to the opposite corner.
:::

[^corner]: ![corner]
  A corner $v$, the diagonal through it, and the opposite corner. A third of a turn about the diagonal moves every other corner.

:::pause
How many equivariant maps are there from the faces of the cube to the faces? And from the diagonals to the faces?
+++
The rotations that leave a face in its place are the four about the line through its centre. They leave this face and the opposite one in their places, and permute the other four. So there are two maps from faces to faces.

The rotations that carry a given diagonal to itself include a third of a turn about it. This moves every face. So there is no map from diagonals to faces.
:::

## The symmetries of an action

An isomorphism from an action to itself is called an *automorphism* of the action. The automorphisms of $G/H$ form a group $\operatorname{Aut}_G(G/H)$. For the corners of the square it has two elements.

Which cosets $bH$ can be the image of $H$ under an automorphism? An isomorphism does not change stabilisers, so $H$ and $bH$ must have the same stabiliser: $H = bHb^{-1}$. This means that $b$ is in the normaliser $N_G(H)$. And if it is, then the map $gH \mapsto gbH$ is an automorphism, and $gH \mapsto gb^{-1}H$ undoes it.

So we have a map for each $b$ in the normaliser. But look at what happens when we do two of them one after the other.

:::pause
Let $\beta_b(gH) = gbH$. Compute $\beta_b(\beta_c(gH))$. Which of the maps $\beta$ is it?
+++
We get $\beta_b(gcH) = gcbH$, and this is $\beta_{cb}(gH)$. The order of $b$ and $c$ has changed.
:::

The map multiplies on the right, and the last to come stands farthest to the right. To put this in order one uses the inverse.

:::atom grp.actions.automorphisms-of-a-coset-space | The automorphisms of a coset space
Let $H$ be a subgroup of $G$. For $n$ in the normaliser $N_G(H)$ let

$$\alpha_n(gH) = gn^{-1}H .$$

Then $\alpha_n$ is an automorphism of the action on $G/H$, and every automorphism is of this form. The map $n \mapsto \alpha_n$ is a homomorphism with kernel $H$. So

$$\operatorname{Aut}_G(G/H) \cong N_G(H)/H .$$
:::

:::atom grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser | What is left to check
We have seen that all automorphisms are of this form, with $n = b^{-1}$. Now

$$\alpha_n(\alpha_m(gH)) = gm^{-1}n^{-1}H = g(nm)^{-1}H = \alpha_{nm}(gH) .$$

So $n \mapsto \alpha_n$ is a homomorphism. If $\alpha_n$ is the identity, then $n^{-1}H = H$, and $n$ is in $H$. Conversely, for $n$ in $H$ we have $gn^{-1}H = gH$ for every $g$. So the kernel is $H$. The rest is the first isomorphism theorem.
:::

The quotient $N_G(H)/H$ is a group because $H$ is normal in its normaliser. Here one sees what this group *does*: it moves the cosets of $H$, and it consists of all the ways to do so that respect the action of $G$.

:::pause
Let $S_3$ move the numbers $1, 2, 3$. What are the automorphisms of this action? Look for the points that the stabiliser of $3$ leaves in their places.
+++
The stabiliser of $3$ is $\lbrace e, (1\,2) \rbrace$, and it leaves only $3$ in its place. So the identity is the only automorphism. Correspondingly, the subgroup $\lbrace e, (1\,2) \rbrace$ is its own normaliser in $S_3$.
:::

Is every equivariant map from $G/H$ to itself an automorphism? The maps come from all $b$ with $b^{-1}Hb \subseteq H$, the automorphisms from those with $b^{-1}Hb = H$. If $H$ is finite, the two conditions are the same, since $b^{-1}Hb$ has as many elements as $H$. In general they are not.

Let $G$ consist of the maps $x \mapsto 2^kx + c$ of the real numbers, with $k$ a whole number and $c$ a fraction whose denominator is a power of $2$. Let $H$ be the group of all $x \mapsto x + m$ with a whole number $m$, and let $b(x) = x/2$. Then $b^{-1}Hb$ consists of all $x \mapsto x + 2m$. It is contained in $H$, but smaller. The equivariant map $gH \mapsto gbH$ is not injective.

## Normal subgroups

If $H$ is normal, then the normaliser is all of $G$. One can see this on the cosets.

:::atom grp.actions.normality-on-the-coset-space | How to see that $H$ is normal
Let $G$ move the left cosets of its subgroup $H$. The following say the same.

- $H$ is normal in $G$.
- Every element of $H$ leaves every coset of $H$ in its place.
- The kernel of the action is $H$.
- All cosets have the same stabiliser.
:::

In this case $\operatorname{Aut}_G(G/H)$ is a copy of $G/H$, and it carries every coset to every other. So all points look alike, not only for the group that acts, but also for the symmetries of the action. At the other end is $S_3$ on three points, where the action has no symmetry at all except the identity.

## What to take with you

- To find all maps that respect a transitive action, choose one point and ask where it may go. It may go to any point that its stabiliser does not move.
- To show that there is no such map, find an element that leaves a point of the first set in its place and moves every point of the second.
- A count of fixed points is a count of maps. Ask which of the two is easier to see.
- When multiplication on the right turns the order round, use the inverse.

## Problems

::problem x.grp.actions.actions-on-cosets.13

::problem x.grp.actions.actions-on-cosets.12
