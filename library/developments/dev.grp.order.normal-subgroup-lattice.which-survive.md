---
id: dev.grp.order.normal-subgroup-lattice.which-survive
title: Which families of subgroups are closed under intersection and join?
status: draft
commission: families in docs/proposals/levels/designs/subgroups.yaml
purpose: >-
  For a reader who knows normal subgroups, the index and homomorphisms: which properties pass from two subgroups to their
  intersection and to the subgroup that they generate, how to prove it without looking at products, and what a
  homomorphism does to intersections and joins.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.foundations.check-on-generators, capability: apply}
  - {atom: grp.foundations.join-is-products-from-the-union, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.index, capability: apply}
  - {atom: grp.homs.preimage-of-subgroup, capability: apply}
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.zoo.d4, capability: read}
---

Two subgroups $H$ and $K$ of a group have a certain property. What about their intersection $H \cap K$, and what about their *join* $H \vee K$, the subgroup that they generate?

Take these four properties: to be *normal*, to be of *finite index*, to be *finite*, to be *abelian*.

For the intersection all looks well. It lies in $H$, and what is smaller should not be worse. For the join one has to be careful, since new elements appear, and there may be many of them.

:::write guess short | A guess
For each of the four properties: if $H$ and $K$ have it, does $H \cap K$ have it, and does $H \vee K$? For which do you know a proof at once, and which ones worry you?
:::

## Carried onto itself

A subgroup $H$ of $G$ is normal if $gHg^{-1} = H$ for all $g$ in $G$. The map $x \mapsto gxg^{-1}$ is an *automorphism* of $G$, that is, an isomorphism from $G$ to itself. So we can ask more generally. Let a set of automorphisms $\alpha$ of $G$ be given, and look at the subgroups with $\alpha(H) = H$ for each of them.

For the intersection of $H$ and $K$ there is little to do. An automorphism is a bijection, so $\alpha(H \cap K) = \alpha(H) \cap \alpha(K) = H \cap K$.

:::pause
The join consists of long products. Can one show $\alpha(H \vee K) \subseteq H \vee K$ without writing any? Think of the elements $x$ of $G$ for which $\alpha(x)$ lies in $H \vee K$.
+++
These elements form a subgroup, the preimage of $H \vee K$. It contains $H$, since $\alpha(H) = H$, and it contains $K$. So it contains $H \vee K$.
:::

The inverse of $\alpha$ also carries $H$ and $K$ onto themselves. So $\alpha^{-1}(H \vee K) \subseteq H \vee K$ as well, and the two inclusions give equality. Nothing in this depends on there being only two subgroups.

:::atom grp.order.fixed-subgroups-complete-sublattice | Carried onto themselves
Let a set of automorphisms of $G$ be given, and consider the subgroups $H$ with $\alpha(H) = H$ for each $\alpha$ in the set. Intersections and joins of any number of such subgroups are again such subgroups.
:::

:::atom grp.order.normal-subgroup-lattice | Normal subgroups
Intersections and joins of any number of normal subgroups of $G$ are normal. The join of two normal subgroups $M$ and $N$ is the set $MN$ of all products $mn$.
:::

For the last sentence, $nm = (nmn^{-1})n$ is again an element of $M$ times an element of $N$. So in a long product all factors from $M$ can be moved to the front. For this we used only that $M$ is normal. That $N$ is a subgroup was enough.

Being smaller was not the reason for the intersection. A subgroup of a normal subgroup need not be normal in $G$.

::drills carried

## Finite index

The *index* $[G : H]$ is the number of left cosets of $H$ in $G$. For the join the question is easy this time: $H \vee K$ contains $H$, and a larger subgroup has fewer cosets or as many. It is the intersection that needs an argument.

Send the coset $g(H \cap K)$ to the pair $(gH, gK)$. This does not depend on the choice of $g$ in its coset, because $H \cap K$ lies in $H$ and in $K$.

:::pause
Why does this say that $[G : H \cap K] \le [G : H]\,[G : K]$?
+++
If $gH = g'H$ and $gK = g'K$, then $g^{-1}g'$ lies in $H$ and in $K$. So $g(H \cap K) = g'(H \cap K)$. [Different cosets go to different pairs][^pairs], and there are only $[G : H]\,[G : K]$ pairs.
:::

[^pairs]: ![pairs]
  $G = \mathbb{Z}$, with $H$ the multiples of $4$ and $K$ the multiples of $6$. The columns are the cosets of $H$, the rows those of $K$. A number $n$ stands for its coset of $H \cap K$, a hollow dot for an empty place.

:::atom grp.order.finite-index-sublattice | Finite index
If $H$ and $K$ have finite index in $G$, then so do $H \cap K$ and $H \vee K$. And $[G : H \cap K] \le [G : H]\,[G : K]$.
:::

::live grp-order/own-index

The index of $H \cap K$ is also a multiple of $[G : H]$, for each coset of $H$ consists of $[H : H \cap K]$ cosets of $H \cap K$. In the same way it is a multiple of $[G : K]$.

All this goes on to three, four, and any finite number of subgroups. For infinitely many it can fail.

:::atom grp.order.false-finite-index-intersections.witness | Infinitely many
For each prime $p$ the multiples of $p$ have index $p$ in $\mathbb{Z}$. The intersection of all these subgroups is $\lbrace 0 \rbrace$, and its index is infinite.
:::

The intersection is so small because an integer other than $0$ has only finitely many prime divisors.

A subgroup of finite index need not be normal. In the group $S_3$ of the permutations of three things, the exchange of two of them generates such a subgroup. But there is always a normal one of finite index inside it. Let $H$ have $n$ left cosets. Each $g$ in $G$ permutes them, by $xH \mapsto gxH$. Sending $g$ to this permutation is a homomorphism from $G$ to the group of permutations of $n$ things.

:::pause
Look at its kernel $N$. Why does $N$ lie in $H$, and why is its index finite?
+++
An element $g$ of $N$ leaves all cosets where they are, also $H$ itself. So $gH = H$, and $g$ lies in $H$. By the isomorphism theorem $G/N$ is isomorphic to a group of permutations of $n$ things. So $[G : N]$ divides $n!$, by Lagrange's theorem.
:::

::drills finite-index

## Finite, and abelian

A subgroup of a finite group is finite, and a subgroup of an abelian group is abelian. So these two properties pass to the intersection. If one of $H$ and $K$ is normal, then $H \vee K = HK$, as we saw. For finite $H$ and $K$ this has at most $|H|\,|K|$ elements.

But in general there are long products $h_1k_1h_2k_2 \cdots$, and nothing makes them short. Reflect the real line at $0$, and then at $\tfrac12$. The point $x$ goes to $-x$, and then to $1 - (-x) = x + 1$.

:::atom grp.foundations.false-join-of-finite-subgroups-finite.witness | Two reflections
The reflections $x \mapsto -x$ and $x \mapsto 1 - x$ of the real line each generate a subgroup with two elements. The join of the two contains [all shifts][^walk] $x \mapsto x + n$ with $n$ in $\mathbb{Z}$, and so it is infinite.
:::

[^walk]: ![walk]
  The light point is reflected at $0$ (arcs above the line) and at $\tfrac12$ (arcs below), in turn. It never comes back to its place.

The join of two abelian subgroups need not be abelian. In $S_3$ the exchanges $(1\,2)$ and $(1\,3)$ each generate a subgroup with two elements, and together they generate all of $S_3$. Perhaps it helps if both are also normal?

:::pause no
Let $r$ be the rotation of a square by a quarter turn, and $s$ a reflection. Let $M = \langle r \rangle$ and $N = \lbrace e, r^2, s, r^2s \rbrace$. Both are abelian, and both are normal in the group of the eight symmetries, since they have index $2$. Is their join abelian?
+++
The join contains $r$ and $s$, and $sr = r^{-1}s$ is not $rs$. The two subgroups are abelian, but an element of the one need not commute with an element of the other.
:::

:::atom grp.order.false-join-of-normal-abelian.witness | Two abelian normal subgroups
In the group of the eight symmetries of a square there are two abelian normal subgroups with four elements whose join is the whole group. This is not abelian.
:::

::live grp-foundations/two-subgroups show=kept group=3

:::recall guess
Which of your eight answers would you change? [Here they all are][^table].
:::

[^table]: ![table]
  A dark dot: if two subgroups have the property, then so has their intersection, or their join. A hollow dot: this may fail.

::drills finite-and-abelian

## Along a homomorphism

Let $f$ be a homomorphism from $G$ to $G'$. It carries a subgroup $A$ of $G$ to its image $f(A)$. And it brings a subgroup $B$ of $G'$ back to its preimage $f^{-1}(B)$. The two are tied together by a sentence that is almost too simple.

:::atom grp.order.maps-induced-on-subgroups | Image and preimage
For subgroups $A$ of $G$ and $B$ of $G'$,
$$f(A) \subseteq B \quad \text{if and only if} \quad A \subseteq f^{-1}(B) .$$
:::

Both sides say that $f(a)$ lies in $B$ for each $a$ in $A$. What is it good for? Let $A_1$ and $A_2$ be subgroups of $G$. The join $A_1 \vee A_2$ is described by what contains it: a subgroup contains $A_1 \vee A_2$ if and only if it contains $A_1$ and $A_2$.

:::pause
Use this to show that $f(A_1 \vee A_2) = f(A_1) \vee f(A_2)$. Which subgroups $B$ of $G'$ contain the left side, and which the right side?
+++
$B$ contains $f(A_1 \vee A_2)$ if and only if $f^{-1}(B)$ contains $A_1 \vee A_2$, so if and only if it contains $A_1$ and $A_2$. This says that $B$ contains $f(A_1)$ and $f(A_2)$, or in other words $f(A_1) \vee f(A_2)$. So the same subgroups contain the left and the right side. Take for $B$ each of the two sides in turn, and each contains the other.
:::

In the same way $f^{-1}(B_1 \cap B_2) = f^{-1}(B_1) \cap f^{-1}(B_2)$ for subgroups $B_1$ and $B_2$ of $G'$. So images fit with joins, and preimages with intersections.

:::pause no
Is $f(A_1 \cap A_2)$ always equal to $f(A_1) \cap f(A_2)$?
+++
Take the pairs of residues modulo $2$, and $f(x, y) = x$. Let $A_1$ be generated by $(1, 0)$ and $A_2$ by $(1, 1)$. They have only $(0, 0)$ in common. But [both images][^shadow] are everything, and so is the intersection of the images. An element of $f(A_1) \cap f(A_2)$ comes from $A_1$ and also from $A_2$, but it may come from two different elements.
:::

[^shadow]: ![shadow]
  The four pairs above, and their images below. The dark dots are the elements $(1, 0)$ of $A_1$ and $(1, 1)$ of $A_2$. They have the same image.

::drills along-a-homomorphism

## What to take with you

- Normal subgroups, and subgroups carried onto themselves by given automorphisms, are closed under intersections and joins of any number.
- Subgroups of finite index are closed under joins, and under intersections of finitely many. The index of $H \cap K$ is at most the product of the indices.
- Finite subgroups and abelian ones are closed under intersections. The join of two of them may be infinite, or not abelian.
- To show that something holds for a join, try first without products. Show that the elements for which it holds form a subgroup, and that this contains both parts.

:::write whole-proof proof | Two proofs from memory
(a) Let $\alpha$ be an automorphism of $G$, and let $H$ and $K$ be subgroups with $\alpha(H) = H$ and $\alpha(K) = K$. Prove that $\alpha(H \vee K) = H \vee K$.

(b) Let $H$ and $K$ have finite index in $G$. Prove that $H \cap K$ has finite index in $G$.
+++ hint
In (a) look at the preimage of $H \vee K$ under $\alpha$. In (b) send a coset of $H \cap K$ to a pair of cosets.
+++
(a) Let $J = H \vee K$. The set $\alpha^{-1}(J)$ of all $x$ with $\alpha(x) \in J$ is a subgroup. It contains $H$, because $\alpha(H) = H \subseteq J$, and in the same way $K$. So it contains $J$, and this says $\alpha(J) \subseteq J$. The automorphism $\alpha^{-1}$ also carries $H$ and $K$ onto themselves, so $\alpha^{-1}(J) \subseteq J$. Apply $\alpha$: this gives $J \subseteq \alpha(J)$. So $\alpha(J) = J$.

(b) Send $g(H \cap K)$ to $(gH, gK)$. This does not depend on the choice of $g$ in its coset, because $H \cap K$ lies in $H$ and in $K$. If $(gH, gK) = (g'H, g'K)$, then $g^{-1}g'$ lies in $H$ and in $K$, so $g(H \cap K) = g'(H \cap K)$. So different cosets of $H \cap K$ go to different pairs. There are only finitely many pairs, and so only finitely many cosets.
:::

## Problems

In the first problem subgroups are carried along the map from $G$ to $G/N$. We write $\operatorname{Sub}(G)$ for the set of all subgroups of $G$. It is known that $H \mapsto H/N$ is a bijection from the subgroups that contain $N$ to all subgroups of $G/N$. This is called the *correspondence theorem*.

::problem x.grp.order.subgroup-lattice.05

The second asks which other families are closed. A statement is true if it holds for every group $G$ and every subgroup $L$.

::problem x.grp.order.subgroup-lattice.02
