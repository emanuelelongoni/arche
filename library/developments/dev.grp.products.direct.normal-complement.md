---
id: dev.grp.products.direct.normal-complement
title: How does one recognise a direct product from inside?
status: draft
commission: from-inside in docs/proposals/levels/designs/direct.yaml
checks: dev.grp.products.direct.normal-complement/checks/
purpose: >-
  For a reader who knows direct products as groups of pairs: which conditions on two subgroups make a group the direct
  product of them, why normality can take the place of commuting, and how a second factor is found from a map.
assumes:
  - {atom: grp.products.direct-product, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.product-formula, capability: apply}
  - {atom: grp.homs.kernel-normal, capability: apply}
  - {atom: grp.zoo.dn, capability: apply}
  - {atom: grp.zoo.q8, capability: read}
---

A regular hexagon has twelve symmetries. Six of them carry [an inscribed triangle][^hexagon] to itself. They form a subgroup $H$, and they do with the triangle what the six symmetries of a triangle do.

[^hexagon]: ![hexagon]
  Three corners of the hexagon form a triangle, and the other three form a second one.

The half-turn $z$ is not among them, since it carries the triangle to the other one. Compose it with the six, and you have the other six symmetries. And $z$ commutes with every symmetry of the hexagon.

So each symmetry can be described by two answers: which of the six is it, and has it been followed by the half-turn? To compose two symmetries, compose the first answers and compose the second answers. The two do not disturb each other. The group is a direct product, though nobody has put it together from two groups.

How can one see such a thing in a group that one is given?

## What we ask for

Let $H$ and $K$ be subgroups of $G$. From them we can form the direct product $H \times K$, the group of all pairs with

$$(h, k)(h', k') = (hh', kk') .$$

We wish that $(h, k) \mapsto hk$ is an isomorphism from $H \times K$ to $G$. This is three wishes at once: the map should respect multiplication, reach every element of $G$, and reach none twice. Let us take them one by one.

:::pause
What does it mean for $H$ and $K$ that the map respects multiplication?
+++
It means $hk \cdot h'k' = hh' \cdot kk'$ for all elements. Cancel $h$ on the left and $k'$ on the right. What remains is $kh' = h'k$. So each element of $K$ must commute with each element of $H$, and this is also enough.
:::

:::atom grp.products.multiplication-homomorphism-iff-commute | The first wish
The map $(h, k) \mapsto hk$ from $H \times K$ to $G$ is a homomorphism exactly when every element of $H$ commutes with every element of $K$.
:::

The second wish says that $HK = G$. For the third we know what to do.

:::atom grp.products.unique-representation-iff-trivial-intersection | The third wish
Each element of $HK$ can be written as $hk$ in only one way exactly when $H \cap K = \lbrace e \rbrace$.
:::

For if $hk = h'k'$, then $h'^{-1}h = k'k^{-1}$ lies in both subgroups. And an element $x \ne e$ in both could be written as $x \cdot e$ and as $e \cdot x$.

## Commuting for free

Of the three conditions the first is the most tedious to test, since one must try each $h$ with each $k$. There is a shorter way.

If $G$ is $H \times K$, then both factors are normal. Conversely, let $H$ and $K$ be normal with $H \cap K = \lbrace e \rbrace$. To see whether $h$ and $k$ commute, look at $hkh^{-1}k^{-1}$. It is $e$ exactly when they do.

:::pause
Put brackets into $hkh^{-1}k^{-1}$ in two ways. In which subgroups does it lie?
+++
As $h \cdot (kh^{-1}k^{-1})$ it is a product of two elements of $H$, because $H$ is normal. As $(hkh^{-1}) \cdot k^{-1}$ it is a product of two elements of $K$, because $K$ is normal. So it lies in $H \cap K$, and it is $e$.
:::

:::atom grp.products.normal-trivial-intersection-commute | Two normal subgroups
If $H$ and $K$ are normal in $G$ and $H \cap K = \lbrace e \rbrace$, then every element of $H$ commutes with every element of $K$.
:::

This is remarkable. Normality speaks about each subgroup by itself, and does not mention the other. If only one of them is normal, half of the argument is lost.

::check check-02

So the condition $H \cap K = \lbrace e \rbrace$ does two things for us. It makes the elements commute, and it makes the expression $hk$ unique.

:::atom grp.products.internal-direct-product | A direct product from inside
Let $H$ and $K$ be normal subgroups of $G$ with $HK = G$ and $H \cap K = \lbrace e \rbrace$. Then $(h, k) \mapsto hk$ is [an isomorphism][^grid] from $H \times K$ to $G$. One says that $G$ is the *internal direct product* of $H$ and $K$, and calls them *direct factors*.

Conversely, every isomorphism from a direct product $A \times B$ to $G$ carries the two factors to such a pair of subgroups.
:::

[^grid]: ![grid]
  The twelve symmetries of the hexagon: above the six of $H$, below each of them followed by the half-turn. The first column is $K = \lbrace e, z \rbrace$.

We now have two descriptions, one with commuting and one with normality.

:::atom grp.products.internal-direct-product-equivalents | Two ways to test
For subgroups $H$ and $K$ of $G$ the following say the same:

- $H$ and $K$ are normal, $HK = G$ and $H \cap K = \lbrace e \rbrace$;
- the elements of $H$ commute with those of $K$, and each element of $G$ is $hk$ in exactly one way;
- $(h, k) \mapsto hk$ is an isomorphism from $H \times K$ to $G$.
:::

Use the first to find a direct product, and the second to compute in one.

::check check-04

In several rows $N$ is normal and $H$ is a complement of it, but $H$ is not normal. It is easy to be deceived by such a pair.

:::atom grp.products.false-dihedral-is-direct | A rotation and a reflection
*"The group $D_n$ of the symmetries of a regular polygon with $n$ corners is isomorphic to $C_n \times C_2$."*

For $n \ge 3$ let $r$ be the rotation by one corner and $s$ a reflection. The rotations are a normal subgroup, the subgroup $\lbrace e, s \rbrace$ meets it only in $e$, and together they fill the group. But $sr = r^{-1}s$, and this is not $rs$.
:::

In the hexagon the second factor is generated by a rotation, the half-turn, and not by a reflection.

## A second factor from a map

Suppose that you know one normal subgroup $N$ and look for another one to go with it. In a direct product $N \times K$ one can forget the second coordinate. This gives a homomorphism $nk \mapsto n$ from $G$ to $N$, and it leaves the elements of $N$ where they are.

:::pause
Turn this around. Let $r \colon G \to N$ be a homomorphism with $r(n) = n$ for every $n$ in $N$. Where would you look for $K$? Can you write any $g$ as $nk$?
+++
In $N \times K$ the elements of $K$ are those that go to $e$. So let $K$ be the kernel of $r$. It is normal.

Given $g$, take $n = r(g)$ and $k = r(g)^{-1}g$. Then $r(k) = r(g)^{-1}r(g) = e$, so $k$ lies in $K$. And if an element of $N$ lies in $K$, it is equal to its image, which is $e$.
:::

:::atom grp.products.retraction-gives-direct-factor | Factors and retractions
Let $N$ be a normal subgroup of $G$. A homomorphism $r \colon G \to N$ with $r(n) = n$ for all $n$ in $N$ is called a *retraction* onto $N$.

There is a retraction onto $N$ exactly when $N$ is a direct factor. The kernels of the retractions are the normal subgroups $K$ with $NK = G$ and $N \cap K = \lbrace e \rbrace$, and each belongs to exactly one retraction.
:::

::check check-07

So a factor may have several partners, or none. And it matters that $N$ is normal.

:::atom grp.products.false-retraction-without-normality | What if $N$ is not normal?
*"If there is a homomorphism $r \colon G \to N$ with $r(n) = n$ for all $n$ in $N$, then the subgroup $N$ is a direct factor of $G$."*

In $S_3$ let $N = \lbrace e, (1\,2) \rbrace$. Send every even permutation to $e$ and every odd one to $(1\,2)$. This is such a map. But $N$ is not normal in $S_3$.
:::

::check check-08

## A group that is no product

All subgroups of the quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ are normal. So one condition is always satisfied. Is $Q_8$ a direct product of two smaller groups?

:::atom grp.products.eg-q8-no-pair | Every subgroup contains $-1$
The group $Q_8$ is not the internal direct product of two subgroups different from $Q_8$. For $i^2 = j^2 = k^2 = -1$, and so every subgroup except $\lbrace 1 \rbrace$ contains $-1$. Two such subgroups never meet only in $1$.
:::

## Three factors

For three subgroups one is tempted to ask that any two of them meet only in $e$.

:::atom grp.abelian.false-pairwise-trivial-intersections | Is it enough to look at pairs?
*"If $H_1$, $H_2$, $H_3$ are subgroups of an abelian group $A$ with $H_1H_2H_3 = A$, and any two of them meet only in $e$, then $A$ is isomorphic to $H_1 \times H_2 \times H_3$."*

Let $A = \lbrace e, x, y, xy \rbrace$ with $x^2 = y^2 = e$, and take the three subgroups [of order two][^three]. The direct product would have eight elements.
:::

[^three]: ![three]
  Three subgroups of order two in a group of order four. Any two of them already generate it.

:::pause
What should one ask instead?
+++
The third subgroup must bring something new. It must meet not only $H_1$ and $H_2$, but the whole product $H_1H_2$, only in $e$. Here $xy$ lies in $H_1H_2$.

If $H_1 \cap H_2 = \lbrace e \rbrace$ and $H_1H_2 \cap H_3 = \lbrace e \rbrace$, we can use the theorem for two factors twice, first for $H_1H_2$ and then for $H_1H_2$ and $H_3$.
:::

## What to take with you

- Take an isomorphism apart into three questions: does it respect multiplication, is everything reached, is anything reached twice? Then find a condition for each.
- To show that two elements commute, look at $hkh^{-1}k^{-1}$ and ask where it can lie. If it lies in two subgroups that have little in common, it has no room.
- To find a second factor, look for a homomorphism onto the first that leaves it in place. Its kernel is the second factor.

## Problems

::problem x.grp.products.internal-direct-product.05

::problem x.grp.products.internal-direct-product.12

::problem x.grp.products.internal-direct-product.13
