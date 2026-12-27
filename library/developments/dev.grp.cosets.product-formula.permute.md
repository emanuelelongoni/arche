---
id: dev.grp.cosets.product-formula.permute
title: When do two subgroups permute?
status: draft
commission: permute in docs/proposals/levels/designs/fibres.yaml
purpose: >-
  For a reader who knows when a product of two subgroups is a subgroup, and what a normal subgroup is: what the equality
  of the two products says and does not say, how a subgroup between two others splits, and how near to normality
  permuting comes.
raised: 2026-12-27
assumes:
  - {atom: grp.cosets.product-is-subgroup, capability: apply}
  - {atom: grp.cosets.product-formula, capability: apply}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
---

Two mirrors stand upright and meet along an edge. Reflect something in the first and then in the second. The result is a rotation, by twice the angle between the mirrors. Reflect in the other order, and it turns by the same angle the other way.

Let the mirrors be axes of a square, with the corners $1, 2, 3, 4$ in order. Its eight symmetries form the group $D_4$. Write $r = (1\,2\,3\,4)$ for the quarter turn and $s = (2\,4)$ for the reflection in one diagonal. The reflection $sr = (1\,4)(2\,3)$ has an axis at [half a right angle][^mirrors] to it. We multiply from right to left, so $s \cdot sr = r$, but $sr \cdot s = r^{-1}$. For the subgroups $H = \lbrace e, s \rbrace$ and $K = \lbrace e, sr \rbrace$ this gives

$$HK = \lbrace e, s, sr, r \rbrace, \qquad KH = \lbrace e, s, sr, r^{-1} \rbrace .$$

[^mirrors]: ![mirrors]
  On the left the axes of $s$ and $sr$. On the right the axes of $s$ and $sr^2$, which stand at a right angle.

These are different sets. If the axes stand at a right angle, as for $s$ and $sr^2 = (1\,3)$, both orders give the half turn, for a half turn to the left is a half turn to the right. So with $K' = \lbrace e, sr^2 \rbrace$ we have $HK' = K'H$.

So the two products are sometimes equal. When, and what is it good for?

## An equation between sets

We say that $H$ and $K$ *permute* if $HK = KH$. This does not say that $hk = kh$. It says that every $hk$ is some $k'h'$, where $h'$ and $k'$ may be different from $h$ and $k$.

:::atom grp.cosets.product-is-subgroup | Permuting and subgroups
Let $H$ and $K$ be subgroups of $G$. Then $HK = KH$ exactly when $HK$ is a subgroup of $G$.
:::

If $HK$ is a subgroup, it contains the inverse of each of its elements, and $(hk)^{-1} = k^{-1}h^{-1}$. So taking inverses maps $HK$ onto itself, and it maps $HK$ onto $KH$. Conversely, if $HK = KH$, then a product of two elements of $HK$ is $h(kh_1)k_1 = h(h_2k_2)k_1$, and this is in $HK$ again. The inverses lie in $KH$, which is $HK$.

It is then the smallest subgroup that contains $H$ and $K$, since each such subgroup contains all products $hk$.

In $D_4$ let $R = \lbrace e, r, r^2, r^{-1} \rbrace$ be the rotations. Then $s$ does not commute with $r$, but $sr = r^{-1}s$. So a rotation can pass $s$ if it is changed on the way, and $H$ permutes with $R$.

:::atom grp.cosets.permutable-subgroups | Enough for permuting
Let $H$ and $K$ be subgroups of $G$. If $hK = Kh$ for every $h$ in $H$, then $HK = KH$. So $H$ and $K$ permute if one of them is normal in $G$.
:::

For $HK$ is the union of the sets $hK$, and $KH$ the union of the $Kh$. If $K$ is normal, then $hK = Kh$. If $H$ is normal, exchange the letters.

::drills sets-not-elements

::live grp-cosets/own-pair show=orders begin=2

:::pause
Is this also necessary? In $S_4$ take the $8$ symmetries $D$ of the square and the $6$ permutations $S$ that leave $4$ in place. Two elements are common to both, $e$ and $(1\,3)$. Do $D$ and $S$ permute? And is $hS = Sh$ for $h = (1\,2\,3\,4)$?
+++
The number of products is $8 \cdot 6 / 2 = 24$, in either order. So $DS = S_4 = SD$, and they permute.

But $hS$ contains the permutations that send $4$ to $1$, and $Sh$ those that send $3$ to $4$. These are different sets. So the unions agree, although their pieces do not.
:::

## A subgroup in between

Suppose that $G = HK$, so that every element is a product $hk$. Let $L$ be a subgroup that contains $H$. Are the elements of $L$ products of the same kind, with both factors in $L$?

It is no harder to ask this for any $x$ that lies both in $HK$ and in $L$. Write $x = hk$. Here $h$ lies in $H$, and so in $L$. Then $k = h^{-1}x$ [lies in $L$ too][^band].

[^band]: ![band]
  $HK$ as a grid, drawn for the case $H \cap K = \lbrace e \rbrace$. In each column $k$ is fixed. A subgroup $L$ in $HK$ that contains $H$ consists of whole columns.

:::atom grp.cosets.dedekind-law | Dedekind's law
Let $H$, $K$ and $L$ be subgroups of $G$ with $H \le L$. Then

$$H(K \cap L) = HK \cap L .$$
:::

:::pause
We have just shown that the right side lies in the left side. Show the other half. Then say where $H \le L$ was used.
+++
Let $x = hk$ with $h \in H$ and $k \in K \cap L$. Then $x$ lies in $HK$. And $h$ and $k$ both lie in $L$, so $x$ does too.

$H \le L$ was used in both halves, to know that $h$ lies in $L$.
:::

Neither side need be a subgroup, and nothing has to permute. The law is about sets.

::drills dedekind

:::atom grp.cosets.dedekind-intermediate | A factorisation is passed on
Let $H \le L$, and let $L$ be contained in $HK$. Then $L = H(K \cap L)$. This holds for every $L$ that contains $H$ if $G = HK$.
:::

If in addition $H \cap K = \lbrace e \rbrace$, then $H$ and $K \cap L$ have only $e$ in common. So the parts of $L$ fit together as those of $G$ do.

:::pause
Find $H$, $K$ and $L$ among the subgroups of $D_4$ for which $H(K \cap L) \neq HK \cap L$. The two mirrors from the beginning will do for $H$ and $K$.
+++
We need an $L$ that does not contain $H = \lbrace e, s \rbrace$. We know that $HK = \lbrace e, s, sr, r \rbrace$ contains $r$. So let $L$ be the rotations $R$. Then $HK \cap L = \lbrace e, r \rbrace$. But $K \cap L = \lbrace e \rbrace$, so $H(K \cap L) = \lbrace e, s \rbrace$.
:::

::live grp-cosets/own-pair show=third begin=2

## The law in the integers

In $\mathbb{Z}$ the subgroups are the multiples of one number. Sums are given by the greatest common divisor, $a\mathbb{Z} + b\mathbb{Z} = \gcd(a, b)\mathbb{Z}$, and intersections by the least common multiple.

:::atom grp.cosets.eg-gcd-lcm-law-in-z | An identity of numbers
Let $a$, $b$ and $c$ be positive integers, and let $c$ divide $a$. Then

$$\gcd(a, \mathrm{lcm}(b, c)) = \mathrm{lcm}(\gcd(a, b), c) .$$
:::

This is Dedekind's law for $H = a\mathbb{Z}$, $K = b\mathbb{Z}$ and $L = c\mathbb{Z}$. For $a = 24$, $b = 18$ and $c = 4$ both sides are $12$.

One can see it for each prime by itself. Let the prime occur $\alpha$ times in $a$, $\beta$ times in $b$ and $\gamma$ times in $c$. The gcd takes the smaller number, the lcm the larger one, and $\gamma \le \alpha$ since $c$ divides $a$. Then both sides say: take $\beta$, but if it lies outside the interval from $\gamma$ to $\alpha$, [push it to the nearest end][^clamp].

[^clamp]: ![clamp]
  The dark dot is $\min(\alpha, \max(\beta, \gamma))$, and also $\max(\min(\alpha, \beta), \gamma)$. It does not matter which end one looks at first.

::drills push-to-the-end

The same can be said of subgroups. $H$ and $L$ are the ends of an interval, and $K$ is brought into it in two steps. To multiply by $H$ brings it above $H$, and to intersect with $L$ brings it below $L$. The law says that the order of the two steps does not matter.

## Products and joins

The subgroups of $G$ are ordered by inclusion. Two of them have a largest subgroup inside both, $H \cap K$, and a smallest one around both, their *join* $\langle H, K \rangle$. It would be pleasant to have Dedekind's law with joins in place of products.

:::aloud
$\langle H, K \rangle$ | the subgroup generated by H and K, or their join
:::

*If $H \le L$, then $\langle H, K \cap L \rangle = \langle H, K \rangle \cap L$.* This is false in general, and the two mirrors show it.

:::atom grp.cosets.eg-pentagon-in-d4 | Five subgroups of $D_4$
Besides $\lbrace e \rbrace$ and $D_4$, take $H = \lbrace e, s \rbrace$, $K = \lbrace e, sr \rbrace$ and $L = \lbrace e, s, r^2, sr^2 \rbrace$. Then $H$ lies in $L$, and $K$ meets both only in $e$. The join of $K$ with $H$ is $D_4$, and so is the join with $L$.
:::

Here $\langle H, K \cap L \rangle = H$, but $\langle H, K \rangle \cap L = L$. The inclusions form a [pentagon][^pentagon].

[^pentagon]: ![pentagon]
  Seen from $K$, the subgroups $H$ and $L$ look the same: the same intersection with $K$ and the same join.

The join is larger than the product here. If $H$ and $K$ permute, this cannot happen.

:::atom grp.cosets.modular-identity-for-permuting-subgroups | The law for joins
Let $H \le L$, and let $HK = KH$. Then $H$ and $K \cap L$ permute, and

$$\langle H, K \cap L \rangle = \langle H, K \rangle \cap L .$$
:::

:::pause
Prove it from Dedekind's law. Begin with the question which of the sets are subgroups.
+++
As $H$ and $K$ permute, $HK$ is a subgroup, and so $HK = \langle H, K \rangle$. Then $HK \cap L$ is a subgroup too. By Dedekind's law it is $H(K \cap L)$. So this product is a subgroup. Hence its factors permute, and it is their join.
:::

::drills enough-for-joins

With products instead of joins there is no pentagon. Two subgroups $H < L$ differ in their intersection with $K$ or in their product with it.

:::atom grp.cosets.dedekind-cancellation | Cancelling $K$
Let $H \le L$. If $H \cap K = L \cap K$ and $HK = LK$, then $H = L$.
:::

For $L$ lies in $LK = HK$, so $L = H(K \cap L)$. And this is $H(K \cap H) = H$. In the pentagon $HK$ has four elements and $LK$ has eight.

## Almost normal

A normal subgroup permutes with every subgroup. How much of normality is contained in permuting? In one case, all of it.

Call a subgroup $M \neq G$ *maximal* if no subgroup lies strictly between $M$ and $G$.

:::atom grp.cosets.maximal-permutable-normal | Maximal and permuting
Let $M$ be a maximal subgroup of $G$. If $M$ permutes with each of its conjugates $gMg^{-1}$, then $M$ is normal.
:::

Let $M' = gMg^{-1}$. Since $M$ and $M'$ permute, $MM'$ is a subgroup, and it contains $M$. As $M$ is maximal, $MM'$ is $M$ or $G$. If it is $M$ for every $g$, then every $gMg^{-1}$ lies in $M$, and this is normality.

:::pause
Why can $MM'$ not be all of $G$? Since then also $M'M = G$, write the element $g$ itself as a product.
+++
Let $g = xm$ with $x \in M'$ and $m \in M$. Then

$$M' = gMg^{-1} = x\,(mMm^{-1})\,x^{-1} = xMx^{-1} .$$

So $M = x^{-1}M'x$. But $x$ lies in $M'$, and hence $x^{-1}M'x = M'$. So $M = M'$, and $MM' = M$, which is not $G$.
:::

Here we did not use that $M$ is maximal. No group is the product of a proper subgroup and one of its conjugates.

::drills maximal

Is every subgroup normal that permutes with all others? *A subgroup that permutes with every subgroup is normal.* This is false, but one has to look for a while. In a group of $16$ elements there is an example.

:::atom grp.cosets.false-permutable-is-normal.witness | Permuting with all, and not normal
Let $G$ consist of the maps $t \mapsto ut + v$ from $\mathbb{Z}/8$ to itself, with $u = 1$ or $5$ and any $v$. Let $b$ be the map $t \mapsto 5t$. Then $B = \lbrace e, b \rbrace$ permutes with every subgroup of $G$, but it is not normal.
:::

It is not normal: let $a$ be $t \mapsto t + 1$. Then $aba^{-1}$ sends $t$ to $5(t - 1) + 1 = 5t + 4$, and this is not in $B$. The map $b$ leaves the even numbers where they are and [adds $4$ to the odd ones][^eight].

[^eight]: ![eight]
  The map $t \mapsto 5t$ on $\mathbb{Z}/8$. Dark dots stay, and the others change places with the opposite one.

:::pause
Let $X$ be any subgroup of $G$. Show that $bXb^{-1} = X$, and conclude that $BX = XB$. First work out $bgb^{-1}$ for $g \colon t \mapsto ut + v$.
+++
We have $b^{-1} = b$, since $25 = 1$ in $\mathbb{Z}/8$. So $bgb^{-1}$ sends $t$ to $5(u \cdot 5t + v) = ut + 5v$. If $v$ is even, then $5v = v$ and nothing has changed. If $v$ is odd, then $5v = v + 4$, and $bgb^{-1}$ is $g$ followed by the shift $t \mapsto t + 4$.

Let $g$ be in $X$ with $v$ odd. Then $g^2$ sends $t$ to $u^2t + (u + 1)v = t + (u + 1)v$. Here $u + 1$ is $2$ or $6$, so $g^2$ is a shift by twice an odd number, and $g^4$ is the shift by $4$. So this shift lies in $X$, and with it $bgb^{-1}$.

Hence $bXb^{-1}$ lies in $X$. It has as many elements, so it is $X$. This says $bX = Xb$, and therefore $BX = XB$.
:::

So each $X$ is moved to itself by $b$, but $B$ is not moved to itself by every element of $G$. That two subgroups permute may have different reasons. Here $B$ moves each $X$ to itself. In $S_4$, for $D$ and $S$, neither moves the other to itself, and they permute because their products fill the whole group.

::drills permute-with-all

## What to take with you

- An equation between sets allows the letters to change. From $HK = KH$ one gets $hk = k'h'$, and not $hk = kh$.
- If $x = hk$ and two of the three lie in a subgroup, then so does the third. This is the whole proof of Dedekind's law.
- If $H \le L$, then $L \cap HK$ splits as $H(L \cap K)$. Look for this when a subgroup lies above one factor.
- Before you replace a product by a join, ask whether the factors permute.

:::write whole-proof proof | Dedekind’s law, with nothing in front of you
Let $H$, $K$ and $L$ be subgroups of a group with $H \le L$. Prove that $H(K \cap L) = HK \cap L$. Conclude that every subgroup $L$ between $H$ and $G = HK$ is $H(K \cap L)$.
+++ hint
Take $x = hk$ in $L$. Which of $h$ and $k$ lies in $L$?
+++
Let $x = hk$ with $h \in H$ and $k \in K \cap L$. Then $x \in HK$. And $h \in H \le L$ and $k \in L$, so $x \in L$.

Conversely let $x \in HK \cap L$, and write $x = hk$ with $h \in H$ and $k \in K$. Since $H \le L$, we have $h \in L$, and so $k = h^{-1}x \in L$. Hence $k \in K \cap L$, and $x \in H(K \cap L)$.

If $G = HK$ and $H \le L \le G$, then $HK \cap L = G \cap L = L$. So $L = H(K \cap L)$.
:::

## Problems

::problem x.grp.cosets.dedekind-law.01

::problem x.grp.cosets.dedekind-law.04

::problem x.grp.cosets.dedekind-law.08

::problem x.grp.cosets.dedekind-law.10
