---
id: dev.grp.cosets.product-formula.size
title: How large is a product of two subgroups?
status: draft
commission: product-size in docs/proposals/levels/designs/fibres.yaml
checks: dev.grp.cosets.product-formula.size/checks/
proof_structure: dev.grp.cosets.product-formula.size/proof-structure.yaml
purpose: >-
  A first meeting with the product of two subgroups: a set that need not be a subgroup, its size found by
  trying and proved by cutting it into cosets of one factor, the exact condition for it to be a subgroup, and what
  a count can and cannot tell about this.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.subgroup, capability: apply}
  - {atom: grp.foundations.intersection-of-subgroups, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.cosets-same-size, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
---

In $S_3$ take two subgroups with two elements each, $\lbrace e, (1\,2) \rbrace$ and $\lbrace e, (2\,3) \rbrace$. Multiply every element of the first by every element of the second. The factor on the right moves first.

::drills all-products

[Four products, and four different elements][^four]. But a subgroup of $S_3$ cannot have four elements, because $4$ does not divide $6$. So the products of the elements of two subgroups do not make up a subgroup here. We know this without having tested a single product of products. The size gave it away.

[^four]: ![four]
  The elements of $H$ on the left, those of $K$ on top.

:::atom grp.cosets.set-product | The set of products
For subsets $S$ and $T$ of a group,

$$ST = \lbrace st : s \in S,\ t \in T \rbrace .$$

A coset $gK$ is the case in which the first set has one element.
:::

:::aloud
$ST$ | S T
$s \in S$ | s in S
:::

:::atom grp.cosets.false-product-is-subgroup | A tempting mistake
*"If $H$ and $K$ are subgroups, so is $HK$."*

One would like to believe it, because $HK$ contains $e$, all of $H$ and all of $K$. But [our example refutes it][^closed].
:::

[^closed]: One can also see what goes wrong. The set in the example contains $(1\,2\,3)$ but not its square $(1\,3\,2)$.

So it is worth knowing how large $HK$ is, for any two finite subgroups $H$ and $K$ of any group. There are $|H| \cdot |K|$ products to form, and $HK$ cannot have more elements than that. It can have fewer. If $K = H$, all the products lie in $H$.

Let us try some more. In the group $D_4$ of the eight symmetries of a square write $r$ for a quarter turn and $s$ for a reflection. The elements are $e, r, r^2, r^3$ and $s, sr, sr^2, sr^3$, and one computes with $r^4 = e$, $s^2 = e$ and $rs = sr^{-1}$.

::drills four-rows

:::pause
Write $|H| \cdot |K|$ beside each row. How does the size of $HK$ come out of the other numbers in its row?
+++
The numbers of products formed are $4, 6, 8, 16$. The intersections have $1, 1, 2, 2$ elements, and the sets $HK$ have $4, 6, 4, 8$. In each row, dividing the first by the second gives the third.
:::

Four rows are not a proof. They do not even say why the intersection should come in.

## Cut it into cosets

What is $HK$ made of? Fix $h$ and let $k$ run through $K$. The products $hk$ fill the coset $hK$. So $HK$ is a union of cosets of $K$. Call them its *slabs*. All slabs are as large as $K$, and two of them are equal or do not meet. It only remains to count the slabs.

Every $h$ in $H$ names a slab. Do different elements name different slabs? Take the additive group $\mathbb{Z}/12$, where the products are sums and a slab is $h + K$.

::drills slabs

Six elements of $H$ name [only three slabs][^clock]. Each slab has two names, and the two names always differ by $6$. The numbers $0$ and $6$ are what $H$ and $K$ have in common.

[^clock]: ![clock]
  The numbers modulo twelve, in three slabs of four. Points drawn alike lie in one slab. The rings mark $H$, and there are two in every slab, opposite each other.

:::pause
Is this so in every group? Let $h$ and $h'$ be elements of $H$. When do they name the same slab of $HK$?
+++
Two cosets $hK$ and $h'K$ are equal exactly when $h^{-1}h'$ lies in $K$. It lies in $H$ in any case. So they are equal exactly when $h^{-1}h'$ lies in $H \cap K$. And this says that $h$ and $h'$ lie in the same coset of $H \cap K$.
:::

So the names of one slab form a coset of $H \cap K$ in $H$. We have a slab for each such coset, and no other slabs.

:::atom grp.cosets.product-formula | The size of a product
Let $H$ and $K$ be subgroups of a group. The rule

$$h\,(H \cap K) \longmapsto hK$$

is a bijection from the cosets of $H \cap K$ in $H$ to the slabs of $HK$.

If $H$ and $K$ are finite, there are $|H| / |H \cap K|$ slabs with $|K|$ elements each, so

$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|} .$$
:::

::drills what-was-used

::live grp-cosets/own-pair show=slabs begin=1

Look at what was not used. The proof never asked whether $HK$ is a subgroup. The slabs are cosets of $K$ in the whole group, and there they have one size and do not overlap. That is why the formula was right for the four elements in $S_3$. The whole group need not be finite either.

::drills fill-in

## When is it a subgroup?

The set in $S_3$ was no subgroup. What was missing? It contains $(1\,2)(2\,3)$. The inverse is $(2\,3)(1\,2)$, with the factors in the wrong order.

This is what happens always. The inverse of $hk$ is $k^{-1}h^{-1}$. So the inverses of the elements of $HK$ make up the set $KH$. But the inverses of the elements of a subgroup make up that same subgroup. So if $HK$ is a subgroup, then $HK = KH$.

:::pause yes
Now suppose that $HK = KH$. Is $HK$ closed under products? In $(hk)(h'k')$ the two factors in the middle stand the wrong way round.
+++
The product $kh'$ lies in $KH$, and this is $HK$. So it can be written as $h''k''$, with $h''$ in $H$ and $k''$ in $K$. Then

$$(hk)(h'k') = h\,(kh')\,k' = (hh'')(k''k') ,$$

and this lies in $HK$.
:::

Then the inverses give no trouble. They lie in $KH$, which is $HK$.

:::atom grp.cosets.product-is-subgroup | When a product is a subgroup
Let $H$ and $K$ be subgroups of a group. Then $HK$ is a subgroup exactly when

$$HK = KH .$$

In that case it is the smallest subgroup that contains both $H$ and $K$.
:::

The last statement holds because a subgroup that contains $H$ and $K$ contains every product $hk$.

The equation speaks of two sets. It does [not say that $hk = kh$][^sets]. It says that every $kh$ is some product in the other order, perhaps with other factors.

[^sets]: In $S_3$ let $H = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ and $K = \lbrace e, (1\,2) \rbrace$. Then $HK$ and $KH$ are both all of $S_3$. But $(1\,2\,3)(1\,2) = (1\,3)$, and $(1\,2)(1\,2\,3) = (2\,3)$.

::drills two-orders

::live grp-cosets/own-pair show=orders begin=2

In an abelian group $HK = KH$ for all subgroups. In other groups it would have to be checked, and to compare two lists of products is tedious. Often a count is quicker.

## What a count can tell

With the formula one can survey all products in $S_3$.

:::atom grp.cosets.eg-products-in-s3 | All products in $S_3$
Two different subgroups of order two meet only in $e$. Their product has $4$ elements and is not a subgroup.

A subgroup of order two and the subgroup of order three meet only in $e$ too. Their product has $6$ elements, so it is $S_3$, in either order.

In every other pair one subgroup contains the other, and the product is the larger one.
:::

In a finite group $G$ the set $HK$ has at most $|G|$ elements. So if $|H| \cdot |K|$ is greater than $|G|$, then $H \cap K$ contains more than $e$.

::drills no-room

If a group of order $30$ has subgroups of orders $6$ and $10$, then they have two elements in common, and the products even fill the group. The count alone shows it, since a part of a finite set with as many elements as the whole is the whole.

:::atom grp.cosets.factorisation-iff-count | Every element is a product
Let $H$ and $K$ be subgroups of a finite group $G$. Then $G = HK$ exactly when

$$|H| \cdot |K| = |G| \cdot |H \cap K| .$$
:::

:::atom grp.cosets.eg-factorisations-of-s4 | Two factors for $S_4$
Put the numbers $1, 2, 3, 4$ in order at the corners of a square. The symmetries of the square give a subgroup $D$ of $S_4$ with $8$ elements. Let $S$ be the subgroup of the $6$ permutations that leave $4$ where it is.

Only two symmetries of the square leave the corner $4$ alone: $e$ and the reflection $(1\,3)$. And $8 \cdot 6 = 24 \cdot 2$. So $S_4 = DS$.
:::

So every permutation of four things can be done in two steps: first one that leaves $4$ in place, then a symmetry of the square. We have not multiplied any two permutations to find this out.

If the count does not give the whole group, it may still show that $HK$ is not a subgroup. But does it always decide?

::drills what-numbers-say

The count does not always decide. If $|HK|$ fails to divide $|G|$, then $HK$ is not a subgroup. If it does divide, and $HK$ is larger than $H$ and $K$ but smaller than $G$, one still has to look.

## What to take with you

- $HK$ is made of whole cosets of $K$. To find its size, count them, and ask which elements of $H$ name the same one.
- What two subgroups have in common is what makes names coincide. For finite subgroups of given sizes, the less they share, the more they produce.
- The size can show that a set is not a subgroup, or that it is everything. In between, compare $HK$ with $KH$.

The formula suggests more than we have proved. There are $|H| \cdot |K|$ pairs and $|H| \cdot |K| / |H \cap K|$ products, so on average each element of $HK$ is written in $|H \cap K|$ ways. Is it the same number for each? We counted names of slabs, and never compared two products.

:::write whole-proof proof | The size of HK, with nothing in front of you
Let $H$ and $K$ be finite subgroups of a group. Prove that $HK$ has $|H| \cdot |K| / |H \cap K|$ elements. Do not assume that $HK$ is a subgroup, and say where you use that $H$ and $K$ are.
+++ hint
$HK$ is the union of the cosets $hK$ with $h \in H$. When are two of them equal?
+++
$HK$ is the union of the cosets $hK$ with $h$ in $H$. As $K$ is a subgroup, two of these are equal or do not meet, and each has $|K|$ elements. So it remains to count them.

We have $hK = h'K$ exactly when $h^{-1}h'$ lies in $K$. It lies in $H$ in any case, because $H$ is a subgroup. So $hK = h'K$ exactly when $h^{-1}h' \in H \cap K$, that is, when $h$ and $h'$ lie in one coset of $H \cap K$ in $H$.

Hence there are as many cosets $hK$ as cosets of $H \cap K$ in $H$. By Lagrange's theorem in the finite group $H$ this number is $|H| / |H \cap K|$. Multiply by $|K|$.
:::

## Problems

::problem x.grp.cosets.product-of-subgroups.01

::problem x.grp.cosets.product-of-subgroups.08

::problem x.grp.cosets.product-of-subgroups.05

::problem x.grp.cosets.product-of-subgroups.14
