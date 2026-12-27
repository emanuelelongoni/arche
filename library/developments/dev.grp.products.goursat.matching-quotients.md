---
id: dev.grp.products.goursat.matching-quotients
title: Which subgroups does a product have besides the obvious ones?
status: draft
commission: subgroups in docs/proposals/levels/designs/direct.yaml
purpose: >-
  For a reader who knows direct products and quotient groups: how every subgroup of a product of two groups is given
  by a quotient on each side and an isomorphism between them, and how one lists, counts and builds with it.
raised: 2026-12-27
assumes:
  - {atom: grp.products.direct-product, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.foundations.subgroups-of-cyclic, capability: read}
---

If $A$ is a subgroup of $G$ and $B$ a subgroup of $H$, then $A \times B$ is a subgroup of $G \times H$. The group $C_2 = \lbrace 0, 1 \rbrace$, with addition modulo $2$, has two subgroups. So $C_2 \times C_2$ has four subgroups of this kind. But it has a fifth one:

$$\lbrace (0, 0), (1, 1) \rbrace .$$

It is not a product. Whoever knows the first entry knows the second one too.

The group $C_2 \times C_4$ has [eight subgroups][^eight]. Which of them are products?

[^eight]: ![eight]
  The eight subgroups of $C_2 \times C_4$. The first entry is $0$ or $1$ (upwards), the second is $0$, $1$, $2$, $3$ (to the right).

:::pause
Find the two that are not products. What does the first entry say about the second one there?
+++
They are the subgroups $\lbrace (0, 0), (1, 2) \rbrace$ and $\lbrace (0, 0), (1, 1), (0, 2), (1, 3) \rbrace$. In the first one the first entry determines the second. In the second one it only says whether the second entry is even or odd.
:::

So the entries of a subgroup can be independent, or one can determine the other, or there can be something in between. We want to say precisely what is between.

:::write guess short | A guess
Let $L$ be any subgroup of $G \times H$, and suppose that you know the first entry of an element of $L$. What do you then know about the second one? Try to say it so that all subgroups above are covered.
:::

## Four subgroups and a rule

Let $L$ be a subgroup of $G \times H$. It leaves traces in both groups:

- $A$ is the set of all first entries of elements of $L$, and $B$ the set of all second entries.
- $A_0$ is the set of all $a$ with $(a, e)$ in $L$, and $B_0$ the set of all $b$ with $(e, b)$ in $L$.

All four are subgroups. So $A_0 \le A \le G$ and $B_0 \le B \le H$.

:::pause
Suppose that $(a, b)$ and $(a, b')$ are both in $L$. How do $b$ and $b'$ differ?
+++
The product $(a, b)^{-1}(a, b') = (e, b^{-1}b')$ is in $L$. So $b^{-1}b'$ is in $B_0$, and $b' \in bB_0$. Conversely every element of $bB_0$ can stand next to $a$, since $(a, b)(e, y) = (a, by)$ is in $L$ for $y$ in $B_0$.
:::

::drills traces

So the first entry need not determine the second one, but it always determines its coset of $B_0$. In the same way the second entry determines the coset of $A_0$ in which the first one lies. This is a rule that goes both ways, and we shall see that it respects products.

:::atom grp.products.goursat | Goursat's lemma
Let $L$ be a subgroup of $G \times H$, with $A$, $A_0$, $B$, $B_0$ as above. Then $A_0$ is normal in $A$, and $B_0$ is normal in $B$. There is an isomorphism

$$\theta : A/A_0 \to B/B_0 \quad\text{with}\quad \theta(aA_0) = bB_0 \text{ for all } (a, b) \in L ,$$

and $L$ consists of all $(a, b)$ in $A \times B$ with $\theta(aA_0) = bB_0$.

Conversely, whenever such subgroups and an isomorphism $\theta$ are given, these pairs form a subgroup. In this way the subgroups of $G \times H$ correspond to the choices of $A_0 \trianglelefteq A \le G$, of $B_0 \trianglelefteq B \le H$, and of $\theta$.
:::

:::aloud
$A/A_0$ | A modulo A zero
$A_0 \trianglelefteq A \le G$ | A zero is normal in A, a subgroup of G
$\theta(aA_0) = bB_0$ | theta of a A zero is b B zero
:::

:::atom grp.products.goursat.proof-graph-of-an-isomorphism | Read the isomorphism off the pairs
*Normal.* Let $x \in A_0$ and $a \in A$. There is a $b$ with $(a, b) \in L$. Then $(a, b)(x, e)(a, b)^{-1} = (axa^{-1}, e)$ is in $L$. So $axa^{-1}$ is in $A_0$. In the same way $B_0$ is normal in $B$.

*The rule.* Let $(a, b)$ and $(a', b')$ be in $L$. Then $(a^{-1}a', b^{-1}b')$ is in $L$. If $a^{-1}a'$ is in $A_0$, then $(a^{-1}a', e)$ is in $L$, and so is $(e, b^{-1}b')$. So $b^{-1}b'$ is in $B_0$. The same holds the other way round. So

$$aA_0 = a'A_0 \quad\text{exactly when}\quad bB_0 = b'B_0 .$$

This says that $\theta$ is well defined and injective. It reaches every coset, since every $b$ in $B$ occurs in a pair. It is a homomorphism because pairs are multiplied entry by entry.

*All pairs.* Let $a \in A$ and $b \in B$ with $\theta(aA_0) = bB_0$. There is a $b'$ with $(a, b') \in L$. Then $b'B_0 = bB_0$, so $(e, b'^{-1}b)$ is in $L$, and so is $(a, b) = (a, b')(e, b'^{-1}b)$.

*Conversely*, if $\theta$ is given, the pairs with $\theta(aA_0) = bB_0$ contain $(e, e)$ and are closed under products and inverses, since $\theta$ is a homomorphism. Every $a$ in $A$ and every $b$ in $B$ occurs, since $\theta$ is defined on all cosets and reaches all. The pair $(a, e)$ is among them exactly when $a \in A_0$, and $(e, b)$ exactly when $b \in B_0$. So this subgroup gives back the subgroups and the isomorphism from which it was made.
:::

:::recall guess
How did you say what the first entry tells about the second? Compare it with the cosets.
:::

In plain words: divide $A$ by $A_0$ and $B$ by $B_0$, and the same is left on both sides. Then $L$ consists of [blocks][^blocks]. If $G$ and $H$ are finite, then $|L| = |A| \cdot |B_0|$, since each $a$ in $A$ stands next to a whole coset of $B_0$.

[^blocks]: ![blocks]
  The dark pairs $(x, y)$ in $C_6 \times C_9$ are those in which $x$ (to the right) and $y$ (upwards) leave the same remainder on division by $3$. On both sides the residues are sorted by this remainder. Here $A_0 = \lbrace 0, 3 \rbrace$ and $B_0 = \lbrace 0, 3, 6 \rbrace$, and each block is a coset next to a coset.

::live grp-products/goursat

::drills sizes

## Counting

Now the subgroups of $C_2 \times C_4$ can be listed without searching.

:::atom grp.products.eg-subgroups-of-c2-times-c4 | The eight subgroups again
Choose $A_0 \le A$ in $C_2$ and $B_0 \le B$ in $C_4$ so that $A/A_0$ and $B/B_0$ have the same order. They are cyclic, so they are then isomorphic.

- *Order one.* Then $A_0 = A$ and $B_0 = B$. There are $2$ choices for $A$ and $3$ for $B$. These are the six products.
- *Order two.* Then $A = C_2$ and $A_0 = \lbrace 0 \rbrace$. For $B_0 \le B$ there are two choices, $\lbrace 0 \rbrace \le \lbrace 0, 2 \rbrace$ and $\lbrace 0, 2 \rbrace \le C_4$. Between two groups with two elements there is only one isomorphism. This gives two more.
- *Order four* does not occur in $C_2$.
:::

:::pause
Count the subgroups of $C_3 \times C_3$ in this way. And when is every subgroup of $G \times H$ a product, for finite groups $G$ and $H$? Give a condition that is sufficient.
+++
There are $2 \cdot 2 = 4$ products. The others have $A = B = C_3$ and $A_0 = B_0 = \lbrace 0 \rbrace$. Now $C_3$ has two isomorphisms to itself, $x \mapsto x$ and $x \mapsto 2x$. So there are two more, and six in all.

A subgroup is a product exactly when $A/A_0$ has one element. For in a product $A \times B$ all $(a, e)$ occur, so $A_0 = A$. And if $A/A_0$ has one element, so has $B/B_0$, and every pair in $A \times B$ is in $L$. If $|G|$ and $|H|$ have no common divisor except $1$, this is always so: the order of $A/A_0$ divides $|G|$, and that of $B/B_0$ divides $|H|$, and the two are equal.
:::

::drills counting

## Building with it

The lemma can also be used to make groups. Take two surjective homomorphisms onto the same group.

:::atom grp.products.fibre-product | Gluing along a common quotient
Let $\alpha : G \to Q$ and $\beta : H \to Q$ be surjective homomorphisms. The pairs $(g, h)$ with $\alpha(g) = \beta(h)$ form a subgroup of $G \times H$, the *fibre product*. Every element of $G$ occurs in it as a first entry, and every element of $H$ as a second one. If $G$ and $H$ are finite, it has $\frac{|G| \cdot |H|}{|Q|}$ elements.
:::

:::atom grp.products.eg-equal-sign-pairs | Pairs of equal sign
The pairs $(g, h)$ in $S_3 \times S_3$ for which $g$ and $h$ are both even or both odd form [a subgroup with $18$ elements][^sign]. Here $Q = \lbrace 1, -1 \rbrace$, and both homomorphisms are the sign.
:::

The size is found in this way. For each $g$ there is a partner, since $\beta$ is surjective, and all partners form a coset of the kernel of $\beta$. This has $\frac{|H|}{|Q|}$ elements.

[^sign]: ![sign]
  The $36$ pairs in $S_3 \times S_3$. In each direction the three even permutations come first, then the three odd ones. The dark pairs have equal signs.

The picture is typical. After $A_0$ and $B_0$ have been divided out, a subgroup is the graph of an isomorphism. Before, each point of the graph is a block.

:::atom grp.products.subdirect-is-fibre-product | When both projections are onto
Let $L$ be a subgroup of $G \times H$ in which every element of $G$ occurs as a first entry and every element of $H$ as a second one. Then $L$ is a fibre product, of the homomorphisms from $G$ and from $H$ onto $H/B_0$. If $L$ is not all of $G \times H$, then $G$ and $H$ have isomorphic quotients with more than one element.
:::

For then $A = G$ and $B = H$. The two homomorphisms are $g \mapsto \theta(gA_0)$ and $h \mapsto hB_0$. If $H/B_0$ had only one element, $L$ would be all of $G \times H$.

:::pause yes
Let $G = S_3$ and $H = C_4$. Is there a subgroup of $G \times H$, not the whole group, in which every element of $G$ occurs as a first entry and every element of $H$ as a second one?
+++
Both groups can be mapped onto a group with two elements: a permutation is even or odd, and so is a residue modulo $4$. Take the pairs in which both are even or both are odd. These are $\frac{6 \cdot 4}{2} = 12$ pairs.
:::

::drills gluing

:::atom grp.products.eg-a5-times-a4-no-subdirect | Two groups that cannot be glued
$A_n$ is the group of the even permutations of $n$ points. It is known that $A_5$, with $60$ elements, has no normal subgroup except $\lbrace e \rbrace$ and itself. In $A_4$, with $12$ elements, there is only one more, with four elements. So the quotients of $A_5$ have $60$ elements or one. The quotients of $A_4$ have $12$, $3$ or one element. Only the trivial ones match. So in $A_5 \times A_4$ no subgroup except the whole group has all elements of $A_5$ as first entries and all elements of $A_4$ as second ones.
:::

:::atom grp.products.false-goursat-quotient-is-a-common-quotient | If not every element occurs
*"For every subgroup $L$ of $G \times H$, the group $A/A_0$ is a quotient of $G$ and of $H$."*

Let $L$ be the subgroup of $S_3 \times C_3$ generated by $((1\,2\,3), 1)$. It has three elements, and $A/A_0$ has three elements. But $S_3$ has no quotient with three elements. The group $A/A_0$ is a quotient of a *subgroup* of $G$.
:::

:::atom grp.products.false-subdirect-of-simple-is-everything | The same group twice
*"If $G$ and $H$ have no normal subgroups except $\lbrace e \rbrace$ and themselves, a subgroup in which all elements of $G$ occur as first entries and all elements of $H$ as second ones is all of $G \times H$."*

For $G = H$ with more than one element the pairs $(g, g)$ refute this. In general let $G$ have more than one element. Since $A_0$ is normal in $G$, it is $G$ or $\lbrace e \rbrace$. If it is $G$, then $L$ is everything. If it is $\lbrace e \rbrace$, then $H/B_0$ is isomorphic to $G$, so $B_0$ is not $H$. So $B_0$ is $\lbrace e \rbrace$ too, and $L$ is the graph of an isomorphism from $G$ to $H$.
:::

## The diagonal

The pairs $(g, g)$ form the *diagonal* $\Delta$ of $G \times G$. Which subgroups contain it?

:::pause
Let $L$ be a subgroup that contains $\Delta$. Show that $(g, h)$ is in $L$ exactly when $(e, g^{-1}h)$ is.
+++
We have $(g, h) = (g, g)(e, g^{-1}h)$, and $(g, g)$ is in $L$.
:::

:::atom grp.products.diagonal-subgroup | Subgroups that contain the diagonal
The subgroups of $G \times G$ that contain $\Delta$ correspond to the normal subgroups $N$ of $G$. To $N$ belongs the subgroup

$$L_N = \lbrace (g, h) : gN = hN \rbrace .$$

In particular, if $G$ has more than one element, then no subgroup lies strictly between $\Delta$ and $G \times G$ exactly when $G$ has no normal subgroup except $\lbrace e \rbrace$ and $G$.
:::

:::atom grp.products.diagonal-subgroup.proof-shear-to-a-product | Move everything to the second entry
Let $N$ be the set of all $n$ with $(e, n) \in L$. It is a subgroup. For $g \in G$ and $n \in N$ we have $(g, g)(e, n)(g, g)^{-1} = (e, gng^{-1})$. So $N$ is normal. And $(g, h)$ is in $L$ exactly when $g^{-1}h$ is in $N$, that is, when $gN = hN$.

Conversely, for a normal subgroup $N$ the set $L_N$ is a subgroup. For $gN = hN$ and $g'N = h'N$ give $gg'N = hh'N$ and $g^{-1}N = h^{-1}N$ in the group $G/N$. It contains $\Delta$, and $(e, n)$ is in it exactly when $n \in N$.
:::

For the residues modulo $4$ there are [three such subgroups][^diagonal].

[^diagonal]: ![diagonal]
  The pairs of residues modulo $4$ whose difference lies in $N$. The number below is the number of elements of $N$.

::drills diagonal

So a normal subgroup, a rule that says which elements are to count as equal and respects products, and a subgroup of pairs that contains the diagonal are three ways to speak about the same thing.

## Which of them are normal?

:::atom grp.products.normal-subgroup-meeting-factors-trivially | Normal, but not a product
Let $N$ be a normal subgroup of $G \times H$ that contains no $(g, e)$ and no $(e, h)$ except the identity. Then all first entries of its elements commute with all elements of $G$, and all second entries with all elements of $H$. In other words, they lie in the centres of $G$ and of $H$.

If $G$ and $H$ are not abelian and have no normal subgroups except $\lbrace e \rbrace$ and themselves, then $G \times H$ has only four normal subgroups: the obvious ones.
:::

:::pause
Prove the first statement. Take $(a, b)$ in $N$ and look at $(g, e)(a, b)(g, e)^{-1}(a, b)^{-1}$.
+++
The product is $(gag^{-1}a^{-1}, e)$. It is in $N$, since $N$ is normal. So it is the identity, and $a$ commutes with every $g$. The same holds for $b$.
:::

For the second statement, look at the elements $(g, e)$ in $N$. They form a normal subgroup of $G$, so they are only the identity or all $(g, e)$. The same holds on the other side. If $N$ contains all $(g, e)$, then with $(a, b)$ it also contains $(e, b)$. So it is a product, and the elements $(e, b)$ in it are only the identity or all. The same holds if $N$ contains all $(e, h)$. If it contains none except the identity on either side, its entries lie in the centres. The centre of $G$ is a normal subgroup, and it is not $G$, since $G$ is not abelian. So it is trivial, and so is that of $H$. In this case $N$ is trivial.

::drills normal

## What to take with you

- To describe a set of pairs, ask what the first entry says about the second one. It may say everything, nothing, or something in between.
- To count subgroups of a product, list the quotients of subgroups on both sides, match those that are isomorphic, and count the isomorphisms for each match.
- To glue two groups, find a group onto which both can be mapped, and take the pairs with the same image.

:::write whole-proof proof | The theorem from memory
Let $L$ be a subgroup of $G \times H$. Define $A$, $A_0$, $B$ and $B_0$. Then prove that $A_0$ is normal in $A$, that $aA_0 \mapsto bB_0$ for $(a, b) \in L$ is an isomorphism from $A/A_0$ to $B/B_0$, and that $L$ consists of all pairs in $A \times B$ whose cosets correspond.
:::

## Problems

Here the subgroups $A$ and $B$ are called the projections of $L$, written $p_1(L)$ and $p_2(L)$. A *Goursat quintuple* is a choice of $A$, $A_0$, $B$, $B_0$ and $\theta$. A *section* of a group is a pair of subgroups $A_0 \trianglelefteq A$, written $A/A_0$. Cauchy's theorem says that a finite group has an element of order $p$ for every prime $p$ that divides its order. The groups $C_n$ are also written $\mathbb{Z}/n$. In the solution of the last problem, $\varphi(d)$ is the number of generators of a cyclic group with $d$ elements. It is also the number of its automorphisms, the isomorphisms from the group to itself.

::problem x.grp.products.goursat.09

::problem x.grp.products.crt.19

::problem x.grp.products.goursat.17
