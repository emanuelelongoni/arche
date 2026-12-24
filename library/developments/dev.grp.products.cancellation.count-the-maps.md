---
id: dev.grp.products.cancellation.count-the-maps
title: May a common factor be cancelled?
status: draft
commission: cancelling in docs/proposals/levels/designs/direct.yaml
purpose: >-
  For a reader who knows homomorphisms into a product and the first isomorphism theorem: why a common factor can be
  cancelled for finite groups, how numbers of homomorphisms determine a finite group, and why both fail in general.
assumes:
  - {atom: grp.products.product-universal-property, capability: apply}
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.homs.homs-from-cyclic, capability: apply}
  - {atom: grp.products.semidirect-product, capability: apply}
---

Suppose that $A \times G$ and $B \times G$ are isomorphic. Are $A$ and $B$ isomorphic?

For numbers one divides by the common factor. Here one would like to say: divide both products by $G$. But an isomorphism need not carry $G$ to $G$. It may mix the entries.

:::pause
Let $C_2 = \lbrace 0, 1 \rbrace$, and take $\varphi(x, y) = (x + y, y)$ on $C_2 \times C_2$. What does this automorphism do with the second factor, the elements $(0, y)$?
+++
It carries $(0, 1)$ to $(1, 1)$. So the second factor goes to $\lbrace (0, 0), (1, 1) \rbrace$, which is neither of the two factors.
:::

So how can $A$ be recovered from the product, if one cannot see where it lies?

## Turn groups into numbers

A homomorphism from a group $L$ into $A \times G$ is a pair of homomorphisms, one into $A$ and one into $G$. If all groups are finite, the number of homomorphisms is finite too. Write $\hom(L, G)$ for the number of homomorphisms from $L$ to $G$. Then

$$\hom(L, A \times G) = \hom(L, A) \cdot \hom(L, G) .$$

This is an equation between numbers, and numbers can be cancelled.

:::pause
Let $A$, $B$ and $G$ be finite, and let $A \times G \cong B \times G$. What follows for the numbers $\hom(L, A)$ and $\hom(L, B)$?
+++
For every finite group $L$ we have

$$\hom(L, A) \cdot \hom(L, G) = \hom(L, B) \cdot \hom(L, G) .$$

The number $\hom(L, G)$ is not $0$, since there is always the trivial homomorphism. So $\hom(L, A) = \hom(L, B)$.
:::

So nothing is left of the isomorphism except infinitely many equations between numbers. Is this enough to conclude that $A \cong B$?

The numbers do say something. For $L = C_n$, a homomorphism is given by an element $x$ with $x^n = e$. So we know how many solutions this equation has in $A$ and in $B$. From this we know how many elements of each order there are. But two groups can agree in all these numbers and still not be isomorphic. One must use other groups $L$, too.

## The numbers know the group

:::atom grp.products.hom-counts-determine-group | Enough numbers
Let $G$ and $H$ be finite groups with $\hom(L, G) = \hom(L, H)$ for every finite group $L$. Then $G \cong H$.
:::

It would be easy if we knew the numbers of *injective* homomorphisms. For let $\operatorname{inj}(L, G)$ be this number.

:::pause
Suppose that $\operatorname{inj}(L, G) = \operatorname{inj}(L, H)$ for all finite groups $L$. Show that $G \cong H$. Which groups $L$ should one take?
+++
Take $L = G$. The identity is an injective homomorphism from $G$ to $G$. So $\operatorname{inj}(G, H) = \operatorname{inj}(G, G) \ge 1$, and there is an injective homomorphism from $G$ to $H$. In the same way, with $L = H$, there is one from $H$ to $G$. So $|G| \le |H| \le |G|$. An injective map between finite sets of the same size is bijective. So $G$ and $H$ are isomorphic.
:::

How do we get from all homomorphisms to the injective ones? Sort them [by their kernels][^kernels]. By the first isomorphism theorem, a homomorphism from $L$ with the kernel $N$ is the same as an injective homomorphism from $L/N$.

[^kernels]: ![kernels]
  The six homomorphisms from the cyclic group $C_6$ to $S_3$, sorted by the number of elements of the kernel. None is injective, two come from $C_3$, three from $C_2$, and one is trivial.

:::atom grp.products.hom-counts-determine-group.proof-count-injective-homomorphisms | Sort by the kernel
For finite groups $L$ and $T$

$$\hom(L, T) = \sum_{N} \operatorname{inj}(L/N, T) ,$$

where $N$ runs through the normal subgroups of $L$. The term for $N = \lbrace e \rbrace$ is $\operatorname{inj}(L, T)$. All other terms belong to groups that are smaller than $L$.

We show by induction on $|L|$ that $\operatorname{inj}(L, G) = \operatorname{inj}(L, H)$. Assume this for all groups that are smaller than $L$. Then in

$$\operatorname{inj}(L, T) = \hom(L, T) - \sum_{N \neq \lbrace e \rbrace} \operatorname{inj}(L/N, T)$$

everything on the right is the same for $T = G$ and for $T = H$. So the left side is the same too.

Now take $L = G$ and $L = H$ as above.
:::

:::atom grp.products.cancellation | Cancelling and taking roots
Let $A$, $B$ and $G$ be finite groups.

1. If $A \times G \cong B \times G$, then $A \cong B$.
2. If $A^n \cong B^n$ for some $n \ge 1$, then $A \cong B$.
:::

:::atom grp.products.cancellation.proof-divide-the-hom-counts | Divide the numbers
For the first part we have seen that $\hom(L, A) = \hom(L, B)$ for every finite $L$. So $A \cong B$.

For the second part, $\hom(L, A)^n = \hom(L, B)^n$. Both are positive integers, so $\hom(L, A) = \hom(L, B)$.
:::

The proof gives no isomorphism. It does not even say how to change the given one. It only shows that there must be one.

## Where finiteness is used

:::atom grp.products.false-cancellation-for-infinite-groups | An infinite common factor
*"If $A \times G \cong B \times G$, then $A \cong B$, for all groups."*

Let $K$ be the group of all sequences of integers with only finitely many entries different from $0$. Then

$$\mathbb{Z} \times K \cong K, \qquad \big(m, (k_1, k_2, \ldots)\big) \mapsto (m, k_1, k_2, \ldots) .$$

So $K$ [swallows a factor $\mathbb{Z}$][^shift]. With $A = \mathbb{Z}$, $G = K$ and $B$ the trivial group, $A \times G \cong B \times G$, but $A \not\cong B$.
:::

[^shift]: ![shift]
  To make room for one more entry, move all the others by one place.

:::pause
Where does the proof stop? Look first at $\hom(L, K)$ for a finite group $L$, and then at $L = \mathbb{Z}$.
+++
In $K$ and in $\mathbb{Z}$ no element except the identity has finite order. So if $L$ is finite, there is only the trivial homomorphism into $K$, into $\mathbb{Z}$ and into the trivial group. The numbers are all $1$, and they do not see any difference. At the end the proof takes for $L$ the group itself, and this would have to be $\mathbb{Z}$. But a homomorphism from $\mathbb{Z}$ to $K$ can send $1$ to any element of $K$. So there are infinitely many, and one cannot divide by an infinite number.
:::

This group $K$ is large. Perhaps only such groups make trouble? The smallest infinite group that one can think of is $\mathbb{Z}$.

:::atom grp.products.false-infinite-cyclic-is-cancellable | Not even $\mathbb{Z}$
*"If $A \times \mathbb{Z} \cong B \times \mathbb{Z}$, then $A \cong B$."*

For a number $k$ that is not divisible by $11$ let $G_k$ be the set of pairs $(x, j)$ with $x$ modulo $11$ and an integer $j$. For negative $j$ let $k^j$ be a power of the inverse of $k$ modulo $11$. The multiplication is

$$(x, j)(x', j') = (x + k^jx',\ j + j') .$$

So the step $j \mapsto j + 1$ acts as multiplication by $k$. Take $k = 2$ and $k = 8$. Then $G_2 \times \mathbb{Z} \cong G_8 \times \mathbb{Z}$, but $G_2$ and $G_8$ are not isomorphic.
:::

*The products are isomorphic.* We have $8^7 = 2^{21} = 2$ modulo $11$, because $2^{10} = 1$. So in $G_8$ seven steps act as one step in $G_2$. But the multiples of $7$ are not all integers, and we would lose steps. The further factor $\mathbb{Z}$ helps. Send

$$\big((x, a),\ b\big) \ \longmapsto\ \big((x,\ 7a + 10b),\ 2a + 3b\big) .$$

:::pause
Check that this is a homomorphism from $G_2 \times \mathbb{Z}$ to $G_8 \times \mathbb{Z}$, and that it is bijective.
+++
The element with the integers $a$ and $b$ acts on $x$ by $2^a$, and its image by $8^{7a + 10b} = 2^{21a + 30b}$. Modulo $11$ this is $2^a$, since $2^{10} = 1$. The two integers are added on both sides. So products go to products.

The pairs $(a, b) \mapsto (7a + 10b, 2a + 3b)$ are given by a matrix with the determinant $7 \cdot 3 - 10 \cdot 2 = 1$. So one can solve for $a$ and $b$ in integers: if $c = 7a + 10b$ and $d = 2a + 3b$, then $a = 3c - 10d$ and $b = -2c + 7d$.
:::

*The groups themselves are not isomorphic.* In both groups the elements of finite order are the $(x, 0)$. The others move them by conjugation: $(y, j)$ carries $(x, 0)$ to $(k^jx, 0)$. An isomorphism from $G_2$ to $G_8$ would carry the elements $(x, 0)$ of one group to those of the other. And it would carry $(0, 1)$ to some $(y, j)$ that generates, together with the $(x, 0)$, the whole group $G_8$. This is so only for $j = 1$ and $j = -1$. In $G_2$ the element $(0, 1)$ carries $(x, 0)$ to its second power. In $G_8$ the element $(y, 1)$ carries it to its eighth power and $(y, -1)$ to its seventh, since $8 \cdot 7 = 56 = 1$ modulo $11$. So there is no isomorphism.

One further factor $\mathbb{Z}$ gives room for a change of coordinates that $\mathbb{Z}$ alone does not have.

## What to take with you

- To recognise an object, one can count the maps from other objects into it. For finite groups these numbers determine the group.
- If a sum contains one term that you want and others that belong to smaller groups, use induction on the size.
- When a proof divides by a number, ask whether it could be infinite.
- To show that two groups are not isomorphic, find a description that every isomorphism must respect, such as the elements of finite order and how the others move them.

## Problems

We write $V_4$ for $C_2 \times C_2$. An abelian group, written with addition, is the *internal direct product* of two subgroups $A$ and $G$ if $A + G$ is the whole group and $A \cap G = \lbrace 0 \rbrace$. Then it is isomorphic to $A \times G$, by $(a, g) \mapsto a + g$.

::problem x.grp.products.homs-and-automorphisms-of-products.17

::problem x.grp.products.homs-and-automorphisms-of-products.20

::problem x.grp.products.homs-and-automorphisms-of-products.19
