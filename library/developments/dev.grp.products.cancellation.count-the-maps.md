---
id: dev.grp.products.cancellation.count-the-maps
title: May a common factor be cancelled?
status: draft
commission: cancelling in docs/proposals/levels/designs/direct.yaml
purpose: >-
  For a reader who knows homomorphisms into a product and the first isomorphism theorem: why a common factor can be
  cancelled for finite groups, how numbers of homomorphisms determine a finite group, and why both fail in general.
raised: 2026-12-27
assumes:
  - {atom: grp.products.product-universal-property, capability: apply}
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.homs.homs-from-cyclic, capability: apply}
  - {atom: grp.products.semidirect-product, capability: apply}
---

Suppose that $A \times G$ and $B \times G$ are isomorphic. Are $A$ and $B$ isomorphic?

For numbers one divides by the common factor. Here one would like to say: divide both products by $G$. But an isomorphism need not carry $G$ to $G$. It may mix the entries.

:::pause
Let $C_2 = \lbrace 0, 1 \rbrace$ with addition modulo $2$, and take $\varphi(x, y) = (x + y, y)$ on $C_2 \times C_2$. What does this automorphism do with the second factor, the elements $(0, y)$?
+++
It carries $(0, 1)$ to $(1, 1)$. So the second factor goes to [another subgroup][^mix], $\lbrace (0, 0), (1, 1) \rbrace$, which is neither of the two factors.
:::

[^mix]: ![mix]
  The four elements of $C_2 \times C_2$. The second factor consists of the two points on the left. Its element $(0, 1)$ is carried to $(1, 1)$, and $(0, 0)$, the dark point, stays.

:::write guess short | A guess
Do you think that $A$ and $B$ must be isomorphic? Answer first for finite groups, and then for all groups. If you have a doubt, which groups would you try?
:::

So how can $A$ be recovered from the product, if one cannot see where it lies?

## Turn groups into numbers

A homomorphism from a group $L$ into $A \times G$ is a pair of homomorphisms, one into $A$ and one into $G$. If all groups are finite, the number of homomorphisms is finite too. Write $\hom(L, G)$ for the number of homomorphisms from $L$ to $G$. Then

:::aloud
$\hom(L, G)$ | the number of homomorphisms from L to G
$\operatorname{inj}(L, G)$ | the number of injective ones
$A \cong B$ | A is isomorphic to B
:::

$$\hom(L, A \times G) = \hom(L, A) \cdot \hom(L, G) .$$

This is an equation between numbers, and with numbers one can calculate.

:::pause
Let $A$, $B$ and $G$ be finite, and let $A \times G \cong B \times G$. What follows for the numbers $\hom(L, A)$ and $\hom(L, B)$?
+++
For every finite group $L$ we have

$$\hom(L, A) \cdot \hom(L, G) = \hom(L, B) \cdot \hom(L, G) .$$

The number $\hom(L, G)$ is not $0$, since there is always the trivial homomorphism. So $\hom(L, A) = \hom(L, B)$.
:::

So nothing is left of the isomorphism except infinitely many equations between numbers. Is this enough to conclude that $A \cong B$?

The numbers do say something. For $L = C_n$, a homomorphism is given by an element $x$ with $x^n = e$. So we know how many solutions this equation has in $A$ and in $B$. From this we know how many elements of each order there are: from the solutions of $x^n = e$ take away the elements whose order is a smaller divisor of $n$.

:::pause no
Do these numbers for the cyclic groups determine a finite group?
+++
Compare $C_4 \times C_4$ with $Q_8 \times C_2$, where $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ is the quaternion group. Both have $16$ elements. In both there are three elements of order two, and all others except the identity have order four. But the first group is abelian and the second is not. So one must use other groups $L$, too.
:::

::drills dividing

## The numbers know the group

:::atom grp.products.hom-counts-determine-group | Enough numbers
Let $G$ and $H$ be finite groups with $\hom(L, G) = \hom(L, H)$ for every finite group $L$. Then $G \cong H$.
:::

Write $\operatorname{inj}(L, G)$ for the number of *injective* homomorphisms from $L$ to $G$. If we knew these numbers, it would be easy.

:::pause
Suppose that $\operatorname{inj}(L, G) = \operatorname{inj}(L, H)$ for all finite groups $L$. Show that $G \cong H$. Which groups $L$ should one take?
+++
Take $L = G$. The identity is an injective homomorphism from $G$ to $G$. So $\operatorname{inj}(G, H) = \operatorname{inj}(G, G) \ge 1$, and there is an injective homomorphism from $G$ to $H$. In the same way, with $L = H$, there is one from $H$ to $G$. So $|G| \le |H| \le |G|$. An injective map between finite sets of the same size is bijective. So $G$ and $H$ are isomorphic.
:::

How do we get from all homomorphisms to the injective ones? Sort them [by their kernels][^kernels]. By the first isomorphism theorem, a homomorphism from $L$ with the kernel $N$ is the same as an injective homomorphism from $L/N$.

[^kernels]: ![kernels]
  The six homomorphisms from the cyclic group $C_6$ to $S_3$, sorted by the number of elements of the kernel, which stands on the left. How many there are stands on the right. None is injective, two come from $C_3$, three from $C_2$, and one is trivial.

:::atom grp.products.hom-counts-determine-group.proof-count-injective-homomorphisms | Sort by the kernel
For finite groups $L$ and $T$

$$\hom(L, T) = \sum_{N} \operatorname{inj}(L/N, T) ,$$

where $N$ runs through the normal subgroups of $L$. The term for $N = \lbrace e \rbrace$ is $\operatorname{inj}(L, T)$. All other terms belong to groups that are smaller than $L$.

We show by induction on $|L|$ that $\operatorname{inj}(L, G) = \operatorname{inj}(L, H)$. Assume this for all groups that are smaller than $L$. Then in

$$\operatorname{inj}(L, T) = \hom(L, T) - \sum_{N \neq \lbrace e \rbrace} \operatorname{inj}(L/N, T)$$

everything on the right is the same for $T = G$ and for $T = H$, the first number by hypothesis and the others by induction. So the left side is the same too.

Now take $L = G$ and $L = H$ as above.
:::

::live grp-products/hom-counts

::drills sorting

:::atom grp.products.cancellation | Cancelling and taking roots
Let $A$, $B$ and $G$ be finite groups.

1. If $A \times G \cong B \times G$, then $A \cong B$.
2. If $A^n \cong B^n$ for some $n \ge 1$, then $A \cong B$.
:::

:::atom grp.products.cancellation.proof-divide-the-hom-counts | Divide the numbers
For the first part we have seen that $\hom(L, A) = \hom(L, B)$ for every finite $L$. So $A \cong B$.

For the second part, a homomorphism into the product $A^n$ of $n$ copies of $A$ consists of $n$ homomorphisms into $A$. So $\hom(L, A)^n = \hom(L, B)^n$. Both $\hom(L, A)$ and $\hom(L, B)$ are positive integers, so they are equal, for every finite $L$. So $A \cong B$.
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
  To make room for $m$ at the first place, move all the others by one place.

:::pause
Where does the proof stop? Look first at $\hom(L, K)$ for a finite group $L$, and then at $L = \mathbb{Z}$.
+++
In $K$ and in $\mathbb{Z}$ no element except the identity has finite order. So if $L$ is finite, there is only the trivial homomorphism into $K$, into $\mathbb{Z}$ and into the trivial group. The numbers are all $1$, and they do not see any difference. At the end the proof takes for $L$ the group itself, and this would have to be $\mathbb{Z}$. But a homomorphism from $\mathbb{Z}$ to $K$ can send $1$ to any element of $K$. So there are infinitely many, and one cannot divide by an infinite number.
:::

::drills swallowing

This group $K$ cannot be generated by finitely many elements. For finitely many sequences are all $0$ from some place on, and so is everything that they generate. Perhaps only such groups make trouble? The simplest infinite group is $\mathbb{Z}$, which is generated by one element.

:::atom grp.products.false-infinite-cyclic-is-cancellable | Not even $\mathbb{Z}$
*"If $A \times \mathbb{Z} \cong B \times \mathbb{Z}$, then $A \cong B$."*

For a number $k$ that is not divisible by $11$ let $G_k$ be the set of pairs $(x, j)$ with $x$ modulo $11$ and an integer $j$. For negative $j$ let $k^j$ be the $|j|$-th power of the inverse of $k$ modulo $11$. The multiplication is

$$(x, j)(x', j') = (x + k^jx',\ j + j') .$$

So $G_k$ is a semidirect product, and conjugation by $(0, 1)$ carries $(x, 0)$ to $(kx, 0)$. We say that one step acts as multiplication by $k$. Take $k = 2$ and $k = 8$. Then $G_2 \times \mathbb{Z} \cong G_8 \times \mathbb{Z}$, but $G_2$ and $G_8$ are not isomorphic.
:::

*The products are isomorphic.* We have $8^7 = 2^{21} = 2$ modulo $11$, because $2^{10} = 1$. So in $G_8$ [seven steps act as one step][^steps] in $G_2$. So $(x, a) \mapsto (x, 7a)$ is an injective homomorphism from $G_2$ to $G_8$. But it reaches only the pairs whose second entry is a multiple of $7$. The further factor $\mathbb{Z}$ helps. Send

$$\big((x, a),\ b\big) \ \longmapsto\ \big((x,\ 7a + 10b),\ 2a + 3b\big) .$$

[^steps]: ![steps]
  The residues $1$ to $10$ modulo $11$, in the order of the powers of $2$. Multiplying by $2$ goes on by one place, multiplying by $8$ by three places. The line makes seven steps of this kind, from $1$ (dark) to $2$ (green).

:::pause
Check that this is a homomorphism from $G_2 \times \mathbb{Z}$ to $G_8 \times \mathbb{Z}$, and that it is bijective.
+++
The element with the integers $a$ and $b$ acts on $x$ by $2^a$, and its image by $8^{7a + 10b} = 2^{21a + 30b}$. Modulo $11$ this is $2^a$, since $2^{10} = 1$. The two integers are added on both sides. So products go to products.

The entry $x$ is unchanged. The map $(a, b) \mapsto (7a + 10b, 2a + 3b)$ is given by a matrix with the determinant $7 \cdot 3 - 10 \cdot 2 = 1$. So one can solve for $a$ and $b$ in integers: if $c = 7a + 10b$ and $d = 2a + 3b$, then $a = 3c - 10d$ and $b = -2c + 7d$.
:::

So these are the numbers that one looks for. Adding $10b$ changes nothing modulo $11$, since $8^{10} = 1$, and $2$ and $3$ are chosen so that the determinant is $1$.

*The groups themselves are not isomorphic.* In both groups the elements of finite order are the $(x, 0)$. The elements of the group act on them by conjugation: $(y, j)$ carries $(x, 0)$ to $(k^jx, 0)$. An isomorphism from $G_2$ to $G_8$ would carry the elements $(x, 0)$ of one group to those of the other. And it would carry $(0, 1)$ to some $(y, j)$ that generates, together with the $(x, 0)$, the whole group $G_8$. This is so only for $j = 1$ and $j = -1$. In $G_2$ the element $(0, 1)$ carries $(x, 0)$ to its second power. In $G_8$ the element $(y, 1)$ carries it to its eighth power and $(y, -1)$ to its seventh, since $8 \cdot 7 = 56 = 1$ modulo $11$. But an isomorphism would need the second power. So there is none.

One further factor $\mathbb{Z}$ gives room for a change of coordinates that $\mathbb{Z}$ alone does not have.

:::recall guess
What did you expect for infinite groups? Which of the two examples would you have found?
:::

::drills steps

## What to take with you

- To recognise an object, one can count the maps from other objects into it. For finite groups these numbers determine the group.
- If a sum contains one term that you want and others that belong to smaller groups, use induction on the size.
- When a proof divides by a number, ask whether it could be zero or infinite.
- To show that two groups are not isomorphic, find a description that every isomorphism must respect, such as the elements of finite order and how the others move them.

:::write whole-proof proof | The theorem from memory
(a) Let $G$ and $H$ be finite groups such that for every finite group $L$ there are as many homomorphisms from $L$ to $G$ as from $L$ to $H$. Prove that $G$ and $H$ are isomorphic.

(b) Let $A$, $B$ and $G$ be finite groups with $A \times G \cong B \times G$. Deduce that $A \cong B$.
:::

## Problems

We write $V_4$ for $C_2 \times C_2$ and $D_4$ for the group of the eight symmetries of a square. An abelian group, written with addition, is the *internal direct product* of two subgroups $A$ and $G$ if $A + G$ is the whole group and $A \cap G = \lbrace 0 \rbrace$. Then it is isomorphic to $A \times G$, by $(a, g) \mapsto a + g$.

::problem x.grp.products.homs-and-automorphisms-of-products.17

::problem x.grp.products.homs-and-automorphisms-of-products.20

::problem x.grp.products.homs-and-automorphisms-of-products.19
