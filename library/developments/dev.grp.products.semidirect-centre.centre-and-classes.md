---
id: dev.grp.products.semidirect-centre.centre-and-classes
title: What are the centre and the classes of a semidirect product?
status: draft
commission: centre-and-classes in docs/proposals/levels/designs/complements.yaml
purpose: >-
  For a reader who can multiply in a semidirect product: how the centre, the orders of elements, the conjugacy classes
  and the subgroups above the normal factor are read from the action.
raised: 2026-12-27
assumes:
  - {atom: grp.products.semidirect-product, capability: apply}
  - {atom: grp.products.semidirect-structure, capability: apply}
  - {atom: grp.actions.conjugacy-class, capability: apply}
  - {atom: grp.sylow.nonabelian-order-pq-is-affine, capability: read}
---

Let $C_4$ act on $C_5$. The generator can invert every element, or it can double every element. In both cases we get a group with $20$ elements, the pairs $(x, j)$ with $x$ modulo $5$ and $j$ modulo $4$. The rule is

$$(x, j)(y, k) = (x + t^jy,\ j + k)$$

with $t = -1$ in the first group and $t = 2$ in the second. Both are possible, since $(-1)^4 = 1$ and $2^4 = 1$ modulo $5$. In which of them does something besides the identity commute with everything?

:::write guess line | A guess
In the first group, in the second, in both or in neither? Is there an element that you would try first?
:::

Look at $(0, 2)$. In the first group it acts by $(-1)^2 = 1$, that is, not at all. In the second it acts by $2^2 = 4$, and this is not $1$ modulo $5$. The answer seems to lie in the action. Let us find out how much of the group can be read from it: the centre and the orders of elements in general, and the conjugacy classes for one family of groups.

## The centre

We want all $(n, h)$ in $N \rtimes_\varphi H$ that commute with every element. It is not necessary to test every element. If something commutes with two elements, it commutes with their product. So it is enough to test the elements $(m, e)$ and $(e, k)$, for these generate the group.

:::pause
Compute $(n, h)(m, e)$ and $(m, e)(n, h)$. When are they equal? Do the same with $(e, k)$.
+++
The first two are $(n\,\varphi_h(m),\ h)$ and $(mn,\ h)$. They are equal exactly when $\varphi_h(m) = n^{-1}mn$.

With $(e, k)$ we get $(n,\ hk)$ and $(\varphi_k(n),\ kh)$. They are equal exactly when $\varphi_k(n) = n$ and $hk = kh$.
:::

:::atom grp.products.semidirect-centre | Three conditions
The element $(n, h)$ of $N \rtimes_\varphi H$ commutes with every element exactly when

1. $h$ commutes with every element of $H$,
2. $n$ is fixed by the action of every element of $H$, and
3. $h$ acts on $N$ as conjugation by $n^{-1}$, that is, by $m \mapsto n^{-1}mn$.

If $N$ is abelian, the last condition says that $h$ acts trivially.
:::

:::aloud
$N \rtimes_\varphi H$ | the semidirect product of N and H along phi
$\varphi_h(m)$ | phi h of m
$t^j y$ | t to the j, times y
:::

For the first group with $20$ elements this means that $-x = x$ modulo $5$, so $x = 0$, and that $(-1)^j = 1$, so $j$ is $0$ or $2$. The centre has two elements. In the second group $2x = x$ gives $x = 0$, and $2^j = 1$ gives $j = 0$. [The centre is trivial][^twenty].

[^twenty]: ![twenty]
  The two groups, with $x$ to the right and $j$ upwards. On the left for $t = -1$, on the right for $t = 2$. The dark elements commute with everything.

:::recall guess
In the first group $(0, 2)$ commutes with everything. In the second only the identity does.
:::

:::atom grp.products.eg-c5-by-c4-actions | The other two actions
The generator of $C_4$ can act on $C_5$ as multiplication by $t = 1, 2, 3$ or $4$. We have seen $t = 2$, and $t = 4$, which is $-1$. For $t = 1$ the group is abelian, and its centre has $20$ elements. For $t = 3$ the group is isomorphic to the one for $t = 2$, because $3 = 2^3$, and one may take another generator of $C_4$. So its centre is trivial too. So the size of the centre tells the three groups apart.
:::

:::pause
If $N$ is not abelian, a central element may have an $h$ that does act. Let $C_2 = \lbrace e, u \rbrace$, and let $u$ act on $S_3$ as conjugation by $(1\,2)$. Find all elements of the centre.
+++
The element $(n, u)$ is central when $u$ acts as conjugation by $n^{-1}$. So take $n = (1\,2)$, which is its own inverse. No other $n$ gives the same conjugation, because only $e$ commutes with all of $S_3$. And $(1\,2)$ is fixed by the action. So $((1\,2), u)$ commutes with everything. For the same reason $(n, e)$ is central only for $n = e$. So the centre has two elements. The action of $u$ and the conjugation by $(1\,2)$ cancel each other.
:::

::live grp-products/cyclic-twist show=centre

::drills centre

## Powers

What is the order of an element? Multiply $(n, h)$ by itself: $(n, h)^2 = (n\,\varphi_h(n),\ h^2)$. Each new factor $n$ stands behind one more $h$, so it is changed by one more step of the action.

:::atom grp.products.semidirect-inverse-and-powers | The power of a pair
For $m \ge 1$,

$$(n, h)^m = \bigl(n \cdot \varphi_h(n) \cdot \varphi_{h^2}(n) \cdots \varphi_{h^{m-1}}(n),\ h^m\bigr) .$$

In general this is not $(n^m, h^m)$.
:::

:::atom grp.products.eg-order-21 | In a group with 21 elements
Write $C_n \rtimes_t C_m$ for the group of the pairs $(x, j)$, with $x$ modulo $n$ and $j$ modulo $m$, in which the generator of $C_m$ acts as multiplication by $t$. Here $t^m$ must be $1$ modulo $n$. In $C_7 \rtimes_2 C_3$ we have $(1, 1)^3 = (1 + 2 + 4,\ 3) = (0, 0)$. So $(1, 1)$ has order $3$, although $1$ has order $7$ in $C_7$.
:::

The first entry walks around the remainders and [comes back][^powers].

[^powers]: ![powers]
  The first entries of $(1, 1)$, $(1, 1)^2$ and $(1, 1)^3$ modulo $7$. The steps are $1$, $2$ and $4$, and the third leads back to $0$.

:::pause
Modulo $9$ we have $4^3 = 64 = 1$. What is the order of $(1, 1)$ in $C_9 \rtimes_4 C_3$? And what is the order of $(3, 1)$?
+++
Here $1 + 4 + 16 = 21 = 3$ modulo $9$, so $(1, 1)^3 = (3, 0)$. This has order $3$, and so $(1, 1)$ has order $9$. For $(3, 1)$ the sum is multiplied by $3$, and $9 = 0$. So $(3, 1)$ has order $3$.
:::

::live grp-products/cyclic-twist show=powers

::drills powers

## The classes of a group of maps

Let $q$ be a prime. The maps $x \mapsto cx + k$ of the remainders modulo $q$, with $c \neq 0$, form a group under composition. If we allow only the numbers $c$ of a subgroup $U$ of the multiplicative group, we get a subgroup $G_U$. It is a semidirect product: the *translations* $x \mapsto x + k$ form the normal factor, and $U$ acts on them by multiplication. If $U$ has $d$ elements, $G_U$ has $qd$.

Which maps are conjugate? To conjugate means to look at the same map after a change of the coordinate $x$. Every element of $G_U$ is a multiplication followed by a shift. So there are two kinds of change.

*Multiply the coordinate by $u$, with $u$ in $U$.* The translation by $s$ becomes $x \mapsto u(u^{-1}x + s) = x + us$, the translation by $us$.

*Shift the coordinate by $s$.* The map $x \mapsto cx + k$ becomes $x \mapsto c(x - s) + k + s$, and this is $x \mapsto cx + k + (1 - c)s$.

:::pause
Let $c \neq 1$. Which values can $k + (1 - c)s$ take, if $s$ runs through all remainders modulo $q$?
+++
All of them, and each once. Since $1 - c \neq 0$ and $q$ is prime, one can divide by $1 - c$ and solve for $s$. So all $q$ maps with the same $c$ are conjugate.
:::

:::atom grp.products.affine-subgroup-conjugacy-classes | All classes
Let $q$ be a prime and let $U$ be a subgroup with $d$ elements of the multiplicative group modulo $q$. The conjugacy classes of $G_U$ are

- the identity,
- $\frac{q-1}{d}$ classes with $d$ translations each: for $s$ and $s'$ different from $0$, the translations by $s$ and by $s'$ are conjugate exactly when $s' = us$ for some $u$ in $U$,
- $d - 1$ classes with $q$ elements each: for every $c \neq 1$ in $U$, all maps $x \mapsto cx + k$.
:::

:::atom grp.products.affine-subgroup-conjugacy-classes.proof-conjugate-by-multipliers-and-by-translations | Two changes of the coordinate
A translation is not changed by a shift. So the conjugates of the translation by $s$ are the translations by $us$, with $u$ in $U$. For $s \neq 0$ these are $d$ different ones, a coset of $U$. There are $\frac{q-1}{d}$ cosets.

The number $c$ of a map does not change under conjugation, because $x \mapsto cx + k$ is sent to $c$ by a homomorphism into an abelian group. And for $c \neq 1$ the shifts already reach every $k$.
:::

For $q = 7$ and $U = \lbrace 1, 2, 4 \rbrace$ [there are five classes][^classes], and $21 = 1 + 3 + 3 + 7 + 7$.

[^classes]: ![classes]
  The $21$ maps $x \mapsto cx + k$ modulo $7$, with $k$ to the right. In the lowest row $c = 1$: beside the identity $e$ there are two classes of translations, one dark and one hollow. The two framed rows, $c = 2$ and $c = 4$, are one class each.

One can see the last classes in another way. If $c \neq 1$, then $x = cx + k$ has exactly one solution. So the map $x \mapsto cx + k$ [leaves exactly one $x$ in its place][^fixed]. A shift of the coordinate by $s$ moves this point by $s$, and so it can be moved to any place. The number $c$ and this point $p$ determine the map, for it is $x \mapsto c(x - p) + p$. So all maps with the same $c$ are conjugate. A translation other than the identity leaves no $x$ in its place.

[^fixed]: ![fixed]
  Two conjugate maps modulo $7$. The large dot stays in its place: the first map leaves $0$ in its place, and the second $6$. The arrows have the same pattern, moved around the circle.

::live grp-products/cyclic-twist show=classes

::drills classes

## Every group of order $pq$

Let $p < q$ be primes. If a group with $pq$ elements is not abelian, then $p$ divides $q - 1$, and [the group is one of these groups of maps](/atom/grp.sylow.nonabelian-order-pq-is-affine), with $d = p$. So we know its classes.

:::atom grp.products.nonabelian-order-pq-class-equation | The class equation
Let $p < q$ be primes, and let $G$ be a non-abelian group with $pq$ elements. Then

$$pq = 1 + \frac{q - 1}{p} \cdot p + (p - 1) \cdot q .$$

There are $\frac{q-1}{p}$ classes with $p$ elements each, and they contain the elements of order $q$. There are $p - 1$ classes with $q$ elements each, and they contain the elements of order $p$. The centre is trivial.
:::

:::pause
A normal subgroup is a union of classes, and one of them is $\lbrace e \rbrace$. Use this and $21 = 1 + 3 + 3 + 7 + 7$ to find all normal subgroups of the non-abelian group with $21$ elements.
+++
Its size divides $21$, so it is $1$, $3$, $7$ or $21$. For $3$ we would have to add classes with two elements in all to the identity, but every other class has at least three. For $7$ there is only $1 + 3 + 3$, the elements of order $7$ together with $e$. This is the subgroup with $7$ elements. So the normal subgroups are $\lbrace e \rbrace$, this one, and the whole group.
:::

::drills unions

## Subgroups that contain $N$

What else can be read from the parts? Let $G$ have a normal subgroup $N$ with a complement $H$. A subgroup $K$ that contains all of $N$ is easy to describe. If $nh$ is in $K$, then $h$ is in $K$ too, because $n$ is. So $K$ consists of all $nh$ with $n$ in $N$ and $h$ in $K \cap H$. In the quotient $G/N$, which is a copy of $H$, the subgroup $K/N$ corresponds to $K \cap H$. And a subgroup that contains $N$ is normal in $G$ exactly when its image is normal in $G/N$.

:::atom grp.products.semidirect-intermediate-subgroups | Between $N$ and $G$
Let $H$ be a complement of the normal subgroup $N$ of $G$. The subgroups $K$ of $G$ that contain $N$ correspond to the subgroups $L$ of $H$, by $L = K \cap H$ and $K = NL$. In $K$ the subgroup $L$ is a complement of $N$. And $K$ is normal in $G$ exactly when $L$ is normal in $H$.
:::

For subgroups that do not contain $N$ one must be careful.

:::atom grp.products.false-subgroups-of-semidirect-split | Does every subgroup split?
*"If $H$ is a complement of $N$ in $G$, then every subgroup $K$ of $G$ is the product of $K \cap N$ and $K \cap H$."*

In $S_3$ let $N$ be the subgroup of order $3$ and $H = \lbrace e, (1\,2) \rbrace$. The subgroup $K = \lbrace e, (1\,3) \rbrace$ meets both $N$ and $H$ only in $e$. So the product of the two intersections is $\lbrace e \rbrace$, and not $K$.
:::

The element $(1\,3)$ is a product $nh$, [as every element is][^diagonal]. But neither $n$ nor $h$ is in $K$.

[^diagonal]: ![diagonal]
  The six products $nh$, where $h$ is applied first. The coloured row is $N$, the framed column is $H$, and the dark dots are $K$.

::drills parts

## What to take with you

- To test whether something commutes with a whole group, test it on generators.
- The first entry of a product is not computed by itself, because the second entries act on it. In a power, each step of the action leaves its trace in the first entry.
- Conjugation is a change of coordinates. Ask which changes you have, and what each of them can move.
- The sizes of the classes are a tool: a normal subgroup is made of whole classes, and its size must be a divisor.

:::write whole-proof proof | One proof from memory
Let $N$ and $H$ be abelian groups, and let $H$ act on $N$ by automorphisms $\varphi_h$. Prove that an element $(n, h)$ of $N \rtimes_\varphi H$ commutes with every element if and only if $\varphi_h$ is the identity and $\varphi_k(n) = n$ for every $k$ in $H$.
+++ hint
It is enough to test the elements $(m, e)$ and $(e, k)$. Why?
+++
Every element $(m, k)$ is the product $(m, e)(e, k)$. If $(n, h)$ commutes with two elements, it commutes with their product. So $(n, h)$ commutes with every element if and only if it commutes with all $(m, e)$ and all $(e, k)$.

We have $(n, h)(m, e) = (n\,\varphi_h(m), h)$ and $(m, e)(n, h) = (mn, h)$. Since $N$ is abelian, $mn = nm$, and the two are equal if and only if $\varphi_h(m) = m$. For all $m$ together this says that $\varphi_h$ is the identity.

We have $(n, h)(e, k) = (n, hk)$, because $\varphi_h(e) = e$, and $(e, k)(n, h) = (\varphi_k(n), kh)$. Since $H$ is abelian, $hk = kh$, and the two are equal if and only if $\varphi_k(n) = n$. This must hold for every $k$.
:::

## Problems

Here $C_n \rtimes_t C_m$ is the group of pairs with the rule $(x, j)(y, k) = (x + t^jy,\ j + k)$, and in $N \rtimes_\varphi H$ we write $\widehat{N}$ for the set of all pairs $(n, e)$. The *centraliser* of a subgroup consists of the elements that commute with each of its elements.

::problem x.grp.products.semidirect-product.08

::problem x.grp.products.semidirect-product.07

::problem x.grp.products.semidirect-product.14
