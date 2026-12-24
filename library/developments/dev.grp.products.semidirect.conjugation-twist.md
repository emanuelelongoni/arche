---
id: dev.grp.products.semidirect.conjugation-twist
title: What does the twist of a semidirect product do?
status: draft
commission: twist in docs/proposals/levels/designs/complements.yaml
checks: dev.grp.products.semidirect.conjugation-twist/checks/
purpose: >-
  For a reader who can write the elements of a group as nh with h in a complement: how such elements multiply, how the
  rule becomes a construction of new groups, how to recognise its results, and when the twist can be removed.
assumes:
  - {atom: grp.products.semidirect-unique-factorisation, capability: apply}
  - {atom: grp.products.complement, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.homs.automorphism, capability: apply}
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.zoo.dn, capability: read}
  - {atom: grp.zoo.q8, capability: read}
---

Take a regular pentagon. Reflect it, and then turn it to the left by one fifth of a full turn. You could have had the same result by turning first and reflecting afterwards. But then you would have had to turn [to the right][^mirror].

[^mirror]: ![mirror]
  In a mirror a turn goes the other way.

Let $r$ be the turn to the left and $s$ the reflection, and in a product let the right factor act first. Then

$$rs = sr^{-1}, \qquad \text{or} \qquad srs^{-1} = r^{-1} .$$

The rotations form a normal subgroup $N$, and $H = \lbrace e, s \rbrace$ is a complement of $N$. So every symmetry of the pentagon is $r^i s^j$ in one way, with $i$ modulo $5$ and $j$ modulo $2$. To multiply two of them we have to move $s$ past a rotation, and on the way the rotation is inverted. This is the *twist*.

It is the same for a polygon with seven corners.

::check check-08

## How $n$ and $h$ multiply

Now let $H$ be a complement of a normal subgroup $N$ in any group $G$. To bring $(nh)(n'h')$ into the form "element of $N$ times element of $H$", move $h$ past $n'$:

$$nh \cdot n'h' = n\,(hn'h^{-1}) \cdot hh' .$$

So the element $h$ does something to $n'$: it conjugates it. Let us write $\varphi_h(n') = hn'h^{-1}$. In the pentagon $\varphi_s$ inverts each rotation. Whoever knows $N$, $H$ and all the maps $\varphi_h$ can multiply in $G$. If each $\varphi_h$ is the identity, there is no twist.

Does one need $G$ at all? Let $N$ and $H$ be two groups that have nothing to do with one another, and choose for each $h$ a map $\varphi_h \colon N \to N$. On the pairs $(n, h)$ define a product by the same rule:

$$(n, h)(n', h') = \bigl(n\,\varphi_h(n'),\ hh'\bigr) .$$

When is this a group?

:::pause
Compute the first coordinate of $\bigl((n, h)(n', h')\bigr)(n'', h'')$ and of $(n, h)\bigl((n', h')(n'', h'')\bigr)$. Which properties of the maps $\varphi_h$ are enough to make the two agree?
+++
The first is $n\,\varphi_h(n')\,\varphi_{hh'}(n'')$. The second is $n\,\varphi_h\bigl(n'\,\varphi_{h'}(n'')\bigr)$.

They agree if $\varphi_h$ respects products in $N$, for then the second is $n\,\varphi_h(n')\,\varphi_h(\varphi_{h'}(n''))$, and if moreover $\varphi_{hh'} = \varphi_h \circ \varphi_{h'}$.
:::

Conjugation has both properties, and it can be undone. So let us ask for these three things. The first and the last say that each $\varphi_h$ is an automorphism of $N$. The second says that $h \mapsto \varphi_h$ is a homomorphism.

:::atom grp.products.semidirect-product | The semidirect product
Let $N$ and $H$ be groups and $\varphi \colon H \to \operatorname{Aut}(N)$ a homomorphism. The *semidirect product* $N \rtimes_\varphi H$ is the set of pairs $(n, h)$ with the multiplication

$$(n, h)(n', h') = \bigl(n\,\varphi_h(n'),\ hh'\bigr) .$$

If $\varphi_h$ is the identity for every $h$, one says that the action is trivial.
:::

:::atom grp.products.semidirect-product-is-a-group | It is a group
The semidirect product $N \rtimes_\varphi H$ is a group. The identity is $(e, e)$, and

$$(n, h)^{-1} = \bigl(\varphi_{h^{-1}}(n^{-1}),\ h^{-1}\bigr) .$$

If $N$ and $H$ are finite, it has $|N| \cdot |H|$ elements.
:::

What can happen if the maps $\varphi_h$ only permute the elements of $N$, and do not respect its multiplication?

::check check-04

## New groups

For cyclic groups an action is one number. Let the generator $1$ of $\mathbb{Z}/m$ act on $\mathbb{Z}/n$ by multiplication by $t$. This is an automorphism if $t$ and $n$ are coprime. And since $1$ added to itself $m$ times is $0$, multiplying $m$ times by $t$ must change nothing: $t^m \equiv 1 \pmod n$. The group is called $C_n \rtimes_t C_m$, and its product is

$$(x, j)(y, k) = (x + t^j y,\ j + k) .$$

The symmetries of the pentagon are $C_5 \rtimes_{-1} C_2$.

::check check-03

So the first triple gives a group of order $21$. Not all its elements commute, since $t = 2$ is not $1$ modulo $7$. And $3^3 = 27$ is $1$ modulo $13$, so there is one of order $39$.

::check check-09

## Seen from inside

We began with a group and a complement, and arrived at pairs. Do we get back what we put in?

:::atom grp.products.semidirect-structure | The two factors inside
In $N \rtimes_\varphi H$ the pairs $(n, e)$ form a normal subgroup $\widehat{N}$ isomorphic to $N$. The pairs $(e, h)$ form a subgroup $\widehat{H}$ isomorphic to $H$, and it is a complement of $\widehat{N}$. And

$$(e, h)\,(n, e)\,(e, h)^{-1} = \bigl(\varphi_h(n),\ e\bigr) .$$
:::

So the maps $\varphi_h$, which we could choose, have become conjugation in the new group.

:::atom grp.products.internal-semidirect-product | Recognising a semidirect product
Let $N$ be a normal subgroup of $G$ with a complement $H$, and let $\varphi_h(n) = hnh^{-1}$. Then $(n, h) \mapsto nh$ is an isomorphism from $N \rtimes_\varphi H$ to $G$.
:::

The next example shows what to look for.

:::atom grp.products.eg-affine-maps | Stretching and shifting
Let $F$ be a field. The maps $x \mapsto ax + b$ with $a \ne 0$ form a group. The shifts $x \mapsto x + b$ form a normal subgroup $N$, and the maps $x \mapsto ax$ a complement $H$. Conjugation by $x \mapsto ax$ turns the shift by $b$ into the shift by $ab$. So $H$ acts on $N$ by multiplication.
:::

Sometimes one sees both subgroups at once, from a single map.

:::atom grp.products.semidirect-by-retraction | A map that gives both subgroups
Let $f \colon G \to G$ be a homomorphism with $f \circ f = f$. Then the kernel $N$ of $f$ has the complement $H = f(G)$. Every pair of a normal subgroup $N$ and a complement $H$ comes from exactly one such map, $nh \mapsto h$.
:::

:::pause
The invertible upper triangular matrices of a given size form a group. Replace in each of them all entries above the diagonal by $0$. Is this such a map? What are $N$ and $H$?
+++
The diagonal of a product of two upper triangular matrices is the product of their diagonals. So the map is a homomorphism, and doing it twice is the same as doing it once. Its kernel $N$ consists of the matrices with only $1$ on the diagonal, and $H$ consists of the diagonal matrices.
:::

A complement satisfies two conditions. What if we forget one of them?

:::atom grp.products.false-trivial-intersection-not-needed | Is it enough that $NH = G$?
*"If $N$ is normal in $G$ and $NH = G$, then $G$ is isomorphic to $N \rtimes_\varphi H$, with $\varphi_h(n) = hnh^{-1}$."*

In the quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ take $N = \langle i \rangle$ and $H = \langle j \rangle$. Then $NH = Q_8$. But there are $16$ pairs, and $Q_8$ has $8$ elements.
:::

The map $(n, h) \mapsto nh$ still is a homomorphism onto the group. But it is no longer injective.

::check check-07

## When there is no twist

If all $\varphi_h$ are the identity, the rule is $(n, h)(n', h') = (nn', hh')$. This is the direct product. How does one see it in a group $G$ with a normal subgroup $N$ and a complement $H$?

:::pause
Suppose that $H$ is normal too. Look at $hnh^{-1}n^{-1}$. In which subgroups does it lie?
+++
It is $(hnh^{-1})\,n^{-1}$, a product of two elements of $N$. It is also $h\,(nh^{-1}n^{-1})$, a product of two elements of $H$. So it lies in $N \cap H$ and is $e$. Hence $hn = nh$.
:::

:::atom grp.products.normal-complement-criteria | Three tests
Let $H$ be a complement of the normal subgroup $N$ in $G$. The following say the same:

- $H$ is normal in $G$;
- every element of $H$ commutes with every element of $N$;
- the map $nh \mapsto n$ is a homomorphism from $G$ to $N$.

In this case $(n, h) \mapsto nh$ is an isomorphism from the direct product $N \times H$ to $G$. One calls $N$ and $H$ *direct factors* of $G$.
:::

:::atom grp.products.semidirect-direct-iff-trivial-action | The same for pairs
In $N \rtimes_\varphi H$ the complement $\widehat{H}$ is normal exactly when the action $\varphi$ is trivial.
:::

::check check-10

## A twist that can be removed

Let $H = \lbrace e, u \rbrace$ have two elements, and let $u$ act on $S_3$ by conjugation with $(1\,2)$. The action is not trivial. So $\widehat{H}$ is not normal in $G = S_3 \rtimes_\varphi H$. Yet $G$ is isomorphic to $S_3 \times H$. How can that be?

:::pause
In $G$ look at the element $z = ((1\,2),\ u)$. What does conjugation by $z$ do to $\widehat{S_3}$? What is $z^2$?
+++
Conjugation by $(e, u)$ is conjugation by $(1\,2)$, and then the factor $(1\,2)$ conjugates once more. Together they do nothing, since $(1\,2)^2 = e$. So $z$ commutes with all elements of $\widehat{S_3}$.

And $z^2 = \bigl((1\,2) \cdot (1\,2)(1\,2)(1\,2),\ u^2\bigr) = (e, e)$. So $\lbrace e, z \rbrace$ is another complement of $\widehat{S_3}$, and this one is normal, since it commutes with $\widehat{S_3}$.
:::

We had chosen the wrong complement. The twist belongs to a complement, and not to the group alone.

:::atom grp.products.inner-action-gives-direct-product | Conjugation by elements of $N$
Let $t \colon H \to N$ be a homomorphism, and let $h$ act on $N$ as conjugation by $t(h)$. Then $N \rtimes_\varphi H$ is isomorphic to $N \times H$. The elements $(t(h)^{-1},\ h)$ form a normal complement of $\widehat{N}$.
:::

Here $t$ is a homomorphism. It is not enough that each $\varphi_h$ is conjugation by some element of $N$.

:::atom grp.products.false-inner-action-gives-direct-product | Is any inner action harmless?
*"If each $\varphi_h$ is conjugation by an element of $N$, then $N \rtimes_\varphi H$ is isomorphic to $N \times H$."*

Let $H = \lbrace e, u \rbrace$ act on $Q_8$, where $u$ acts as conjugation by $i$. This is an action, since $i^2 = -1$ commutes with everything. The square of $(q, u)$ is $(q \cdot iqi^{-1},\ e)$, and this is the identity for the six elements $q = \pm 1, \pm j, \pm k$. With $(-1, e)$ there are seven elements of order two. In $Q_8 \times H$ there are only three.
:::

:::pause
Why does the method of $S_3$ fail here? Try $z = (i^{-1}, u)$.
+++
It does commute with $\widehat{Q_8}$. But $z^2 = (i^{-1} \cdot i\,i^{-1}\,i^{-1},\ e) = (i^{-2}, e) = (-1, e)$, which is not the identity. With $-i^{-1}$ in place of $i^{-1}$ it is the same. No element of order two in $Q_8$ acts as $i$ does.
:::

## What to take with you

- To turn a rule that you observe into a construction, forget where it came from, and ask which properties are needed to make it work. Here two properties of conjugation were enough for associativity.
- To recognise a semidirect product, look for a normal subgroup and a complement, or for a homomorphism $f$ from the group to itself with $f \circ f = f$.
- If a complement is not normal, another one may be. Before you say that a group is not a direct product, look at the other complements.

## Problems

::problem x.grp.products.internal-semidirect-product.01

::problem x.grp.products.semidirect-product.12

::problem x.grp.products.complements-and-splitting.03
