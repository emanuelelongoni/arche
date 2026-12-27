---
id: dev.grp.products.semidirect.same-twist
title: When do two twists give the same group?
status: draft
commission: same-twist in docs/proposals/levels/designs/complements.yaml
purpose: >-
  For a reader who can multiply in a semidirect product: when two actions give isomorphic products, why for a finite
  cyclic acting group only the image of the action counts, and when the action can be recovered from the group.
raised: 2026-12-27
assumes:
  - {atom: grp.products.semidirect-product, capability: apply}
  - {atom: grp.products.semidirect-structure, capability: apply}
  - {atom: grp.products.complements-are-isomorphic, capability: read}
  - {atom: grp.sylow.conjugacy, capability: apply}
---

Take the pairs $(x, j)$ with $x$ modulo $7$ and $j$ modulo $3$, and multiply them by the rule

$$(x, j)(y, k) = (x + 2^j y,\ j + k) .$$

This is a semidirect product, for $2^3 = 8$ is $1$ modulo $7$. The second factor $C_3$ acts on the first factor $C_7$, and its generator [doubles][^seven]. An action that is not trivial we also call a *twist*. But $4$ also has the property that $4^3 = 64$ is $1$ modulo $7$. So one can take $4^j$ in place of $2^j$. Write $C_7 \rtimes_2 C_3$ and $C_7 \rtimes_4 C_3$ for the two groups. They have different multiplications. Are they really two groups?

[^seven]: ![seven]
  Multiplication by $2$ on the remainders modulo $7$ other than $0$. Follow the arrows backwards, and you see multiplication by $4$.

And here are three more. Modulo $8$ the squares of $3$, $5$ and $7$ are all $1$. So a group with two elements can act on $C_8$ by multiplying with $3$, or with $5$, or with $7$. 

:::write guess line | A guess
How many different groups do these five actions give, if isomorphic groups are counted once?
:::

## Two that are the same

Modulo $7$ we have $2 \cdot 4 = 1$. So multiplying by $4$ undoes doubling, and $4^{-j} = 2^j$. The two actions do the same things, only in the opposite order. This suggests that we rename the elements of $C_3$: send $(x, j)$ to $(x, -j)$.

:::aloud
$C_7 \rtimes_2 C_3$ | the semidirect product of C seven and C three, with the twist two
$\theta(x, j) = (x, -j)$ | theta sends x, j to x, minus j
$4^{-j} = 2^j$ | four to the minus j is two to the j
:::

:::pause
Check that $\theta(x, j) = (x, -j)$ is a homomorphism from $C_7 \rtimes_2 C_3$ to $C_7 \rtimes_4 C_3$.
+++
In the first group the product is $(x + 2^jy,\ j + k)$, and $\theta$ sends it to $(x + 2^jy,\ -j - k)$. In the second group the product of the images is

$$(x, -j)(y, -k) = (x + 4^{-j}y,\ -j - k) .$$

Since $4^{-j} = 2^j$, the two agree.
:::

And $\theta$ is a bijection, because changing the sign of $j$ twice changes nothing. So $\theta$ is an isomorphism. The two rules give one group with two sets of names.

::drills rename

## Three that are different

Now look at $C_8 \rtimes_t C_2$ for $t = 3, 5, 7$. The group $C_2$ has only one generator, so there is nothing to rename. But this proves nothing yet: there could be an isomorphism of quite another kind. To show that the groups are different we need something that every isomorphism keeps. Count the elements of order two.

The square of $(x, 1)$ is $(x + tx,\ 0)$. So $(x, 1)$ has order two exactly when $(1 + t)x = 0$ modulo $8$.

[^squares]: ![squares]
  The eight elements $(x, 1)$ for $t = 3$, $5$ and $7$. The dark ones have order two.

:::atom grp.products.pair-c7-by-c3-and-c8-by-c2 | One group, and three groups
The groups $C_7 \rtimes_2 C_3$ and $C_7 \rtimes_4 C_3$ are isomorphic.

In $C_8 \rtimes_t C_2$ [there are four, two or eight elements $(x, 1)$ of order two][^squares], for $t = 3, 5, 7$. Together with $(4, 0)$ this makes $5$, $3$ and $9$. So no two of these three groups are isomorphic.
:::

::drills order-two

:::recall guess
There are four groups: one for $C_7$ and three for $C_8$.
:::

What is the difference between the two cases? Both times the acting group is cyclic, and both times the numbers compared have the same order. But $2$ and $4$ have the same powers $1, 2, 4$. The numbers $3$, $5$ and $7$ do not: the powers of $3$ are $1, 3$, and those of $5$ are $1, 5$.

## Renaming both factors

Let $\varphi$ and $\psi$ be two actions of $H$ on $N$. An element $h$ of $H$ acts by the automorphism $\varphi_h$ in the first, and by $\psi_h$ in the second. We may rename the elements of $H$ by an automorphism $\beta$ of $H$, and those of $N$ by an automorphism $\alpha$ of $N$. When does this turn the first multiplication into the second?

The product $(n, h)(n', h') = (n\,\varphi_h(n'),\ hh')$ contains the action in one place only. To act first and rename afterwards must be [the same as to rename first and act afterwards][^renaming].

[^renaming]: ![renaming]
  Above $h$ acts, by $\varphi_h$. Below $\beta(h)$ acts, by $\psi_{\beta(h)}$. Both ways from the upper left to the lower right must give the same element of $N$.

$$\alpha(\varphi_h(n)) = \psi_{\beta(h)}(\alpha(n)) \qquad \text{for all } n \text{ and } h .$$

If there are such $\alpha$ and $\beta$, call the two actions *equivalent*. One can also write the condition as $\psi_{\beta(h)} = \alpha\varphi_h\alpha^{-1}$.

Inside a product $N \rtimes H$ we write $N$ also for the set of the pairs $(n, e)$, and $H$ for the set of the pairs $(e, h)$.

:::atom grp.products.semidirect-isomorphism-criterion | Equivalent actions
Let $\varphi$ and $\psi$ be actions of $H$ on $N$. If they are equivalent, by $\alpha$ and $\beta$, then

$$\theta(n, h) = (\alpha(n), \beta(h))$$

is an isomorphism from $N \rtimes_\varphi H$ to $N \rtimes_\psi H$. Conversely, every isomorphism that carries $N$ to $N$ and $H$ to $H$ is of this form, with $\alpha$ and $\beta$ that satisfy the condition.
:::

:::atom grp.products.semidirect-isomorphism-criterion.proof-check-the-explicit-map | Check the map
Apply $\theta$ to $(n, h)(n', h') = (n\,\varphi_h(n'),\ hh')$. The result is $(\alpha(n) \cdot \alpha(\varphi_h(n')),\ \beta(h)\beta(h'))$. The condition replaces $\alpha(\varphi_h(n'))$ by $\psi_{\beta(h)}(\alpha(n'))$. What we get is the product of $(\alpha(n), \beta(h))$ and $(\alpha(n'), \beta(h'))$ in the second group. And $\theta$ is a bijection, because $\alpha$ and $\beta$ are.

Conversely, let $\theta$ be an isomorphism that carries $N$ to $N$ and $H$ to $H$. On $N$ it is an automorphism $\alpha$, and on $H$ an automorphism $\beta$. So $\theta(n, h) = \theta(n, e)\,\theta(e, h) = (\alpha(n), \beta(h))$. In the first group $(e, h)(n, e)(e, h)^{-1} = (\varphi_h(n), e)$. Apply $\theta$ to both sides, and the condition appears.
:::

For $C_7$ we had $\alpha(x) = x$ and $\beta(j) = -j$.

## A cyclic group acts

Let $H$ be cyclic, generated by $u$. Then the action is known as soon as one knows the automorphism $\varphi_u$. All the automorphisms by which $H$ acts are the powers of this one. They form the *image* $\varphi(H)$, a cyclic subgroup of $\operatorname{Aut}(N)$.

:::atom grp.products.semidirect-cyclic-acting-group | Only the image counts
Let $H$ be a finite cyclic group. Two actions $\varphi$ and $\psi$ of $H$ on $N$ are equivalent exactly when their images are conjugate subgroups of $\operatorname{Aut}(N)$. In this case the two products are isomorphic.
:::

:::atom grp.products.semidirect-cyclic-acting-group.proof-change-the-generator | Change the generator
If the actions are equivalent, then $\psi(H) = \alpha\varphi(H)\alpha^{-1}$.

Conversely, let $\psi(H) = \alpha\varphi(H)\alpha^{-1}$. Then $\alpha\varphi_u\alpha^{-1}$ is a generator of $\psi(H)$, and so is $\psi_u$. So $\alpha\varphi_u\alpha^{-1} = \psi_u^k$, where $k$ is prime to the number $d$ of elements of $\psi(H)$.

We want to take $\beta(u) = u^k$. This is an automorphism of $H$ exactly when $k$ is prime to $m = |H|$, and we only know that it is prime to the divisor $d$ of $m$. But $k$ may be changed by multiples of $d$, because $\psi_u$ has order $d$. Let $s$ be the product of all primes that divide $m$, but neither $d$ nor $k$. Now let $r$ be a prime that divides $m$. If $r$ divides $k$, it divides neither $d$ nor $s$. If it does not divide $k$, it divides $d$ or $s$. So $r$ divides exactly one of the numbers $k$ and $ds$, and not their sum. Therefore $k + ds$ is prime to $m$.

With this number in place of $k$ we have $\psi_{\beta(u)} = \alpha\varphi_u\alpha^{-1}$. What holds for the generator $u$ holds for all its powers. So the actions are equivalent.
:::

:::pause
The group $C_4$ can act on $C_5$ by letting its generator multiply by $1$, $2$, $3$ or $4$. How many different groups can there be at most, by this statement?
+++
Three. The powers of $2$ and the powers of $3$ are the same, namely all four numbers. The powers of $4$ are $1$ and $4$. The group $\operatorname{Aut}(C_5)$ is abelian, so conjugate subgroups are equal. There are three images, and so at most three groups. We shall soon see that there are exactly three.
:::

:::note
![images]
*Three images.* The automorphisms of $C_5$ are the multiplications by $1, 2, 4, 3$, here as the powers of $2$ around a circle. The dark ones occur if the generator of $C_4$ acts by $1$, by $4$, and by $2$ or $3$.
:::

::live grp-products/cyclic-twist show=orders

::drills images

Where was it used that $H$ is finite and cyclic? Drop either word, and the statement fails.

:::atom grp.products.false-same-image-same-product | Is the image always enough?
*"Two actions of $H$ on $N$ with the same image give isomorphic products."*

Let $H = C_4 \times C_2$ act on $C_3$. In the first action the generator of $C_4$ inverts $C_3$, and the generator of $C_2$ does nothing. In the second it is the other way round. Both images are all of $\operatorname{Aut}(C_3)$. But the first group has $3$ elements of order two, and the second has $7$.
:::

Here the kernels are not isomorphic: $C_2 \times C_2$ in the first action and $C_4$ in the second. So no automorphism of $H$ carries one to the other. For a finite cyclic $H$ this cannot happen. The size of the image determines the size of the kernel, and $H$ has at most one subgroup of each size.

:::atom grp.products.false-conjugate-images-infinite-cyclic | Is it enough that $H$ is cyclic?
*"If $H$ is cyclic and two actions have the same image, the products are isomorphic."*

Let $\mathbb{Z}$ act on $C_{11}$, with $1$ acting as multiplication by $4$ or by $5$. Since $5 = 4^2$ and $4 = 5^3$ modulo $11$, the images are the same. But the groups are not isomorphic. The elements of finite order form the subgroup $C_{11}$, so an isomorphism carries $C_{11}$ to $C_{11}$. The quotient is $\mathbb{Z}$, and its generator $1$ is carried to $1$ or to $-1$. Since $C_{11}$ is abelian, the quotient acts on it by conjugation, and automorphisms of $C_{11}$ commute with one another. So $5$ would have to be $4$ or the inverse of $4$, which is $3$.
:::

## A group of prime order acts

Let $H = C_p$ for a prime $p$. An action that is not trivial has an image with $p$ elements. So one looks for subgroups of order $p$ in $\operatorname{Aut}(N)$, up to conjugation.

:::atom grp.products.order-pq-semidirect-nonabelian-criterion | When is there a twist?
Let $p$ and $q$ be primes. There is a non-abelian semidirect product of $C_q$ by $C_p$ exactly when $p$ divides $q - 1$.
:::

:::atom grp.products.order-pq-semidirect-nonabelian-unique | And how many?
Any two non-abelian semidirect products of $C_q$ by $C_p$ are isomorphic.
:::

The reason for both is the same. Since both factors are abelian, the product is abelian exactly when the action is trivial. The automorphisms of $C_q$ are the multiplications by $1, \ldots, q - 1$, and it is known that they form a cyclic group, with $q - 1$ elements. Such a group has a subgroup with $p$ elements exactly when $p$ divides $q - 1$, and then it has only one.

::drills two-primes

If $\operatorname{Aut}(N)$ is not cyclic, its subgroups of order $p$ need not all be conjugate, and there can be several groups.

:::atom grp.products.eg-c3-squared-by-c2 | Three groups
Let $C_2$ act on the plane $N = C_3 \times C_3$ over the field with three elements. The generator acts by a matrix $A$ with $A^2 = I$. Every $v$ is the sum of $-(v + Av)$, which $A$ fixes, and $-(v - Av)$, which $A$ sends to its negative. So $A$ is conjugate to $I$, to $-I$, or to the diagonal matrix with the entries $1$ and $-1$. This gives three groups, the first with the trivial action. In the first, only one element outside of $N$ has order two. In the second, all nine elements outside of $N$ have order two. In the third, only three of them have.
:::

## Does the group remember its twist?

So far we went from the action to the group. Now somebody gives you the group $N \rtimes_\varphi H$. Can you find out what $\varphi$ was, at least up to equivalence?

:::atom grp.products.false-isomorphic-forces-equivalent-actions | Isomorphic groups, different twists
*"If $N \rtimes_\varphi H$ and $N \rtimes_\psi H$ are isomorphic, then $\varphi$ and $\psi$ are equivalent."*

Let $C_2$ act on $S_3$, once by conjugation with $(1\,2)$ and once trivially. Both products are isomorphic to $S_3 \times C_2$. For the first, write $C_2 = \lbrace e, u \rbrace$, send $(n, u)$ to $(n\,(1\,2), u)$, and leave each $(n, e)$ as it is. But a trivial action is equivalent only to itself.
:::

The isomorphism does not carry $H$ to $H$. It can also happen that $N$ is not carried to $N$, for instance if one exchanges the two factors of $C_2 \times C_2$. If both can be put right, the action can be recovered.

:::atom grp.products.semidirect-isomorphism-converse | When the twist can be recovered
Let $\theta$ be an isomorphism from $N \rtimes_\varphi H$ to $N \rtimes_\psi H$ that carries $N$ to $N$, and $H$ to a conjugate of $H$. Then $\varphi$ and $\psi$ are equivalent.

If $N$ and $H$ are finite, their orders have no common divisor except $1$, and $|H|$ is a power of a prime, then every isomorphism has these properties. So in this case the products are isomorphic exactly when the actions are equivalent.
:::

:::atom grp.products.semidirect-isomorphism-converse.proof-move-the-complement-back | Move $H$ back
Follow $\theta$ by the conjugation that brings the image of $H$ back to $H$. Since $N$ is normal, it stays where it is. Now we have an isomorphism that carries $N$ to $N$ and $H$ to $H$. So it is of the form $(n, h) \mapsto (\alpha(n), \beta(h))$, and the actions are equivalent.

Suppose that the orders are finite and have no common divisor except $1$. Then $N$ consists of all elements $g$ with $g^{|N|} = e$. The elements of $N$ have this property. And if $g$ is any element that has it, its image in the quotient $H$ has an order that divides $|N|$ and $|H|$, so this image is $e$. An isomorphism keeps this property, so it carries $N$ to $N$.

If $|H|$ is a power of a prime, then $H$ and its image are Sylow subgroups of the second group, and any two of these are conjugate.
:::

This also settles the products of $C_5$ and $C_4$. The orders $5$ and $4$ have no common divisor except $1$, and $4$ is a power of a prime. The three images are different, so there are exactly three groups.

::drills recover

:::pause
In $S_3$ take $N = C_3$ and $H = \lbrace e, (1\,2) \rbrace$. Conjugation by a three-cycle is an isomorphism from $S_3$ to itself. Is it of the form $(n, h) \mapsto (\alpha(n), \beta(h))$?
+++
No. It carries $N$ to $N$, but $H$ to $\lbrace e, (2\,3) \rbrace$ or $\lbrace e, (1\,3) \rbrace$. Only after a conjugation that brings $H$ back is it of this form. If one conjugates by the inverse three-cycle, one gets the identity. So the theorem says that the *actions* are equivalent. It does not say that every isomorphism has this form.
:::

For $C_8$ and $C_2$ the second half of the theorem says nothing, since $2$ divides both orders. There we had to count.

## What to take with you

- To show that two groups are isomorphic, write down a map. To show that they are not, find something that every isomorphism keeps, and compute it for both.
- Two descriptions can differ only in the names. Look for an automorphism of each part that turns one description into the other.
- If a finite cyclic group acts, ask for the image, not for the generator.
- If an isomorphism carries $N$ to $N$, but not $H$ to $H$, look for a conjugation that brings $H$ back. If there is one, the action can be recovered, up to equivalence.

:::write whole-proof proof | One proof from memory
Let $p$ and $q$ be primes. Prove that any two semidirect products $C_q \rtimes C_p$ that are not abelian are isomorphic. You may use that the automorphisms of $C_q$ form a cyclic group.
+++ hint
What does an action that is not trivial look like for a group of prime order? Then rename a generator of $C_p$.
+++
Let $\varphi$ and $\psi$ be the two actions of $C_p$ on $C_q$. If an action is trivial, the product is direct, and so it is abelian. So neither is trivial. The kernel of $\varphi$ is a subgroup of $C_p$ other than $C_p$, so it is trivial, because $p$ is prime. So the image of $\varphi$ has $p$ elements, and so has the image of $\psi$.

A finite cyclic group has only one subgroup with $p$ elements, if any. So $\varphi$ and $\psi$ are isomorphisms from $C_p$ onto the same subgroup of $\operatorname{Aut}(C_q)$. Let $\beta = \psi^{-1} \circ \varphi$. This is an automorphism of $C_p$, and $\psi_{\beta(h)} = \varphi_h$ for every $h$.

Send $(n, h)$ to $(n, \beta(h))$. This is a bijection. The product $(n\,\varphi_h(n'),\ hh')$ goes to $(n\,\psi_{\beta(h)}(n'),\ \beta(h)\beta(h'))$, and this is the product of the images. So the two groups are isomorphic.
:::

## Problems

Here $C_n \rtimes_t C_m$ is the group of pairs with the rule $(x, j)(y, k) = (x + t^jy,\ j + k)$, and $\widehat{N}$ is the set of all pairs $(n, e)$ in $N \rtimes H$. Besides the elements of order two, one can also compare the centres, that is, the sets of those elements that commute with everything. An *involution* is an element of order two.

::problem x.grp.products.semidirect-isomorphism-criterion.03

::problem x.grp.products.semidirect-isomorphism-criterion.18

::problem x.grp.products.semidirect-isomorphism-criterion.10
