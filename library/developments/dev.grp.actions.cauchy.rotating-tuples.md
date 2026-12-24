---
id: dev.grp.actions.cauchy.rotating-tuples
title: Where does an element of order p come from?
status: draft
commission: the entry "cauchy" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", the spine)
checks: dev.grp.actions.cauchy.rotating-tuples/checks/
purpose: >-
  In a group of even order one finds an element of order 2 by pairing each element with its inverse. The
  same idea, said with products equal to the identity, works for every prime p: rotate the p-tuples whose
  product is e, and count those that do not change. This proves Cauchy's theorem, and it also counts the
  elements of order p.
assumes:
  - {atom: grp.actions.fixed-point-exists, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
---

Take a group with an even number of elements, and pair each element with its inverse. [Some elements are their own partner][^inverses], and the identity is one of them. If it were the only one, the others would go off in pairs, and the number of elements would be odd. So there is another element $a$ with $a = a^{-1}$, that is, with $a^2 = e$. It has order $2$.

We were told only that the order is even, and we have an element of order $2$. Does a group whose order is divisible by $3$ have an element of order $3$ in the same way?

Pairing with the inverse is of no use now, because an element that is its own inverse, unless it is $e$, has order $2$. We have to find out what the pairing was really about.

[^inverses]: ![inverses]
  The six elements of $S_3$. The two turns are partners, and the other four are left alone.

## Saying it again

When $b$ is the inverse of $a$, the product $ab$ is $e$. So let us look at the pairs $(a, b)$ with $ab = e$. There is one for each $a$. And to pass from $a$ to its inverse is to exchange the two entries, $(a, b) \mapsto (b, a)$, since $ba = e$ as well. The pairs that do not change are the $(a, a)$, with $a^2 = e$.

In this form it is clear what to try for $3$. Take the triples $(a, b, c)$ with

$$abc = e ,$$

and [turn them][^ring]: send $(a, b, c)$ to $(b, c, a)$. A triple that does not change has $a = b = c$, and then $a^3 = e$. That is just what we want to find.

But are we allowed to turn? The group need not be commutative, and we may not reorder a product as we please.

[^ring]: ![ring]
  Written in a ring, the product is $e$ from whichever entry one begins.

:::pause
Suppose $abc = e$. Why is $bca = e$?
+++
From $abc = e$ we see that $bc = a^{-1}$, and so $bca = a^{-1}a = e$. Or conjugate: $bca = a^{-1}(abc)a$. The order of the letters round the ring has stayed the same. An exchange of two neighbours would not be allowed.
:::

::check check-01

In $S_3$ there are $36$ such triples, because $a$ and $b$ can be anything and then $c$ has to be $(ab)^{-1}$. Turning puts them into families of three, except for the triples that do not change. So the number of the latter is a multiple of $3$. It is not zero, because of $(e, e, e)$. So there are at least two more, and each gives an element of order $3$.

## Cauchy's theorem

For a prime $p$ we take $p$ entries. The set is

$$X = \lbrace (a_1, a_2, \dots, a_p) : a_1 a_2 \cdots a_p = e \rbrace .$$

The first $p - 1$ entries are free and the last is determined, so $X$ has $|G|^{p-1}$ elements, a multiple of $p$ if $p$ divides $|G|$. A group of order $p$ turns the ring. Its fixed points are the $(a, a, \dots, a)$ with $a^p = e$, and one of these is $(e, e, \dots, e)$. So there are at least $p$.

:::atom grp.actions.cauchy | Cauchy's theorem
Let $G$ be a finite group, and let $p$ be a prime that divides $|G|$. Then $G$ has an element of order $p$.
:::

Look at who acts here. It is not $G$. The group of order $p$ that turns the ring has nothing to do with $G$, and we brought it with us. Nor was the set $X$ there beforehand. We made both, in such a way that a fixed point would be the thing we wanted, and that one fixed point would be known from the start.

## Where the prime was needed

A group of order $4$ can turn rings of four entries. So let us repeat the argument with $4$ in place of $p$ and see how far it goes. It must fail somewhere: the group $V_4$, in which every element other than $e$ has order $2$, has order $4$ and no element of order $4$.

There are $4^3 = 64$ rings with product $e$.

::check check-02

Two things have gone wrong. A ring such as $(a, b, a, b)$ comes back after a half turn, so there are families of two, and from the sizes of the families we learn only that the number of fixed rings is even. [It is in fact a multiple of $4$][^frobenius], but turning rings does not show it. And knowing it would not help, because a fixed ring only gives $a^4 = e$, and that is true of an element of order $2$ as well. For a prime $p$, $a^p = e$ leaves no choice: the order of $a$ is $1$ or $p$.

[^frobenius]: This is so in every group whose order is divisible by $4$, by a theorem of Frobenius. See [[grp.actions.false-element-of-every-divisor-order.witness]].

## The argument counts

We asked for one element, and the method has told us more. It says that the number of solutions of $a^p = e$ is a multiple of $p$. Take away $e$, and the elements of order $p$ are left. Each subgroup of order $p$ holds $p - 1$ of them, and two such subgroups share only $e$.

:::atom grp.actions.solutions-of-x-to-the-p | How many there are
Let $p$ be a prime that divides the order of a finite group $G$.

- The number of $a$ in $G$ with $a^p = e$ is a multiple of $p$.
- The number of elements of order $p$ is one less than a multiple of $p$.
- The number of subgroups of order $p$ is one more than a multiple of $p$.
:::

:::pause
How does the third line follow from the second?
+++
Let there be $k$ subgroups of order $p$. Then there are $k(p-1)$ elements of order $p$, and modulo $p$ this is $-k$. The second line says that it is also $-1$. So $k \equiv 1$.
:::

::check check-03

::check check-04

## The other way round

Lagrange's theorem says that the order of an element divides the order of the group. So in a group of order $p^n$ every element has order a power of $p$. Cauchy's theorem lets us go back. If another prime $q$ divided $|G|$, there would be an element of order $q$.

:::atom grp.actions.prime-power-order-by-elements | Told by its elements
The order of a finite group is a power of the prime $p$ exactly when the order of every one of its elements is a power of $p$.
:::

::check check-05

One question is left open. If $p^2$ divides $|G|$, or $p^3$, Cauchy's theorem still gives only an element of order $p$, and we have seen in $V_4$ that we cannot ask for an *element* of order $p^2$. Could we ask for a *subgroup* of that order?

## What to take with you

- If a trick works for $2$, say it again in words that do not mention $2$. "Equal to its inverse" became "unchanged by turning".
- The group that acts need not be the group you study, and the set can be made for the purpose.
- Keep a fixed point in hand. Here it was the ring in which every entry is $e$.
- A count modulo $p$ gives existence, and it gives a number as well. It is worth reading twice.

## Problems

In the last one, remember that you may not assume more about the number of subgroups than the count gives.

::problem x.grp.actions.cauchy.12

::problem x.grp.actions.cauchy.04

::problem x.grp.actions.cauchy.05

::problem x.grp.actions.cauchy.16
