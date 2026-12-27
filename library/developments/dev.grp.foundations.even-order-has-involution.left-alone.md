---
id: dev.grp.foundations.even-order-has-involution.left-alone
title: Why do elements of order two decide a parity?
status: draft
commission: pairs in docs/proposals/levels/designs/order-of-element.yaml
purpose: >-
  For a reader who knows orders and subgroups: how putting each element together with its inverse shows that a group of
  even order has an element of order two, and gives the product of all elements of an abelian group and Wilson's
  theorem.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.order-of-element, capability: apply}
  - {atom: grp.foundations.finite-subgroup-test, capability: apply}
  - {atom: grp.foundations.order-divides-group-order, capability: state}
---

Calculate $1 \cdot 2 \cdot 3 \cdot 4 \cdot 5 \cdot 6$ modulo $7$. One can multiply everything and divide $720$ by $7$. But first look for factors that undo each other. $2 \cdot 4 = 8$, and this is $1$. $3 \cdot 5 = 15$, and this is $1$ too. So [only $1$ and $6$ are left][^seven], and the product is $6$, or $-1$.

[^seven]: ![seven]
  The residues $1$ to $6$ modulo $7$. Each is joined to its inverse. The residues $1$ and $6$ are their own inverses.

In a group each element has an inverse, and the inverse of the inverse is the element itself. So one can always form such pairs. The interesting ones are those that stay alone.

:::write guess short | A guess
Suppose that you know only how many elements a finite group has. What can you say about the number of elements that stay alone? Try the residues modulo $5$ and modulo $6$ under addition.
:::

## Who stays alone?

An element $g$ stays alone if $g = g^{-1}$. Multiply by $g$: this says that $g^2 = e$. So it holds exactly for $e$ and the elements of order $2$.

:::atom grp.foundations.involution | Involutions
An *involution* is an element of order $2$. In other words, it is an element $g \neq e$ with $g = g^{-1}$.
:::

A reflection of the plane, done twice, does nothing. So it is an involution. In the residues modulo $8$ under addition [only $4$ is one][^clock].

[^clock]: ![clock]
  The residues modulo $8$ under addition. Each $x$ is joined to $-x$. The residues $0$ and $4$ stay alone.

::drills count-the-pairs

:::pause no
Is there a group with ten elements and no involution? Try it with the pairs.
+++
All elements other than $e$ would stand in pairs. So their number would be even, and with $e$ the group would have an odd number of elements. But $10$ is even.
:::

:::atom grp.foundations.even-order-has-involution | The parity
Let $G$ be a finite group.

1. The number of elements $g$ with $g^2 = e$ is even if $|G|$ is even, and odd if $|G|$ is odd.
2. $G$ has an involution exactly when $|G|$ is even.
3. If $|G|$ is even, the number of involutions is odd.
:::

:::atom grp.foundations.even-order-has-involution.proof-pair-each-element-with-its-inverse | Put them in pairs
Let $F$ be the set of the elements with $g = g^{-1}$. If $g$ is not in $F$, then $g^{-1}$ is another element, and it is not in $F$ either. So the elements outside $F$ form pairs $\lbrace g, g^{-1} \rbrace$, and different pairs have no element in common. So their number is even, and $|G|$ and $|F|$ are both even or both odd. This is the first part.

The set $F$ consists of $e$ and the involutions. If $|G|$ is even, then $F$ has an even number of elements. So the number of involutions is odd, and there is at least one.

Conversely, if $t$ is an involution, its order $2$ divides $|G|$.
:::

:::recall guess
Did you find that the two numbers are both even or both odd?
:::

::live grp-foundations/partners

::drills even-or-odd

So the parity of $|G|$ alone tells whether there is an element of order $2$. We did not have to know anything else about the group.

## If there is only one

The number of involutions in a finite group of even order is $1$, or $3$, or $5$, and so on. Suppose that it is $1$. Then the involution is the only element of its kind. What does this say about it?

To use it, we need something that sends involutions to involutions. For each $x$ in the group, the element $xgx^{-1}$ is called a *conjugate* of $g$.

:::atom grp.foundations.order-of-conjugate | Conjugates have the same order
Let $g$ and $x$ be elements of a group. Then $(xgx^{-1})^k = xg^kx^{-1}$ for every integer $k$. So $xgx^{-1}$ has the same order as $g$. Also $|g^{-1}| = |g|$, and $|ab| = |ba|$ for all $a$ and $b$. Here $|g|$ is the order of $g$.
:::

For $k \ge 1$ all the inner $x^{-1}x$ disappear in the product $xgx^{-1} \cdot xgx^{-1} \cdots xgx^{-1}$. For $k = 0$ both sides are $e$, and for negative $k$ one takes inverses. So $(xgx^{-1})^k = e$ exactly when $g^k = e$. As $(g^{-1})^k = (g^k)^{-1}$, also $g^{-1}$ has the same order as $g$. And $ba = b(ab)b^{-1}$ is a conjugate of $ab$.

:::atom grp.foundations.unique-involution-central | A single involution
If a group has exactly one involution $t$, then $t$ commutes with every element.
:::

:::atom grp.foundations.unique-involution-central.proof-conjugate-has-the-same-order | Nowhere else to go
For each $x$ the element $xtx^{-1}$ has order $2$. As $t$ is the only such element, $xtx^{-1} = t$. So $xt = tx$.
:::

:::atom grp.foundations.false-every-involution-is-central | If there are several
*"Every involution commutes with every element."*

In $S_3$, the group of the permutations of $1, 2, 3$, there are three involutions, $(1\,2)$, $(2\,3)$ and $(1\,3)$. Each exchanges two numbers. Products are read from right to left. Then $(1\,2)(2\,3) = (1\,2\,3)$, but $(2\,3)(1\,2) = (1\,3\,2)$. The first sends $1$ to $2$, $2$ to $3$ and $3$ to $1$, and the second goes the other way round. If $t = (1\,2)$, then $g \mapsto tgt^{-1}$ exchanges [the other two][^mirrors].
:::

[^mirrors]: ![mirrors]
  The three reflections of a triangle. Each exchanges two corners. The reflection in the vertical axis is $(1\,2)$, and it exchanges the two dashed axes.

::drills only-one

## The product of all elements

Now let $G$ be finite and abelian. Then one can multiply all elements together, and it does not matter in which order. Call the product $P$. As in the beginning, each element cancels against its inverse, except those that stay alone. So $P$ is the product of the elements with $x^2 = e$. Let $T$ be the set of these elements.

:::pause yes
Let $x$ and $y$ be in $T$. Is $xy$ in $T$?
+++
As $G$ is abelian, $(xy)^2 = x^2y^2 = e$. So $T$ is closed under products, and it is a subgroup.
:::

So now we can work inside $T$. There inverses do not help any more, since each element is its own inverse. But there is [a second way to form pairs][^pairs]. Choose some $a \neq e$ in $T$, and put $x$ together with $ax$. As $a \neq e$, these are different. And $ax$ is put together with $a \cdot ax = x$. The product of the two is $x \cdot ax = a$, for each pair.

[^pairs]: ![pairs]
  Four elements with $x^2 = e$. On the left each $x$ is joined to $ax$, on the right to $bx$.

:::pause
What does this say about $P$, if $T$ has more than two elements? Use two different elements $a$ and $b$ other than $e$.
+++
$P$ is a product of factors that are all equal to $a$. As $a^2 = e$, it is $e$ or $a$. For the same reason it is $e$ or $b$. As $a \neq b$, it is $e$.
:::

:::atom grp.foundations.product-of-all-elements | The product of all elements
Let $G$ be a finite abelian group, and let $P$ be the product of all its elements. If $G$ has exactly one involution $t$, then $P = t$. Otherwise $P = e$.
:::

:::atom grp.foundations.product-of-all-elements.proof-pair-with-inverse-then-pair-by-translation | Two kinds of pairs
Each $x$ outside $T$ cancels against $x^{-1}$, which is another element outside $T$. So $P$ is the product of the elements of $T$. This set is closed under products.

If $T = \lbrace e \rbrace$, there is no involution, and $P = e$. If $T = \lbrace e, t \rbrace$, there is one, and $P = t$. If $T$ has more elements, it contains two different elements $a$ and $b$ other than $e$. The pairs $\lbrace x, ax \rbrace$ have the product $a$ each, and $a^2 = e$. So $P$ is $e$ or $a$. In the same way the pairs $\lbrace x, bx \rbrace$ show that $P$ is $e$ or $b$. So $P = e$.
:::

::live grp-foundations/partners show=product

:::atom grp.foundations.eg-products-of-all-elements | Three groups
In the residues modulo $6$ under addition, the sum of all elements is $15$, that is $3$. And $3$ is the only element of order $2$.

The residues $1, 3, 5, 7$ modulo $8$ under multiplication have three involutions. The product is $105 = 13 \cdot 8 + 1$, that is $1$.

In the group $\lbrace e, a, b, ab \rbrace$ with four different elements, $a^2 = b^2 = e$ and $ab = ba$ the product is $a \cdot b \cdot ab = a^2b^2 = e$.
:::

::drills all-together

## Modulo a prime

For a prime $p$ the residues $1, 2, \ldots, p - 1$ form a group under multiplication. If $p$ divides neither $x$ nor $y$, it does not divide $xy$. And if $x$ is one of them, then $x$ and $p$ are coprime, so there are integers $u$ and $v$ with $ux + vp = 1$, and $u$ is the inverse of $x$ modulo $p$. Which of them are their own inverses?

If $x^2 = 1$ modulo $p$, then $p$ divides $x^2 - 1 = (x - 1)(x + 1)$. As $p$ is a prime, it divides one of the two factors. So $x$ is $1$ or $-1$ modulo $p$. If $p$ is odd, these are different, and $-1$ is the only involution.

:::atom grp.foundations.wilson-theorem | Wilson's theorem
Let $p$ be a prime. Then
$$(p - 1)! \equiv -1 \pmod p .$$
:::

:::aloud
$(p - 1)!$ | p minus one, factorial
$\equiv -1 \pmod p$ | is congruent to minus one, modulo p
:::

:::atom grp.foundations.wilson-theorem.proof-pair-residues-with-inverses | One is left over
For $p = 2$ the claim says $1 \equiv -1$ modulo $2$, and this is true. Let $p$ be odd. Then $(p - 1)!$ is the product of all elements of the group of the residues $1, \ldots, p - 1$ modulo $p$. This group is abelian, and its only involution is $-1$. So [the product is $-1$][^thirteen].
:::

[^thirteen]: ![thirteen]
  The residues modulo $13$ except $0$. Each is joined to its inverse. Only $1$ and $12 = -1$ stay alone.

:::pause
Where does the argument break for $8$ in place of $p$?
+++
The residues $2$, $4$ and $6$ have no inverse for multiplication modulo $8$. So $1, \ldots, 7$ is not a group. And in the group of the residues $1, 3, 5, 7$ there are three involutions. For $8$ divides $3^2 - 1 = 2 \cdot 4$, but it divides neither of the two factors.
:::

:::atom grp.foundations.false-wilson-for-composite | Not a prime
*"For every integer $n \ge 2$, $(n - 1)! \equiv -1$ modulo $n$."*

For $n = 4$ we get $3! = 6 \equiv 2$, and $-1 \equiv 3$. For $n = 6$ we get $5! = 120 \equiv 0$, and $-1 \equiv 5$.
:::

In fact the congruence never holds if $n \ge 2$ is not a prime.

:::atom grp.foundations.wilson-primality-criterion | A test for primes
Let $n \ge 2$. Then $(n - 1)! \equiv -1$ modulo $n$ holds exactly when $n$ is a prime.
:::

:::atom grp.foundations.wilson-primality-criterion.proof-proper-divisor | A divisor in the way
For a prime this is Wilson's theorem. If $n$ is not a prime, it has a divisor $d$ with $1 < d < n$. This $d$ is one of the factors of $(n - 1)!$. If $n$ divided $(n - 1)! + 1$, then $d$ would divide both $(n - 1)!$ and $(n - 1)! + 1$. So $d$ would divide $1$. That is impossible.
:::

::live grp-foundations/partners show=factorial

So there is an exact test for primes. But it is not a quick one. If one multiplies the factors one after the other, one needs about $n$ steps. For a number with twenty digits this is hopeless.

::drills large-factorials

## What to take with you

- If something undoes itself when it is done twice, use it to form pairs. Then count those that stay alone.
- One way to show that something exists is to show that the number of such things is odd.
- If a group has only one element of some kind, look at its conjugates. If they are of the same kind, the element commutes with everything.
- If one way to form pairs says nothing more, look for a second one.

:::write whole-proof proof | A proof from memory
Let $G$ be a finite group with an even number of elements. Prove that $G$ has an element of order $2$, and that the number of these elements is odd.
+++ hint
Put each element together with its inverse. Which elements have no partner?
+++
If $g \neq g^{-1}$, put $g$ and $g^{-1}$ together. The inverse of $g^{-1}$ is $g$, so each such element belongs to exactly one pair. So the number of elements with $g \neq g^{-1}$ is even. As $|G|$ is even, the number of elements with $g = g^{-1}$ is even too. These are the elements with $g^2 = e$, that is, $e$ and the elements of order $2$. So the number of elements of order $2$ is one less than an even number. It is odd, and so it is not $0$.
:::

## Problems

In the first problem all the groups have eight elements. In the third one a step of a proof is missing, and you have to supply it.

::problem x.grp.foundations.order-of-element.07

::problem x.grp.foundations.order-of-element.12

::problem x.grp.foundations.mixed-sheet.13

::problem x.grp.foundations.mixed-sheet.19
