---
id: dev.grp.foundations.primary-factorisation-of-element.one-prime-each
title: How is an element made from pieces of prime power order?
status: draft
commission: pieces in docs/proposals/levels/designs/order-of-element.yaml
purpose: >-
  For a reader who knows the order of a product of commuting elements: why every element of finite order is in one way
  only a product of commuting elements whose orders are powers of different primes, how to find these pieces as powers of it, and why they
  must commute.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.foundations.commuting-coprime-orders, capability: apply}
  - {atom: grp.foundations.order-of-commuting-product, capability: apply}
  - {atom: grp.foundations.order-of-power, capability: apply}
---

Let $g$ be a sixth of a turn. It has order $6 = 2 \cdot 3$. Can one make it from a turn of order $2$ and a turn of order $3$?

The only turn of order $2$ is the half turn $g^3$. The turns of order $3$ are $g^2$ and $g^4$.

:::pause
Which of the two products $g^3g^2$ and $g^3g^4$ is $g$?
+++
$g^3g^2 = g^5$ is not $g$. But $g^3g^4 = g^7 = g$. So a [half turn and two thirds of a turn][^turn] make a sixth of a turn, since together they are one whole turn and a sixth.
:::

[^turn]: ![turn]
  A half turn, and then two thirds of a turn. The outer arrow is the half turn, the red one the two thirds. In the end one has gone round once and a sixth more.

So $g$ has two pieces, $x = g^3$ of order $2$ and $y = g^4$ of order $3$. They commute, for they are powers of the same element.

Now think of $g$ as an element of some large group. Among its many elements there may be others of order $2$ and $3$. Could there be a second pair $x, y$ of orders $2$ and $3$ with $xy = yx = g$?

:::write guess short | A guess
What do you expect? And if there is only one pair, how could one show this for all groups at once, without knowing the group?
:::

## Two pieces

Let $g$ have order $mn$, where $m$ and $n$ have no common divisor except $1$. We look for $x$ of order $m$ and $y$ of order $n$ with $g = xy = yx$.

Suppose that we have such a pair. Can we get $x$ from $g$? We have $g^k = x^ky^k$. We want $y^k$ to disappear and $x^k$ to be $x$.

:::pause
What must $k$ satisfy for this?
+++
$y^k = e$ exactly when $n$ divides $k$. And $x^k = x$ exactly when $m$ divides $k - 1$. So $k$ should be a multiple of $n$, and $k - 1$ a multiple of $m$.
:::

There is such a $k$. As $m$ and $n$ have no common divisor except $1$, there are integers $u$ and $v$ with $um + vn = 1$. So $k = vn$ is a multiple of $n$, and $k - 1 = -um$ is a multiple of $m$. Similarly $um$ is the right exponent for $y$.

So if there is a pair, it is $x = g^{vn}$ and $y = g^{um}$. So there is at most one pair, and we know what to try.

:::atom grp.foundations.coprime-factorisation | Exactly one pair
Let $g$ have the finite order $mn$ with $\gcd(m, n) = 1$. Then there is exactly one pair $x, y$ in the group with

$$g = xy, \qquad xy = yx, \qquad |x| = m, \qquad |y| = n .$$

If $um + vn = 1$, then $x = g^{vn}$ and $y = g^{um}$.
:::

:::atom grp.foundations.coprime-factorisation.proof-bezout-split | One exponent for each piece
*There is a pair.* Let $x = g^{vn}$ and $y = g^{um}$. Powers of $g$ commute, and $xy = g^{vn + um} = g$. The order of $x$ is
$$\frac{mn}{\gcd(mn, vn)} = \frac{mn}{n\gcd(m, v)} = \frac{m}{\gcd(m, v)} .$$
A common divisor of $m$ and $v$ divides $um + vn = 1$. So $|x| = m$. In the same way $|y| = n$.

*There is no other.* Let $x', y'$ be a pair with the four properties. As they commute, $g^{vn} = x'^{\,vn}y'^{\,vn}$. Here $y'^{\,vn} = e$, since $|y'| = n$. And $x'^{\,vn} = x'^{\,1 - um} = x'$, since $|x'| = m$. So $x' = g^{vn} = x$. In the same way $y' = g^{um} = y$.
:::

:::recall guess
Compare your idea with the proof. Where does it use that the two pieces commute?
:::

So the pieces are powers of $g$, whether one asked for this or not. It does not matter how large the group is.

::drills two-pieces

One can also see the pieces [in a table][^grid]. Let $|g| = 15$. Write each exponent $k$ from $0$ to $14$ into the row that belongs to its remainder modulo $3$ and into the column that belongs to its remainder modulo $5$. No place is taken twice: if two exponents stand in the same place, their difference is divisible by $3$ and by $5$, so by $15$. As there are $15$ exponents and $15$ places, each place is taken once.

In the first column stand the exponents that are divisible by $5$. They give the powers of $g$ whose order divides $3$. In the first row stand the exponents that are divisible by $3$. They give the powers of $g$ whose order divides $5$.

[^grid]: ![grid]
  The exponents modulo $15$, with the remainders modulo $3$ on the left and modulo $5$ on top. In the shaded places at least one of the two remainders is $0$.

::live grp-foundations/own-pieces show=table

:::pause
Read the pieces of $g$ from the table. And those of $g^2$?
+++
The exponent $1$ stands in the second row and in the second column. The second row begins with $10$, and the second column with $6$. The number $10$ has the remainders $1$ and $0$, and $6$ has the remainders $0$ and $1$. So their sum has the same remainders as $1$. So $g = g^{10}g^6$, and indeed $10 + 6 = 16$. The factors have the orders $3$ and $5$. The exponent $2$ stands in the third row and the third column. They begin with $5$ and $12$. So $g^2 = g^5g^{12}$. (The order of $g^2$ is $15$ too.)
:::

::drills two-remainders

## Why the pieces must commute

:::atom grp.foundations.false-factorisation-unique-without-commuting | Without "commuting"
*"If $|g| = mn$ with $\gcd(m, n) = 1$, there is only one pair with $g = xy$, $|x| = m$ and $|y| = n$."*

In $S_6$ take $g = (1\,2)(4\,5\,6)$, of order $6$. Its commuting pieces are $(1\,2)$ and $(4\,5\,6)$. But if products are read from right to left, [also][^other]

$$g = (1\,3) \cdot (1\,2\,3)(4\,5\,6) .$$

Here $(1\,3)$ has order $2$, and $(1\,2\,3)(4\,5\,6)$ has order $3$.
:::

[^other]: ![other]
  Read from top to bottom. First each number moves on in its circle of three, then $1$ and $3$ change places. In the end $1$ and $2$ are exchanged. The faint lines belong to $4$, $5$ and $6$.

:::pause
Check this product. Which is the first equation in the proof that is no longer true?
+++
Read from right to left, $1$ goes to $2$ and stays there, $2$ goes to $3$ and then to $1$, and $3$ goes to $1$ and then to $3$. So $1$ and $2$ are exchanged and $3$ stays, and $4, 5, 6$ go round. That is $g$. The equation $g^{vn} = x'^{\,vn}y'^{\,vn}$ is no longer true. The proof took it from $x'y' = y'x'$. Here $m = 2$ and $n = 3$, and with $vn = 3$ we have $g^3 = (1\,2)$, but $x'^{\,3}y'^{\,3} = (1\,3)$.
:::

## Why the orders must be coprime

:::atom grp.foundations.false-factorisation-without-coprimality | Without "coprime"
*"An element of order $mn$ is a product of two commuting elements of orders $m$ and $n$."*

Let $g$ have order $4$, and take $m = n = 2$. If $x$ and $y$ commute and have order $2$, then $(xy)^2 = x^2y^2 = e$. So $xy$ is not $g$.
:::

To *cut* an element is to write it as a product of two commuting elements of smaller orders. So an element of order $4$ cannot be cut into pieces of orders $2$ and $2$. The same holds in general. If $x$ and $y$ commute and have the orders $m$ and $n$, the order of $xy$ divides $\operatorname{lcm}(m, n)$. If $m$ and $n$ have a common divisor greater than $1$, this is less than $mn$.

:::pause no
Can an element of order $8$ be a product of two commuting elements of orders $2$ and $4$?
+++
The order of such a product divides $\operatorname{lcm}(2, 4) = 4$.
:::

So one can cut $g$ between different primes. But if $|g|$ is a power of one prime, one cannot cut $g$ at all. For if $g = xy$ with commuting $x$ and $y$ of orders $m$ and $n$, then $|g|$ divides $\operatorname{lcm}(m, n)$. As $|g|$ is a power of a prime, it divides $m$ or $n$. So one of the two orders is not smaller.

::drills what-can-be-cut

## One piece for each prime

Cut again and again. If $|g| = p_1^{k_1} \cdots p_r^{k_r}$ with different primes $p_i$, one gets one piece for each prime.

:::atom grp.foundations.primary-factorisation-of-element | All the pieces
Let $g$ have the finite order $N = q_1q_2 \cdots q_r$, where no two of the $q_i$ have a common divisor greater than $1$. Then there is exactly one list $x_1, \ldots, x_r$ of elements that commute with each other, with $g = x_1x_2 \cdots x_r$ and $|x_i| = q_i$.

Each $x_i$ is a power $g^{e_i}$. Here $e_i$ is any integer that is divisible by $\frac{N}{q_i}$ and leaves the same remainder as $1$ on division by $q_i$.
:::

If the $q_i$ are powers of different primes $p_i$, the element $x_i$ is called the $p_i$-*part* of $g$.

:::atom grp.foundations.primary-factorisation-of-element.proof-exponents-then-peel-off-one-factor | One after the other
Let $N_i = \frac{N}{q_i}$. It has no common divisor with $q_i$ except $1$. So there is a multiple $e_i$ of $N_i$ such that $q_i$ divides $e_i - 1$. Let $x_i = g^{e_i}$.

*The product is $g$.* Look at the sum $s = e_1 + \cdots + e_r$. If $i \neq j$, then $q_j$ divides $N_i$, and so it divides $e_i$. And it divides $e_j - 1$. So it divides $s - 1$. This holds for each $j$, and no two of the $q_j$ have a common divisor greater than $1$. So $N$ divides $s - 1$, and $g^s = g$.

*The orders.* Since $N$ divides $e_iq_i$, we have $x_i^{q_i} = e$, and $|x_i|$ divides $q_i$. The elements commute, so $N = |g|$ divides the least common multiple of the $|x_i|$. This is at most $|x_1| \cdots |x_r|$, and that is at most $q_1 \cdots q_r = N$. So $|x_i| = q_i$ for each $i$.

*There is no other list.* Let $y_1, \ldots, y_r$ be a list with these properties. Then $y_1$ has order $q_1$. The product $y_2 \cdots y_r$ has order $q_2 \cdots q_r = N_1$, since the orders of commuting elements multiply if no two of them have a common divisor greater than $1$. These two commute, and their product is $g$. So by the theorem on pairs $y_1$ is determined. In the same way each $y_i$ is determined.
:::

:::atom grp.foundations.eg-order-30-split-into-three-factors | Three pieces
Let $|g| = 30 = 2 \cdot 3 \cdot 5$. Then $g = g^{15} \cdot g^{10} \cdot g^6$, with factors of the orders $2$, $3$ and $5$. Indeed [$15 + 10 + 6 = 31$][^thirty].

For instance, $3$ has order $30$ in the group of the residues $1, \ldots, 30$ modulo $31$ under multiplication. For $3^{30} = 1$, but $3^{15} = 30$, $3^{10} = 25$ and $3^6 = 16$ are not $1$, and every divisor of $30$ except $30$ divides $15$, $10$ or $6$. Its pieces are $3^{15} = 30$, $3^{10} = 25$ and $3^6 = 16$. And $30 \cdot 25 \cdot 16 = 12000 = 387 \cdot 31 + 3$.
:::

[^thirty]: ![thirty]
  The exponents modulo $30$ on a circle. The arrows point to half a turn, a third and a fifth of a turn. Added, they make one whole turn and one step, and that is the exponent $1$ (light dot).

::live grp-foundations/own-pieces

::drills three-pieces

## What this is good for

The pieces are powers of $g$, and $g$ is their product. So many questions about $g$ can be asked for the pieces instead.

:::pause
Let $g$ have finite order, let $h$ be an element of the group and $H$ a subgroup. Show: $h$ commutes with $g$ exactly when it commutes with every piece of $g$. And $g$ lies in $H$ exactly when every piece does.
+++
What commutes with $g$ commutes with the powers of $g$, and so with the pieces. What commutes with the pieces commutes with their product. A subgroup that contains $g$ contains its powers. A subgroup that contains the pieces contains their product.
:::

::drills ask-the-pieces

So such questions can be asked for one prime at a time. This is similar to the factorisation of an integer into prime powers. But the comparison is good only for different primes. The integer $4$ is $2 \cdot 2$, and yet an element of order $4$ is not a product of two commuting elements of order $2$.

## What to take with you

- To show that something is unique, suppose that you have it, and calculate it from what is given. Often this also shows how to find it.
- To pick one piece from a product of commuting elements, where no two of the orders have a common divisor greater than $1$, choose an exponent that is $0$ for the others and $1$ for this one, modulo the orders.
- Different primes can be separated. Powers of the same prime cannot be separated in this way.
- If a proof uses that two elements commute, look for an example without it. You will see what the assumption is for.

:::write whole-proof proof | A proof from memory
Let $g$ be an element of order $mn$ in a group, where $\gcd(m, n) = 1$. Prove that there is exactly one pair $x, y$ with $g = xy = yx$, where $x$ has order $m$ and $y$ has order $n$.
+++ hint
Suppose first that there is such a pair. Which power of $g$ is $x$? Use integers $u$ and $v$ with $um + vn = 1$.
+++
As $\gcd(m, n) = 1$, there are integers $u$ and $v$ with $um + vn = 1$.

*At most one pair.* Let $x, y$ be such a pair. As they commute, $g^{vn} = x^{vn}y^{vn}$. Here $y^{vn} = e$, since $y$ has order $n$, and $x^{vn} = x^{1 - um} = x$, since $x$ has order $m$. So $x = g^{vn}$. In the same way $y = g^{um}$.

*There is one.* Let $x = g^{vn}$ and $y = g^{um}$. Then $xy = yx = g^{vn + um} = g$. We have $x^m = (g^{mn})^v = e$ and $y^n = e$. So the order $m'$ of $x$ divides $m$, and the order $n'$ of $y$ divides $n$. As $x$ and $y$ commute, $g^{m'n'} = x^{m'n'}y^{m'n'} = e$. So $mn$ divides $m'n'$. As $m' \le m$ and $n' \le n$, this gives $m' = m$ and $n' = n$.
:::

## Problems

The set of all powers of $g$ is $\langle g \rangle$. An element $h$ *generates* $\langle g \rangle$ if $\langle h \rangle = \langle g \rangle$. A group is *cyclic* if it consists of the powers of one element. In the third problem you may use Cauchy's theorem: if a prime divides the order of a finite group, some element has this order. In the last one $Q_8$ is the group of the quaternions $\pm 1, \pm i, \pm j, \pm k$, with $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$, and $A_4$ is the group of the even permutations of four things.

::problem x.grp.foundations.coprime-orders.02

::problem x.grp.foundations.coprime-orders.05

::problem x.grp.foundations.coprime-orders.16

::problem x.grp.foundations.coprime-orders.19
