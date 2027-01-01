---
id: dev.grp.foundations.order-of-commuting-product.two-orders
title: What is the order of a product of commuting elements?
status: draft
commission: commuting in docs/proposals/levels/designs/order-of-element.yaml
purpose: >-
  For a reader who knows the order of an element: how far the orders of two commuting elements decide the order of
  their product, how to build an element whose order is the least common multiple, and how everything is lost if the
  elements do not commute.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.foundations.exponent-divisibility-criterion, capability: apply}
  - {atom: grp.foundations.order-of-power, capability: apply}
  - {atom: grp.foundations.laws-of-exponents, capability: apply}
---

Take the residues modulo $12$ under addition. The residue $4$ has order $3$, since $4, 8, 0$ are its multiples. The residue $6$ has order $2$. Their sum is $10$, and [its multiples][^ten] are $10, 8, 6, 4, 2, 0$. So it has order $6$, the product of the two orders.

[^ten]: ![ten]
  The steps of $10$ visit $0$ and $6$, the multiples of $6$ (dark dots). They visit $4$ and $8$ (hollow dots), which are multiples of $4$, and two more places (green dots).

Now take $3$ and $9$. Both have order $4$. But $3 + 9 = 0$ has order $1$. And $3 + 3 = 6$ has order $2$.

So the two orders do not decide the order of the sum. But they must say something about it. What do they say?

:::write guess short | A guess
Two elements of an abelian group have the finite orders $m$ and $n$. Which numbers can be the order of their product? Try to give a number that it always divides. What if $m$ and $n$ have no common divisor except $1$?
:::

::live grp-foundations/two-orders

## Powers of a product

Let $a$ and $b$ be elements of a group. To find the order of $ab$ one has to calculate $(ab)^k$. That is $abab \cdots ab$. If $ab = ba$, one can sort the letters.

:::atom grp.foundations.commuting-powers | Sorting the letters
Let $ab = ba$. Then for all integers $m$ and $n$

1. $a^mb^n = b^na^m$,
2. $(ab)^n = a^nb^n$.
:::

:::atom grp.foundations.commuting-powers.proof-move-one-factor-at-a-time | One letter at a time
Move $a$ past one $b$ after the other: $ab^{n+1} = ab^nb = b^nab = b^nba = b^{n+1}a$. So $a$ commutes with $b^n$ for each $n \ge 0$. Multiply $ab^n = b^na$ by $b^{-n}$ on both sides. This gives $b^{-n}a = ab^{-n}$. So $a$ commutes with all powers of $b$. Now let $c$ be such a power. Then $c$ commutes with $a$, and so, by the same argument, with all powers of $a$.

For the second part, $(ab)^{n+1} = (ab)^nab = a^nb^nab = a^nab^nb = a^{n+1}b^{n+1}$ for $n \ge 0$. For negative exponents, take inverses: $(ab)^{-n} = (a^nb^n)^{-1} = b^{-n}a^{-n} = a^{-n}b^{-n}$.
:::

From now on let the orders $|a| = m$ and $|b| = n$ be finite, and let $ab = ba$.

:::pause
Find an exponent $k \ge 1$ with $(ab)^k = e$ that works for all such $a$ and $b$. Make it as small as you can.
+++
$(ab)^k = a^kb^k$. This is certainly $e$ if both $m$ and $n$ divide $k$. The least $k \ge 1$ that both divide is the least common multiple $\operatorname{lcm}(m, n)$.
:::

So the order of $ab$ divides $\operatorname{lcm}(m, n)$. This is a bound from above. The example $3 + 9 = 0$ shows that the order can be much smaller. It can happen that $a^kb^k = e$ although neither $a^k$ nor $b^k$ is $e$. Then they are inverse to each other.

::drills sorted-powers

## Orders without a common divisor

Two integers are called *coprime* if they have no common divisor except $1$ and $-1$. If the two orders are coprime, this cannot happen: then $a^kb^k = e$ only if $a^k = e$ and $b^k = e$. How does one see it?

Let $(ab)^k = e$, so $a^kb^k = e$. We would like to get rid of $b$.

:::pause
What can one do with the equation $a^kb^k = e$ so that $b$ disappears, whatever $k$ is?
+++
Raise it to the power $n$, the order of $b$. Then $a^{kn}b^{kn} = e$, and $b^{kn} = e$. So $a^{kn} = e$.
:::

:::atom grp.foundations.commuting-coprime-orders | Coprime orders multiply
Let $ab = ba$, let $|a| = m$ and $|b| = n$ be finite, and let $\gcd(m, n) = 1$. Then $|ab| = mn$. Both $a$ and $b$ are powers of $ab$.
:::

:::atom grp.foundations.commuting-coprime-orders.proof-raise-to-kill-one-factor | Make one factor disappear
First, $(ab)^{mn} = a^{mn}b^{mn} = e$. So $|ab|$ divides $mn$.

Now let $(ab)^k = e$. Raise this to the power $n$. Then $e = a^{kn}b^{kn} = a^{kn}$. So $m$ divides $kn$. As $m$ and $n$ have no common divisor except $1$, it divides $k$. In the same way, raising to the power $m$, one sees that $n$ divides $k$. So $mn$ divides $k$, again since $\gcd(m, n) = 1$. With $k = |ab|$ this shows that $mn$ divides $|ab|$.
:::

One can also see this [in a table][^walk] with a column for each power of $a$ and a row for each power of $b$. If the orders are coprime, different places in it belong to different elements $a^ib^j$. For if $a^ib^j = a^rb^s$, then $a^{i-r} = b^{s-j}$. The order of this element divides both $m$ and $n$, so the element is $e$. So one is back at $e$ only when one is back at the corner.

[^walk]: ![walk]
  At the left $a$ has order $4$ and $b$ has order $3$. At the right the orders are $4$ and $2$. The number $k$ stands at the place of $a^kb^k$. One is back at the corner after $12$ steps at the left and after $4$ steps at the right.

::live grp-foundations/two-orders show=table

::proofs power-or-table

To get $a$ back from $ab$, use integers $u$ and $v$ with $um + vn = 1$. They exist, since $\gcd(m, n) = 1$. Then $(ab)^{vn} = a^{vn}b^{vn} = a^{vn} = a^{1 - um} = a$. In the same way $(ab)^{um} = b$.

::drills back-to-the-factors

This works for several elements too, one after the other.

:::atom grp.foundations.pairwise-coprime-orders-product | Several elements
Let $a_1, \ldots, a_r$ commute with each other, and let their orders $n_1, \ldots, n_r$ be finite. If no two of these orders have a common divisor greater than $1$, then
$$|a_1a_2 \cdots a_r| = n_1n_2 \cdots n_r .$$
:::

This is an induction on $r$. If $a_1a_2 \cdots a_{r-1}$ has the order $n_1 \cdots n_{r-1}$, look at $a_r$. The two commute. And a prime that divides $n_1 \cdots n_{r-1}$ divides one of its factors, so it does not divide $n_r$. So the theorem on two elements gives the next step.

## The general case

Without the assumption on $m$ and $n$ the same calculation still gives something. Let $(ab)^k = e$. From $a^{kn} = e$ we know that $m$ divides $kn$. Let $d = \gcd(m, n)$. Then $\frac md$ divides $k \cdot \frac nd$, and $\frac md$ and $\frac nd$ have no common divisor except $1$. So $\frac md$ divides $k$.

:::atom grp.foundations.order-of-commuting-product | Between two bounds
Let $ab = ba$, let $|a| = m$ and $|b| = n$ be finite, and let $L = \operatorname{lcm}(m, n)$ and $d = \gcd(m, n)$. Then $|ab|$ divides $L$, and it is a multiple of $\frac Ld$.

If only $e$ is both a power of $a$ and a power of $b$, then $|ab| = L$.
:::

:::atom grp.foundations.order-of-commuting-product.proof-raise-to-kill-one-factor | The same idea, weaker
We have seen that $|ab|$ divides $L$. Let $(ab)^k = e$. Then $\frac md$ divides $k$, as we have just calculated, and by symmetry $\frac nd$ divides $k$. As these two have no common divisor except $1$, their product divides $k$. And $\frac md \cdot \frac nd = \frac{mn}{d^2} = \frac Ld$, since $mn = dL$.
:::

For the last sentence of the statement, let $a^kb^k = e$. Then $a^k = b^{-k}$ is a power of both. So it is $e$, and $m$ and $n$ divide $k$. So $L$ divides $k$, and for $k = |ab|$ this gives $|ab| = L$.

For the orders $4$ and $12$, for example, [only three numbers are left][^between].

[^between]: ![between]
  The divisors of $\operatorname{lcm}(4, 12) = 12$. The multiples of $12/4 = 3$ are dark. Only they can be the order of $ab$. The lines go from a number down to its quotients by $2$ and by $3$.

:::recall guess
What did you expect of the order of the product? Compare it with the two bounds.
:::

:::atom grp.foundations.eg-sums-in-z12-against-the-bounds | Sums on the clock
Here the orders are those in the residues modulo $12$.

| $a$ | $b$ | $\lvert a\rvert$ | $\lvert b\rvert$ | $L$ | $L/d$ | order of $a + b$ |
|---|---|---|---|---|---|---|
| $4$ | $3$ | $3$ | $4$ | $12$ | $12$ | $12$ |
| $2$ | $4$ | $6$ | $3$ | $6$ | $2$ | $2$ |
| $2$ | $8$ | $6$ | $3$ | $6$ | $2$ | $6$ |
| $2$ | $2$ | $6$ | $6$ | $6$ | $1$ | $3$ |
| $1$ | $2$ | $12$ | $6$ | $12$ | $2$ | $4$ |
:::

In the second and in the third row the orders of $a$ and $b$ are the same, $6$ and $3$. In one of them the lower bound is reached and in the other the upper one. So for the orders $6$ and $3$ neither bound can be improved. For other orders one can sometimes say more, as the last problem shows. In the last two rows the order lies strictly between the bounds.

::live grp-foundations/two-orders show=bounds

:::atom grp.foundations.false-commuting-product-order-is-lcm | The usual mistake
*"If $ab = ba$, then $|ab| = \operatorname{lcm}(|a|, |b|)$."*

Take $b = a^{-1}$ for some $a \neq e$ of finite order. Then $|a| = |b|$, but $ab = e$ has order $1$.
:::

::drills between-the-bounds

For several elements the upper bound looks the same.

:::atom grp.foundations.order-of-several-commuting-product | The upper bound for several
Let $a_1, \ldots, a_r$ commute with each other and have the finite orders $n_1, \ldots, n_r$. Then $|a_1 \cdots a_r|$ divides $\operatorname{lcm}(n_1, \ldots, n_r)$.
:::

For if $k$ is a common multiple of the orders, then $(a_1 \cdots a_r)^k = a_1^k \cdots a_r^k = e$. One sorts the letters here as for two elements, one factor after the other.

When is the order of the product as large as the product of the orders?

:::atom grp.foundations.product-order-forces-pairwise-coprime | Only for coprime orders
Let $a_1, \ldots, a_r$ commute with each other and have the finite orders $n_1, \ldots, n_r$. If $|a_1 \cdots a_r| = n_1 \cdots n_r$, then no two of the orders have a common divisor greater than $1$.
:::

If a prime $p$ divides two of the orders, then $\frac{n_1 \cdots n_r}{p}$ is still a multiple of each of them. So the order of the product divides it, and is smaller than $n_1 \cdots n_r$.

## An element whose order is the least common multiple

The product $ab$ may fail to have the order $L = \operatorname{lcm}(m, n)$. But we are free to take powers of $a$ and $b$ first. Can one always reach $L$ in this way?

We know how to multiply orders that have no common divisor. So write $L$ as such a product, $L = m'n'$, with $m'$ taken from $m$ and $n'$ taken from $n$. Let $|a| = 60 = 2^2 \cdot 3 \cdot 5$ and $|b| = 90 = 2 \cdot 3^2 \cdot 5$, for example. Then $L = 180 = 2^2 \cdot 3^2 \cdot 5$. [Take each prime from the side][^primes] where it has the larger exponent. If both exponents are equal, as for $5$, take it from the left.

[^primes]: ![primes]
  The primes in $60$ and in $90$, one dot for each factor. The dots with a frame are taken: $4$ and $5$ on the left, $9$ on the right.

:::pause
Find a power of $a$ of order $20$ and a power of $b$ of order $9$. What is the order of their product?
+++
For example, $a^3$ has order $60/3 = 20$, and $b^{10}$ has order $90/10 = 9$. They commute, and $20$ and $9$ are coprime. So $a^3b^{10}$ has order $180$, and this is $\operatorname{lcm}(60, 90)$.
:::

:::atom grp.foundations.element-of-lcm-order | One can always reach it
Let $ab = ba$, and let $a$ and $b$ have the finite orders $m$ and $n$. Then there is a product of a power of $a$ and a power of $b$ whose order is $\operatorname{lcm}(m, n)$.
:::

:::atom grp.foundations.element-of-lcm-order.proof-split-the-lcm-into-coprime-parts | Each prime to one side
For each prime $p$ that divides $mn$, compare the powers of $p$ in $m$ and in $n$. If the power in $m$ is at least as large, put it into $m'$. Otherwise put the power in $n$ into $n'$. Then $m'$ divides $m$, and $n'$ divides $n$. No prime divides both $m'$ and $n'$. And $m'n'$ contains each prime with the larger of the two exponents, so $m'n' = \operatorname{lcm}(m, n)$.

Now $a^{m/m'}$ has order $m'$, and $b^{n/n'}$ has order $n'$. They commute, and their orders have no common divisor except $1$. So their product has order $m'n'$.
:::

::live grp-foundations/two-orders show=reach

:::atom grp.foundations.eg-element-of-order-12-from-orders-4-and-6 | Four and six
Let $|a| = 4$ and $|b| = 6$. The prime $2$ is taken from $4$, and the prime $3$ from $6$. So $m' = 4$ and $n' = 3$, and $ab^2$ has order $12$. For $a = 3$ and $b = 2$ modulo $12$ this is $3 + 2 \cdot 2 = 7$, and $7$ has order $12$.
:::

The change can be necessary. Modulo $30$ the residue $5$ has order $6$, and $3$ has order $10$. Their sum $8$ has only the order $15$. But $5 + 2 \cdot 3 = 11$ has order $30$.

::drills build-the-order

## If they do not commute

Everything began with $(ab)^k = a^kb^k$. What is left if $a$ and $b$ do not commute?

:::pause
In $S_3$, the group of the permutations of $1, 2, 3$, let $s = (1\,2)$ and $t = (2\,3)$. Each exchanges two numbers. Let $c = (1\,2\,3)$, which sends $1$ to $2$, $2$ to $3$ and $3$ to $1$. Read products from right to left. Find the orders of $st$ and of $sc$.
+++
$st = (1\,2\,3)$ has order $3$. But $s$ and $t$ have order $2$, and $3$ does not divide $\operatorname{lcm}(2, 2) = 2$. And $sc = (2\,3)$ has order $2$. For commuting elements of the orders $2$ and $3$ it would be $6$.
:::

:::atom grp.foundations.false-coprime-orders-without-commuting | Coprime orders without commuting
*"If $|a| = m$ and $|b| = n$ have no common divisor except $1$, then $|ab| = mn$."*

The elements $s$ and $c$ of $S_3$ have the orders $2$ and $3$, and $sc$ has order $2$.
:::

And what about the least that one could hope for?

:::pause no
Let $a$ and $b$ have finite order. Must $ab$ at least have finite order?
+++
In a finite group it must, since there every element has finite order. In an infinite group it need not. An example can be made from two maps of the real line to itself.
:::

:::atom grp.foundations.false-product-of-finite-orders-finite | Two mirrors
*"If $a$ and $b$ have finite order, then so has $ab$."*

On the real line let $s(x) = -x$ and $r(x) = 1 - x$. These are reflections in the points $0$ and $\frac12$, and each has order $2$. But $s(r(x)) = x - 1$. This is a [shift by one][^mirrors], and it never comes back.
:::

[^mirrors]: ![mirrors]
  First $r$, the reflection in $\frac12$, and then $s$, the reflection in $0$. The red lines are the mirrors, at $0$ and at $\frac12$. The point $2$ goes to $-1$ (hollow dot) and then to $1$.

If you stand between two parallel mirrors, you see infinitely many pictures of yourself. In the same way the powers of $sr$ are the shifts by $0$, $\pm1$, $\pm2$, and so on. They are all different, although $s$ and $r$ have order $2$.

::drills without-sorting

## What to take with you

- If elements commute, one can sort a product. Ask first whether they do.
- To make one of two commuting factors disappear from an equation, raise it to the power of the order of this factor.
- A bound that comes from divisibility has two sides: what does the order divide, and what divides the order? Try small examples to see whether the bounds are reached.
- If the product does not have the order that you want, change the factors first. If elements commute and their orders are coprime, the orders multiply.

:::write whole-proof proof | A proof from memory
Let $a$ and $b$ be elements of a group with $ab = ba$. Let their orders $m$ and $n$ be finite and coprime. Prove that $ab$ has the order $mn$.
+++ hint
Show first that $(ab)^{mn} = e$. Then let $(ab)^k = e$, and raise this equation to a power that makes one of the two factors disappear.
+++
As $a$ and $b$ commute, $(ab)^k = a^kb^k$ for every integer $k$. So $(ab)^{mn} = (a^m)^n(b^n)^m = e$, and $ab$ has a finite order that divides $mn$.

Let $(ab)^k = e$ with $k \ge 1$. Raising this to the power $n$ gives $e = a^{kn}b^{kn} = a^{kn}$. So $m$ divides $kn$, and since $\gcd(m, n) = 1$, it divides $k$. Raising to the power $m$ shows in the same way that $n$ divides $k$. As $m$ and $n$ are coprime, $mn$ divides $k$. So the order of $ab$ is a multiple of $mn$, and it is $mn$.
:::

## Problems

In the first problem $(\mathbb{Z}/31)^\times$ is the group of the residues $1, \ldots, 30$ modulo $31$ under multiplication. In the second problem [a cycle of length $k$](/read/dev.grp.permutations.cycle-decomposition.eight-shuffles) is a permutation that sends $i_1$ to $i_2$, $i_2$ to $i_3$, and so on, and $i_k$ to $i_1$, for $k$ different points, and leaves all other points where they are. In the third one, the exponent $\exp(G)$ is the least $n \ge 1$ with $x^n = e$ for all $x$ in $G$. Every finite group has one. If a group has one, it is the least common multiple of the orders of the elements. In the solutions $\langle x \rangle$ is the set of the powers of $x$, and $\mathbb{Z}/n$ is the group of the residues modulo $n$ under addition. In the last problem $v_p(k)$ is the exponent of the prime $p$ in the integer $k \ge 1$.

::problem x.grp.foundations.coprime-orders.08

::problem x.grp.foundations.coprime-orders.15

::problem x.grp.foundations.coprime-orders.12

::problem x.grp.foundations.coprime-orders.20
