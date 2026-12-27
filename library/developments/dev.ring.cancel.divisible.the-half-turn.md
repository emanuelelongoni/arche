---
id: dev.ring.cancel.divisible.the-half-turn
title: What does the number one know about addition?
status: draft
commission: the reading "what-characteristic" of the inquiry "first-rings" in docs/proposals/levels/designs/first-rings.yaml (issue 1597)
mathematics: dev.ring.cancel.divisible.the-half-turn/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Angles can be added. A third of a turn and three quarters of a turn make $\tfrac{13}{12}$ of a turn, and since full turns do not count, [this is a twelfth][^sum]. We measure all angles in this way, as parts of a turn.

[^sum]: ![sum]
  The inner arc is a third of a turn, the outer one three quarters. Together they end at a twelfth.

But nobody multiplies two angles. Is a third of a turn times a quarter of a turn a twelfth? Then what about a full turn, which is the same angle as none at all? Times a quarter it should be a quarter, and it should also be zero.

So this attempt fails. But there are many other ways to define a product. Has nobody found the right one, or is there none?

:::write guess line
Do you think that there is a reasonable multiplication of angles? What would you ask of it? One line.
:::

## Two halves

"Reasonable" shall mean: together with the addition of angles we get a [ring][^ring]. We do not ask that $xy = yx$.

[^ring]: The product is associative, both distributive laws hold, and there is an element $1$ with $1x = x = x1$ for all $x$. [What a ring is](/read/dev.mod.first.action.what-a-ring-does).

Suppose that somebody has found such a product. Then some angle is the $1$ of this ring. We do not know which one. It is not the full turn, which is $0$, and it need not be a [radian][^radian]. But whatever angle it is, it can be halved. Call the half $u$, so that $1 = u + u$.

[^radian]: In radians a full turn is $2\pi$. That is a choice of a unit for lengths on the circle. It does not give a product of angles.

:::pause
Let $t$ be the half turn. Compute $t \cdot 1$, with $1 = u + u$ and the distributive laws.
+++
$$\begin{aligned} t = t \cdot 1 &= t(u + u) = tu + tu \\ &= (t + t)u = 0u = 0 . \end{aligned}$$

But the half turn is not $0$.
:::

So there is no reasonable multiplication of angles, and it took one line. The associative law was not used, and nobody asked for $xy = yx$. What was used are the distributive laws and the $1$.

:::pause yes
Can one keep the distributive and the associative laws, if one gives up the $1$?
+++
Yes. Say that every product is $0$. Then all these laws hold, because both sides of each are $0$. This is a poor multiplication, but it breaks no rule except the one about the $1$.
:::

The half turn is not the only culprit. A third of a turn becomes $0$ when it is taken three times, and every angle is three times some other angle. The same line works with $3$ in place of $2$, and with every $n \ge 2$.

:::atom ring.cancel.divisible | Why angles cannot be multiplied
Let $A$ be an abelian group, written additively, and $n \ge 1$ a whole number such that every element of $A$ is $na'$ for some $a'$ in $A$, and such that there is a $t \ne 0$ in $A$ with $nt = 0$. Then there is no multiplication on $A$ that makes it a ring with $1$.
:::

Here $na$ means $a + a + \cdots + a$ with $n$ terms. The proof is the line above: $1 = nu$, so $t = t(nu) = (nt)u = 0$. In the middle we have used that a whole number can be moved from one factor to the other. That is the distributive laws once more: $t(u + \cdots + u)$ and $(t + \cdots + t)u$ are both the sum $tu + \cdots + tu$.

::live ring-cancel/own-angle

::drills angles

:::recall guess
You wrote down what you would ask of a product of angles. Which of your demands cannot hold together?
:::

## Count on one element

We can turn the argument into a tool. In every ring and for every whole number $n$

$$n r = n(1 \cdot r) = (n1)r .$$

So if the sum of $n$ ones is $0$, then so is the sum of $n$ copies of [every other element][^rule]. The $1$ knows it for all.

[^rule]: This holds also for negative $n$, with $(-n)r = -(nr)$. In every abelian group $nr$ has a meaning, and [this is how the integers act on it](/read/dev.mod.first.action.what-a-ring-does). In a ring it is the product with $n1$.

:::atom ring.characteristic | The characteristic
Let $R$ be a ring. If $k1 = 0$ for some whole number $k \ge 1$, the least such $k$ is the **characteristic** of $R$. If there is none, the characteristic is $0$.
:::

On the clock with $n$ hours one adds and multiplies the numbers $0$ to $n - 1$ and keeps the remainder on division by $n$. This ring, $\mathbb{Z}/n$, has characteristic $n$, and the integers have characteristic $0$. Take the pairs of an hour from the clock with four hours and an hour from the clock with six, with sums and products place by place. They have characteristic $12$, since $k(1, 1) = 0$ asks for $4 \mid k$ and $6 \mid k$. If the characteristic $c$ is not $0$, it is the [order of the element $1$ in the group of the addition](/read/dev.grp.foundations.order-of-power.come-back), and so the numbers $k$ with $k1 = 0$ are its multiples:

:::aloud
$4 \mid k$ | four divides k
:::

:::atom ring.characteristic.divisibility | Which multiples of one are zero?
Let $R$ be a ring of characteristic $c$ and $n$ an integer. Then $n1 = 0$ if and only if $c$ divides $n$. If $c = 0$, this means $n = 0$.
:::

If a ring has no zero divisors, not every number can occur.

:::pause
Let the characteristic of a ring be $6$. Show that the ring has zero divisors. *Hint:* you need only multiples of $1$.
+++
The elements $2 \cdot 1$ and $3 \cdot 1$ are not $0$, because $6$ is the least number that makes $1$ vanish. Their product is $(1 + 1)(1 + 1 + 1) = 6 \cdot 1 = 0$.
:::

In the same way, if the characteristic is $kl$ with $k, l > 1$, then $(k1)(l1) = (kl)1 = 0$, and neither factor is $0$. In an *integral domain*, a commutative ring with $1 \ne 0$ and without zero divisors, this is excluded. And the characteristic is not $1$ there, because $1 \ne 0$.

:::atom ring.characteristic.domain | The characteristic of a domain
The characteristic of an integral domain is $0$ or a prime number.
:::

A field, where one can divide by everything except $0$, is an integral domain. So this holds for fields. And a finite field cannot have characteristic $0$, for then the multiples of $1$ would be infinitely many. So its characteristic is a prime $p$. The $p$ multiples of $1$ are a copy of $\mathbb{Z}/p$, a small field inside, and [the large field is a vector space over the small one](/read/dev.fld.extensions.finite-domain.room-to-divide).

::drills multiples

## Six elements, and four

Let a ring have six elements. We know nothing else.

By [Lagrange's theorem](/read/dev.grp.cosets.lagrange.equal-cosets) $6 \cdot 1 = 0$. So the characteristic $c$ divides $6$. Could it be $2$? Then $2r = 0$ for all $r$. But in every group with six elements [there is an element of order three][^cauchy]. Such an element is not killed by $2$. For the same reason $c$ is not $3$ and not $1$. So $c = 6$, and the six multiples of $1$ are all different. They are the whole ring. As soon as we know which element is the $1$, we know all products: $(k1)(l1) = (kl)1$. So up to the names of the elements this is the clock with six hours.

[^cauchy]: Cauchy's theorem: if a prime $p$ divides the number of elements of a finite group, then the group has an element of order $p$. [Where it comes from](/read/dev.grp.actions.cauchy.rotating-tuples).

What did we need from the number six? Each of its prime factors is the order of some element, so it divides $c$. As the prime factors $2$ and $3$ are different, their product divides $c$ too.

:::atom ring.cancel.squarefree | Only one ring with ten elements
Let $n \ge 1$ be a whole number that is not divisible by the square of a prime, for example $n = 10$ or $n = 30$. Then every ring with $1$ that has exactly $n$ elements is isomorphic to $\mathbb{Z}/n$. In particular it is commutative.
:::

So nobody will ever find a ring with thirty elements in which $xy \ne yx$ for some $x$ and $y$.

It may seem that the addition always decides the ring, up to the names of the elements. Take the pairs of bits, with $(1, 0) + (1, 0) = (0, 0)$ and so on. This is a group with four elements in which everything taken twice is $0$. Say that one of the elements, not $0$, is to be the $1$, and let $a$ be another one. Then the elements are $0$, $1$, $a$ and $a + 1$. What is $a \cdot a$? It turns out that one may choose $a^2 = 0$, or $a^2 = a$, or $a^2 = a + 1$. Each choice gives a ring, as the first problem below will show, and [the three rings are different][^three]. (With $a^2 = 1$ one gets the first ring again, because then $(a + 1)^2 = 0$.)

[^three]: ![three]
  Each arrow leads from an element to its square. From top to bottom $a^2 = 0$, $a^2 = a$ and $a^2 = a + 1$.

:::pause
In which of the three rings is every element other than $0$ a unit?
+++
In the third. There $a(a + 1) = a^2 + a = 2a + 1 = 1$. So this is a field with four elements. In the first $a \cdot a = 0$, and in the second $a(a + 1) = a^2 + a = 2a = 0$.
:::

So the same addition can belong to a field and to rings with zero divisors. The $1$ tells us how its own multiples multiply everything. It does not tell us what $a \cdot a$ is.

::drills sizes

:::write whole-proof proof | Ten elements, with nothing in front of you
Let $R$ be a ring with ten elements, not assumed to be commutative. Prove that $R$ is isomorphic to $\mathbb{Z}/10$. You may use the theorems of Lagrange and Cauchy.
+++ hint
What is the least $c \ge 1$ with $c1 = 0$? It divides ten. Exclude $1$, $2$ and $5$.
+++
Let $c \ge 1$ be the least number with $c1 = 0$. It exists and divides $10$, because $c$ is the order of the element $1$ in a group with ten elements.

By Cauchy's theorem there are elements $s$ of order $2$ and $t$ of order $5$ in this group. We have $cs = (c1)s = 0$ and $ct = (c1)t = 0$. So $2$ and $5$ divide $c$. Together with $c \mid 10$ this gives $c = 10$.

So the elements $0, 1, 2 \cdot 1, \dots, 9 \cdot 1$ are ten different elements, and there are no others in $R$. The map from $\mathbb{Z}/10$ to $R$ that sends the class of $k$ to $k1$ is well defined, because $10 \cdot 1 = 0$. It is a bijection, as we have seen. It respects sums, and it respects products, because $(k1)(l1) = (kl)1$. It sends $1$ to $1$. So it is an isomorphism.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that no product fits an addition, suppose that there is one, and calculate with the laws and with what you know about the addition.
- In a ring $nr = (n1)r$. What happens to the $1$ under repeated addition says a good deal about every element.
- An integral domain has the characteristic $0$ or a prime. The reverse need not hold: the pairs of bits, multiplied place by place, have characteristic $2$ and zero divisors.
- If no square of a prime divides the number of elements, there is only one ring of this size, up to isomorphism.
- In general the addition does not decide the ring, not even up to isomorphism.
:::

## Problems

The last part of the first problem speaks of left zero divisors. These are the $a \ne 0$ with $ab = 0$ for some $b \ne 0$. If there are exactly $n \ge 1$ of them, [the ring has at most $(n + 1)^2$ elements](/read/dev.ring.cancel.few-divisors.nine-at-most).

::problem x.ring.cancel.four-elements

:::write fractions-one-product proof | How many ways to multiply fractions?
Take the fractions with their usual addition, and forget their multiplication. Find all products $x * y$ that make them a ring. Show that each of these rings is isomorphic to the usual one. Then do the same for the integers. How many products are there in each case?
+++ hint
Let $m = 1 * 1$, where $1$ is the usual number one. It need not be the one of the new ring. Compute $2 * 3$ and $\tfrac12 * \tfrac13$.
+++ hint
Once you have a formula for $x * y$, ask when there is an $e$ with $e * y = y$ for all $y$.
+++
Let $m = 1 * 1$. For whole numbers $k, l$ the distributive laws give $k * l = kl\,m$, also for negative ones. Let $x = \tfrac kr$ and $y = \tfrac ls$. Then $rs(x * y) = (rx) * (sy) = k * l = kl\,m$. So $x * y = mxy$.

Conversely, for every fraction $m$ this product is associative and distributive. An element $e$ with $e * y = mey = y$ for all $y$ exists if and only if $m \ne 0$, and then $e = \tfrac1m$. So the products are $x * y = mxy$ with $m \ne 0$, and there are infinitely many. The map $x \mapsto mx$ is a bijection that respects sums, and $m(x * y) = (mx)(my)$. It sends $\tfrac1m$ to $1$. So it is an isomorphism to the usual ring.

For the integers the same calculation gives $x * y = mxy$ with an integer $m$. Now $me = 1$ must hold with an integer $e$. So $m = 1$ or $m = -1$, and there are two products. In the second one $-1$ is the one, and $x \mapsto -x$ is an isomorphism to the usual ring.
:::
