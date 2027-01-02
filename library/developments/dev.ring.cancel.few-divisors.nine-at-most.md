---
id: dev.ring.cancel.few-divisors.nine-at-most
title: What does a finite ring know by counting?
status: draft
commission: the reading "what-finite-ring-know-by" of the inquiry "first-rings" in docs/proposals/levels/designs/first-rings.yaml (issue 1597)
mathematics: dev.ring.cancel.few-divisors.nine-at-most/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody has a [ring][^ring], and tells you one thing about it: exactly two of its elements are [zero divisors][^zd]. You may not ask what the elements are. You may not even ask whether there are finitely many of them.

[^ring]: One can add, subtract and multiply, and there is a $1$. The multiplication need not be commutative. [What a ring is](/read/dev.mod.first.action.what-a-ring-does).

[^zd]: An $a \ne 0$ is a *left zero divisor* if $ax = 0$ for some $x \ne 0$, and a *right zero divisor* if $xa = 0$ for some $x \ne 0$. A *zero divisor* is one or the other. We do not count $0$ itself. [Where they come from](/read/dev.ring.cancel.square-roots.more-than-two).

Then I can tell you that the ring has at most nine elements.

This sounds too good. The integers have no zero divisors at all, and there are infinitely many of them. Should it not be possible to take a large ring and to spoil it just a little?

:::write guess line
Try to build an infinite ring that has zero divisors, but only finitely many. How far do you get? One line.
:::

## One small accident

Here is an attempt. Take pairs $(k, r)$ of an integer $k$ and a bit $r$, which is $0$ or $1$ with $1 + 1 = 0$. Add and multiply them place by place. The product of $(0, 1)$ and $(2, 0)$ is $(0, 0)$. That is one accident. Is it the only one?

No, because the product of $(0, 1)$ with $(4, 0)$ is zero too, and so it is with $(6, 0)$ and [every other $(k, 0)$][^spread]. So all of these with $k \ne 0$ are zero divisors, and there are infinitely many. The failure has a reason, and the reason will be our proof.

[^spread]: ![spread]
  Above the pairs $(k, 1)$, below the pairs $(k, 0)$, with $k$ from left to right. Filled are the zero divisors. The small circle is zero.

:::pause
Let $ab = 0$ with $a \ne 0$ and $b \ne 0$. Which other elements does this make into left zero divisors? *Hint:* multiply the equation by something, on the side where it does not disturb.
+++
For every $y$ in the ring we have $(ya)b = y(ab) = 0$. So every multiple $ya$ is $0$ or a left zero divisor. The accident spreads to all of these.
:::

In our example $(0, 1)$ has only two multiples. There the many zero divisors came from the other side: they are the elements whose product with $(0, 1)$ is $0$. We say that they *kill* it. We need both families.

Suppose now that there are exactly $n$ left zero divisors, with $n \ge 1$, and let $a$ be one of them. Then there are at most $n + 1$ different multiples $ya$: these $n$ elements, and $0$.

That does not yet say that the ring is small. It may have very many elements $y$ and only few products $ya$. But then many $y$ must have the same product with $a$. And if $ya = y'a$, then $(y - y')a = 0$. So the difference $y - y'$ is $0$, or it is itself a left zero divisor, since it kills $a$. [There are few of those too][^nine].

[^nine]: ![nine]
  The numbers $0$ to $8$, calculated modulo $9$, with $a = 3$. Each column has the same product with $3$, which stands below it. The first column consists of the numbers that are sent to $0$.

Let us count. Send each $y$ to $ya$. Fix a $y'$. The elements $y$ with the same product as $y'$ are the $y' + k$ with $ka = 0$. There are as many of them as there are such $k$, and so [every value is taken equally often][^fibres]. Hence

$$\begin{aligned} \text{size of } R = {}& (\text{number of values } ya) \\ &\cdot (\text{number of } k \text{ with } ka = 0) . \end{aligned}$$

Both factors are at most $n + 1$.

[^fibres]: The map $y \mapsto ya$ respects sums. For such maps this is always so: [the elements with a given value form a copy of those that are sent to $0$](/read/dev.grp.homs.kernel.which-subgroups).

:::atom ring.cancel.few-divisors | Few zero divisors, small ring
Let $R$ be a ring, commutative or not, with exactly $n$ left zero divisors, where $n \ge 1$ is a whole number. Then $R$ is finite, and it has at most $(n + 1)^2$ elements. The same holds for right zero divisors.
:::

For right zero divisors one reads all products in the other order.


With $n = 2$ these are the nine elements of the beginning. (We were not told on which side the two elements are zero divisors. But if $ab = 0$ with $a, b \ne 0$, then $a$ is a left one. So one or both of the two are left zero divisors, and nine is enough in each case.) And there is a ring with nine. On the clock with nine hours, where one adds and multiplies the numbers $0$ to $8$ and keeps the remainder on division by $9$, the zero divisors are $3$ and $6$, and no others. In the same way, for each prime $p$ the clock with $p^2$ hours, the ring $\mathbb{Z}/p^2$, has $p^2$ elements, and its zero divisors are the $p - 1$ hours $p, 2p, \dots, (p - 1)p$. So the bound cannot be improved for $n = p - 1$.

:::recall guess
This was your attempt. Which of its elements spread the accident?
:::

The condition $n \ge 1$ was used when we took an $a$. Without a first accident nothing can spread, and there is no bound: the integers are an example.

::drills few

::live ring-cancel/own-columns show=columns

## One element at a time

Now let the ring be finite from the beginning. Counting then says something about each single element.

:::pause
Let $R$ be a finite commutative ring, and let $a$ be an element that kills nothing but $0$. Why has $a$ an inverse? *Hint:* $x \mapsto ax$ is a map from $R$ to $R$.
+++
If $ax = ay$, then $a(x - y) = 0$, so $x = y$. Different elements have different images. So the images are as many as the elements of $R$. As $R$ is finite, every element is an image, and in particular $1$ is one. There is a $b$ with $ab = 1$.
:::

What if the ring is not commutative? Suppose that $ax = 0$ only for $x = 0$. The argument still gives a $b$ with $ab = 1$. But an inverse should also satisfy $ba = 1$, and the count did not speak of this side.

The trick is to use the argument again, for $b$. If $bx = 0$, then $x = abx = 0$. So $b$ kills nothing but $0$ either, and there is a $c$ with $bc = 1$. Now look at the product $abc$. Read as $(ab)c$ it is $c$, and read as $a(bc)$ it is $a$. So $c = a$, and $ba = 1$.

With all products written in the other order, the same argument shows that an element is a unit if $xa = 0$ only for $x = 0$. So an element that is not a unit is $0$, or a zero divisor on both sides. And a unit is no zero divisor: if $u$ is its inverse and $ax = 0$, then $x = uax = 0$, and if $xa = 0$, then $x = xau = 0$.

:::atom ring.cancel.finite-sides | In a finite ring there is no third kind
Let $a \ne 0$ be an element of a finite ring, commutative or not. Then either $a$ is a unit, or $a$ is a left and a right zero divisor, and not both. In particular, if $ab = 1$ in a finite ring, then $ba = 1$.
:::

Among the integers the number $2$ is of a third kind: it can be cancelled and not inverted. In a finite ring nothing of this kind has room.

For an integral domain, a commutative ring with $1 \ne 0$ and without zero divisors, this gives a remarkable sentence:

:::atom ring.residues.finite-domain | Finite domains
Every finite integral domain is a field.
:::

In a *field* one can divide by everything except $0$.

Each element other than $0$ has an inverse, and the proof does not say which element it is.

### The clocks

On the clock with $n \ge 2$ hours one can say which hours are of which kind. Let $0 < a < n$, and let $d$ be the greatest common divisor of $a$ and $n$. If $d > 1$, then $a \cdot \tfrac nd = \tfrac ad \cdot n$ is $0$ on this clock, and $\tfrac nd$ is not. So $a$ is a zero divisor. If $d = 1$, then [there are integers $x$ and $y$ with $ax + ny = 1$][^bezout], and so $ax = 1$ on the clock.

[^bezout]: The greatest common divisor of two integers is a sum of multiples of them. [More about calculating with remainders](/read/dev.nt.division.linear-congruence.what-remainders-keep).

:::atom ring.residues.annihilator | Zero divisors of a clock
Let $n \ge 2$ and $0 < a < n$. On the clock $\mathbb{Z}/n$ the hour $a$ is a zero divisor if and only if $a$ and $n$ have a common divisor greater than $1$.
:::

If $n$ is a prime, there is no such $a$. If $n = kl$ with $1 < k, l < n$, then $k$ is one. And on the clock with one hour $1 = 0$. So we know which clocks are fields:

:::atom ring.residues.prime-field | Which clocks are fields?
For $n \ge 1$ the ring $\mathbb{Z}/n$ is a field if and only if $n$ is a prime number.
:::

::drills kinds

::live ring-cancel/own-columns show=kinds

## What did finiteness do?

It was used at one place: a map from $R$ to $R$ that sends different elements to different elements reaches every element. This is what fails for $x \mapsto 2x$ among the integers.

For the maps $x \mapsto ax$ it sometimes holds although the ring is infinite. Take the real $2 \times 2$ matrices. The map $X \mapsto AX$ is then a linear map from a space of dimension four to itself. For such maps [one-to-one and onto are again the same][^dim]. Now one counts the elements of a basis, where before one counted the elements of the ring. The rest of the proof can stay word for word. For $n \times n$ matrices the dimension is $n^2$, and nothing else changes. So every square matrix with real entries is $0$, a unit, or a zero divisor on both sides.

[^dim]: [What does equal dimension buy?](/read/dev.lin.dimension.equal.two-for-one) The same proof works for every ring that is a vector space of finite dimension over a field in such a way that all maps $x \mapsto ax$ and $x \mapsto xa$ are linear.

Where neither count is possible, the two sides may come apart. There are rings with elements $a$ and $b$ such that $ab = 1$ and $ba \ne 1$. [One of them is known from school](/read/dev.ring.cancel.one-shift.the-lost-constant).

::drills without

:::write whole-proof proof | Few zero divisors, with nothing in front of you
Let $R$ be a ring, not necessarily commutative, with exactly $n$ left zero divisors, $n \ge 1$. Prove that $R$ has at most $(n + 1)^2$ elements. Watch the order of the factors.
+++ hint
Take a left zero divisor $a$, with $ab = 0$ and $b \ne 0$. Look at the map $y \mapsto ya$.
+++ hint
Two sets have to be small: the values of this map, and the elements that it sends to $0$.
+++
Let $a \ne 0$ and $b \ne 0$ with $ab = 0$. Let $K$ be the set of all $y$ with $ya = 0$, and let $Ra$ be the set of all $ya$.

Each $y \ne 0$ in $K$ is a left zero divisor, because $ya = 0$ and $a \ne 0$. So $K$ has at most $n + 1$ elements. Each $ya \ne 0$ in $Ra$ is a left zero divisor, because $(ya)b = y(ab) = 0$ and $b \ne 0$. So $Ra$ has at most $n + 1$ elements.

Let $y'a$ be an element of $Ra$. We have $ya = y'a$ if and only if $(y - y')a = 0$, that is, if and only if $y = y' + k$ with $k$ in $K$. So each element of $Ra$ comes from exactly as many $y$ as $K$ has elements. As each $y$ has one value, $R$ has $\lvert Ra \rvert \cdot \lvert K \rvert \le (n + 1)^2$ elements.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When all attempts at a counterexample fail in the same way, look at the way in which they fail. It may be the proof.
- From $ab = 0$ with $a, b \ne 0$ come two families of left zero divisors, if one leaves out $0$: the multiples $ya$, and all $y$ with $ya = 0$. In a large ring one of them is large.
- To bound the size of something, map it, and bound the number of values and the number of elements with the same value.
- In a finite ring, what can be cancelled can be inverted. The proof shows that there is an inverse, and does not say which element it is.
- Ask of a proof what finiteness did in it. If it only made an injective map reach everything, a finite dimension may do the same.
:::

## Problems

:::write four-or-nine proof | The ring of the beginning
Somebody has a ring with exactly two left zero divisors. By the theorem on few zero divisors it has at most nine elements. Show that it has four or nine, and that both occur.
+++ hint
In a finite ring, the left zero divisors are also the right zero divisors. So in the proof above neither $K$ nor $Ra$ consists of $0$ alone.
+++ hint
$K$ and $Ra$ are closed under sums and differences. If one of them has two elements and the other three, some element of both, not $0$, would have to vanish when taken twice, and when taken three times.
+++
The ring is finite. Let $a$ be one of the zero divisors, and let $K$ and $Ra$ be as in the proof above. The set $Ra$ contains $a \ne 0$. As $a$ is also a right zero divisor, $K$ contains an element other than $0$. Both sets consist of $0$ and one or both of the two zero divisors $u$ and $v$. So each has two or three elements.

Suppose that one of them has two elements, say $0$ and $u$, and the other the three elements $0, u, v$. Both are groups under addition. In a group with two elements $u + u = 0$, and in a group with three elements $u + u + u = 0$. Together $u = 0$, which is false. So both have two elements, or both have three, and the ring has $2 \cdot 2 = 4$ or $3 \cdot 3 = 9$ elements.

Both occur. The clock with nine hours has the zero divisors $3$ and $6$. And the pairs of bits, multiplied place by place, form a ring with four elements and the zero divisors $(1, 0)$ and $(0, 1)$.
:::

:::write nine-field proof | A field for nothing
Take all $a + bi$, where $a$ and $b$ are hours of the clock with three hours, and calculate with $i^2 = -1$. Show that these nine elements form a field, without computing a single inverse. What happens with five hours in place of three? How many zero divisors are there then?
+++ hint
When is $a^2 + b^2 = 0$ on the clock with three hours? Multiply $a + bi$ by $a - bi$.
+++ hint
With five hours, $2^2 + 1^2 = 0$. Suppose that $a + bi$ is a zero divisor. What is $a^2 + b^2$?
+++
The rules of a commutative ring hold for the $a + bi$ with integers $a$ and $b$, and they stay true when one keeps only remainders. On the clock with three hours squares are $0$ or $1$. So $a^2 + b^2 = 0$ only if $a = b = 0$.

Let $z = a + bi \ne 0$ and $zw = 0$. Multiply by $a - bi$. This gives $(a^2 + b^2)w = 0$, where $a^2 + b^2$ is an hour other than $0$ and has an inverse. So $w = 0$. There are no zero divisors. The ring is a finite integral domain, and hence a field.

With five hours $(2 + i)(2 - i) = 4 + 1 = 0$, so there are zero divisors. If $z = a + bi \neq 0$ and $a^2 + b^2 = 0$, then $z(a - bi) = 0$ and $a - bi \ne 0$, so $z$ is a zero divisor. If $a^2 + b^2 \ne 0$, then as before $z$ kills only $0$. So we count the pairs $(a, b) \ne (0, 0)$ with $a^2 = -b^2 = (2b)^2$, that is, with $a = 2b$ or $a = -2b$. For each of the four $b \ne 0$ these are two different $a$, and for $b = 0$ there is none. So there are eight zero divisors among the $25$ elements.
:::
