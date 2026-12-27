---
id: dev.ring.crt.pair.which-remainders-occur
title: Which pairs of remainders occur?
status: draft
commission: reading 6 in docs/vision/maps/iteration-1.md
checks: dev.ring.crt.pair.which-remainders-occur/checks/
mathematics: dev.ring.crt.pair.which-remainders-occur/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: ring.divisors.ring, capability: state}
  - {atom: ring.split.ideals, capability: apply}
  - {atom: ring.quotient.ring, capability: apply}
  - {atom: ring.forced.classeslaw, capability: apply}
  - {atom: grp.homs.fibres-of-homomorphism, capability: apply}
---

Is there an integer that leaves the remainder $3$ on division by $8$ and the remainder $7$ on division by $12$? Yes, for example $19 = 2 \cdot 8 + 3 = 12 + 7$.

And the remainders $3$ and $6$? No. The first makes the integer odd, and the second makes it even.

:::pause
What about the remainders $3$ and $5$? Now both make the integer odd. Look for one before you read on.
+++
There is none. The positive integers with remainder $3$ on division by $8$ are $3, 11, 19, 27, 35, \dots$. Their remainders on division by $12$ are $3, 11, 7, 3, 11, \dots$. Three steps of $8$ make $24$, which is a multiple of $12$, so the list repeats, and $5$ is not in it. Adding $24$ changes neither remainder, so there is no negative one either.
:::

So more can go wrong than odd against even. What must two remainders agree on? And if they agree on it, is there always a number that has both?

:::write guess short | A guess
Let $r$ be a remainder on division by $8$, and $s$ one on division by $12$. There are $8 \cdot 12 = 96$ pairs $(r, s)$. Which condition on $r$ and $s$ do you expect? How many pairs satisfy it?
:::

## What two remainders have in common

Divide by $4$ instead. An integer $8k + 3$ leaves the remainder $3$ on division by $4$, and an integer $12l + 5$ leaves the remainder $1$. No integer does both.

This is a test for every pair $(r, s)$. If $x$ has the remainder $r$ modulo $8$ and $s$ modulo $12$, then $8$ divides $x - r$ and $12$ divides $x - s$. So $4$ divides both differences, and it divides $r - s$.

There are $8 \cdot 12 = 96$ pairs. For each $r$ there are three numbers $s$ that pass the test, so [$24$ pairs pass][^grid]. Do all of them occur?

[^grid]: ![grid]
  The row gives the remainder modulo $8$, and the column the remainder modulo $12$. The dots mark the pairs whose difference is divisible by $4$. The circle is the pair $(3, 7)$ of the number $19$.

Count the pairs that occur. Two integers have the same pair of remainders exactly when their difference is divisible by $8$ and by $12$, that is, by their least common multiple $24$. So the numbers $0, 1, \dots, 23$ have $24$ different pairs. All of these pass the test, and only $24$ pairs pass it. So every pair that passes the test occurs.

:::recall guess
The condition is that $4$ divides $r - s$, and $24$ pairs satisfy it.
:::

::live ring-crt/pair

::drills test

The count is short, but it does not find the number. And it says nothing where there are infinitely many remainders. So let us look for a reason.

## Remainders modulo an ideal

Let $I$ be an ideal of a ring $R$. The ring has a $1$, but its multiplication need not commute, and ideals are two-sided. We say that $x$ *has the remainder $r$ modulo $I$* if $x - r \in I$. For the ideal $(8)$ of the multiples of $8$ in $\mathbb{Z}$ this says that $8$ divides $x - r$. A remainder now has many names: $3$, $11$ and $-5$ are one and the same remainder modulo $8$, namely the class $3 + (8)$. The classes $r + I$ are the elements of [the ring $R/I$](/atom/ring.quotient.ring).

Take two ideals $I$ and $J$. Then each element has two remainders.

:::atom ring.crt.kernel | Both remainders at once
The map

$$\varphi : R \to R/I \times R/J, \qquad \varphi(x) = (x + I,\ x + J)$$

is a ring homomorphism, and its kernel is $I \cap J$.
:::

:::aloud
$R/I \times R/J$ | R mod I times R mod J
$I \cap J$ | I intersected with J
$x + I$ | x plus I, or the class of x modulo I
:::

Pairs are added and multiplied one coordinate at a time, so $\varphi$ respects sums and products, and $\varphi(1) = (1, 1)$. And $\varphi(x)$ is zero exactly when $x$ is in $I$ and in $J$.

So two elements have the same pair of remainders exactly when they differ by an element of $I \cap J$. For $(8)$ and $(12)$ this ideal is $(24)$.

And what takes the place of $4$? The elements $i + j$ with $i \in I$ and $j \in J$ form an ideal $I + J$, [the smallest one that contains both](/atom/ring.ideals.join). If $x$ has the remainders $r$ and $s$, then

$$r - s = (x - s) - (x - r),$$

and here $x - s$ is in $J$ and $x - r$ is in $I$. So $r - s$ is in $I + J$. For $(8)$ and $(12)$ the sum is $(4)$. It contains $4 = 12 - 8$, and all its elements are multiples of $4$.

## Nothing else can go wrong

:::pause
Suppose that $r - s$ is in $I + J$, so that $r - s = i + j$ with $i \in I$ and $j \in J$. Can you write down an element with the remainders $r$ and $s$?
+++
Take $x = r - i$. It differs from $r$ by an element of $I$. And $r - i = s + j$, so it differs from $s$ by an element of $J$.
:::

:::atom ring.crt.image | Which pairs occur
Let $I$ and $J$ be ideals of a ring $R$, and let $r, s \in R$. Some element has the remainder $r$ modulo $I$ and the remainder $s$ modulo $J$ exactly when $r - s \in I + J$.

If $r - s = i + j$ with $i \in I$ and $j \in J$, then $x = r - i = s + j$ is one. All of them together are the elements of $x + (I \cap J)$.
:::

We have seen that the condition is necessary. It is enough, because $r - i$ differs from $r$ by an element of $I$, and it is also $s + j$, which differs from $s$ by an element of $J$. The last sentence holds because two elements have the same two remainders exactly when they differ by an element of $I \cap J$.

This finds the numbers as well. For the remainders $3$ and $7$ write $3 - 7 = -4 = 8 - 12$. So $i = 8$, and [$x = 3 - 8 = -5$][^steps]. All solutions are the numbers $-5 + 24k$, and one of them is $19$.

::live ring-crt/pair show=steps

[^steps]: ![steps]
  The light dots are the given remainders, the dark ones are solutions. From $3$ one step of $8$ leads to $-5$, and from $7$ one step of $12$ leads there too. A step of $24$ leads to the next solution, $19$.

::drills find

Two ideals have come in, and they do different things. To come from $s$ to $r$ you may take two steps, one in $J$ and one in $I$. This is what $I + J$ is made of. To come from one solution to another you take a single step, and it must not change either remainder. So it lies in $I \cap J$.

If $R/I$ and $R/J$ are finite, [a count ties the two together][^diamond]:

$$|R/(I \cap J)| \cdot |R/(I + J)| = |R/I| \cdot |R/J| .$$

[^diamond]: ![diamond]
  How many classes there are modulo each of the four ideals, for $I = (8)$ and $J = (12)$. A line joins an ideal to a larger one below it. Left times right is the same as top times bottom.

First look at $8$ and $12$. Sort the $96$ pairs by what $r - s$ is modulo $4$. There are four kinds. The dots in the grid are the pairs of the first kind. Move all dots one place to the right, and let those that leave the grid come in again at the left. This gives the pairs of another kind, because $r - s$ changes by $-1$, or by $11$ for a dot that comes in again, and this is the same modulo $4$. After three such moves every kind has come up. So there are $24$ pairs of each kind, and $96 = 24 \cdot 4$.

In general, send the pair $(r + I,\ s + J)$ to the class of $r - s$ modulo $I + J$. Other names for $r$ and $s$ lead to the same class, because $I$ and $J$ are contained in $I + J$. The map respects addition. Every class is reached, since $(t + I,\ 0 + J)$ goes to the class of $t$. So [it takes each of its $|R/(I + J)|$ values equally often](/atom/grp.homs.fibres-of-homomorphism).

How often is the value $0$ taken? The pairs that go to $0$ are those with $r - s \in I + J$, and these are the pairs that occur. There are as many of them as classes modulo $I \cap J$. So each value is taken $|R/(I \cap J)|$ times.

::drills two-ideals

## When every pair occurs

If $I + J = R$, there is no condition left, and every pair occurs. Conversely, suppose we only know that the pair $(1, 0)$ occurs. Then $1 = 1 - 0$ is in $I + J$, and an ideal that contains $1$ is the whole ring. So this one pair decides about all the others.

It also helps to find the others. Write $1 = a + b$ with $a \in I$ and $b \in J$. Then $b = 1 - a$ has the remainders $1$ and $0$, and $a = 1 - b$ has the remainders $0$ and $1$. Remainders can be multiplied and added. So $rb + sa$ has the remainder $r \cdot 1 + s \cdot 0 = r$ modulo $I$, and $r \cdot 0 + s \cdot 1 = s$ modulo $J$.

:::atom ring.crt.preimage | One formula for all pairs
Let $I$ and $J$ be ideals of a ring $R$ with $I + J = R$, and let $1 = a + b$ with $a \in I$ and $b \in J$. For all $r, s \in R$ the element

$$x = rb + sa$$

has the remainder $r$ modulo $I$ and the remainder $s$ modulo $J$. The rings $R/(I \cap J)$ and $R/I \times R/J$ are isomorphic, by $x + (I \cap J) \mapsto (x + I,\ x + J)$.
:::

The last sentence holds because $\varphi$ is now onto, and its kernel is $I \cap J$. This is the *Chinese remainder theorem*.

Take the moduli $8$ and $15$. Here $1 = 16 - 15$, so $a = 16$ and $b = -15$, and the formula is $x = -15r + 16s$. For the remainders $3$ and $7$ it gives $-45 + 112 = 67$, and indeed $67 = 8 \cdot 8 + 3 = 4 \cdot 15 + 7$. The equation $1 = 16 - 15$ was found once, and it serves for all $120$ pairs.

::live ring-crt/pair show=formula

::drills one-line

For integers one can also put the whole question into one equation. A number with the remainder $r$ modulo $m$ is $r + mu$ for some integer $u$. If it also has the remainder $s$ modulo $n$, it is $s + nv$ for some integer $v$.

:::atom ring.crt.as-one-equation | Two remainders, one equation
Let $m, n \ge 1$ and $r, s$ be integers. The integers $x$ with remainder $r$ modulo $m$ and $s$ modulo $n$ correspond one to one to the integer solutions $(u, v)$ of

$$mu - nv = s - r,$$

by $x = r + mu = s + nv$. There is a solution exactly when the greatest common divisor of $m$ and $n$ divides $r - s$.
:::

The number $x$ determines $u$ and $v$, since $m$ and $n$ are not $0$. And why the greatest common divisor $d$? As we saw for the pairs that occur, there is a solution exactly when $r - s$ is in $(m) + (n)$. Every element of this ideal is a multiple of $d$. Conversely, $d = mk + nl$ for some integers $k$ and $l$, as Euclid's algorithm shows, so every multiple of $d$ is in it.

For the remainders $3$ and $7$ modulo $8$ and $12$ the equation is $8u - 12v = 4$. One solution is $u = 2$ and $v = 1$, which gives $19$. For $3$ and $5$ it is $8u - 12v = 2$, and the left side is always divisible by $4$. Over the rational numbers one could divide by $8$. Over the integers, divisibility can stand in the way.

::drills equation

## Two values of a polynomial

:::pause
Is there a polynomial $f$ with integer coefficients and with $f(1) = 1$ and $f(-1) = 0$?
+++
No. A term $ax^k$ has the same value at $1$ and at $-1$ if $k$ is even. If $k$ is odd, the values are $a$ and $-a$, and their difference is $2a$. So $f(1) - f(-1)$ is even.
:::

This is again a question about two remainders. For an integer $c$ each difference $x^k - c^k$ is a multiple of $x - c$, and so $f - f(c)$ is a multiple of $x - c$ too. So the value $f(c)$ is a remainder of $f$ modulo the ideal $(x - c)$ of $\mathbb{Z}[x]$. No other integer $u$ is one: if $f - u$ is a multiple of $x - c$, put in $c$ for $x$, and $f(c) = u$. We are asking about the ideals $I = (x - 1)$ and $J = (x + 1)$.

Their sum contains $(x + 1) - (x - 1) = 2$, and so it contains every even number. So every pair of integers with an even difference occurs. An odd difference is impossible. In $f(1) - f(-1)$ the terms with even exponents cancel, and the terms with odd exponents count twice.

:::atom ring.crt.values-at-one-and-minus-one | The values at 1 and −1
The map $f \mapsto (f(1), f(-1))$ from $\mathbb{Z}[x]$ to $\mathbb{Z} \times \mathbb{Z}$ is a ring homomorphism. The pairs $(r, s)$ that it reaches are [those with $r - s$ even][^values]. Its kernel is the ideal $(x^2 - 1)$.
:::

[^values]: ![values]
  The pairs $(r, s)$ near $(0, 0)$. Only the full dots are reached. The pair $(1, 0)$, just to the right of the middle, is not.

Why this kernel? If $f(1) = 0$, then $f = (x - 1)g$ for some $g$, and $f(-1) = -2g(-1)$. If this is $0$ too, then $g$ is a multiple of $x + 1$, and $f$ is a multiple of $(x - 1)(x + 1) = x^2 - 1$.

If $r - s = 2k$, then $f = r + k(x - 1)$ has the two values. For $8$ and $4$ this is $2x + 6$.

::live ring-crt/two-values

Now allow rational coefficients. Then one can divide by $2$, and $1 = \tfrac12 (1 - x) + \tfrac12 (1 + x)$. Every pair of rational numbers occurs, and the formula $rb + sa$ gives

$$f = \tfrac12 r (1 + x) + \tfrac12 s (1 - x) .$$

::drills values

## What did we use?

To find out which pairs occur we only added and subtracted. So the answer is the same for two subgroups $I$ and $J$ of any abelian group. Multiplication came in when $I + J$ was all of $R$. Without it we would have to split each difference $r - s$ separately. With it we split $1$ once, and multiply.

At the beginning we could count, because the number of pairs was finite. An injective map between two finite sets of the same size reaches everything. For infinite sets this can fail. Different classes modulo $(x^2 - 1)$ have different pairs of values, and there are infinitely many of both, and still $(1, 0)$ is not reached.

::drills what-is-used

## What to take with you

- Two remainders can be prescribed together exactly when they agree on what they have in common, the remainder modulo $I + J$.
- Two solutions differ by an element of $I \cap J$.
- If $1 = a + b$ with $a \in I$ and $b \in J$, then $rb + sa$ has the remainder $r$ modulo $I$ and $s$ modulo $J$.

:::write whole-proof proof | One proof from memory
Let $I$ and $J$ be ideals of a ring $R$, and let $r, s \in R$. Prove that there is an $x \in R$ with $x - r \in I$ and $x - s \in J$ if and only if $r - s \in I + J$. Then describe all such $x$, if one of them is known.
+++ hint
Write $r - s$ in two ways: with $x$ in the middle, and as $i + j$.
+++
Let $x$ be such an element. Then $r - s = (r - x) + (x - s)$. The first part is in $I$ and the second in $J$, so $r - s \in I + J$.

Conversely, let $r - s = i + j$ with $i \in I$ and $j \in J$. Put $x = r - i$. Then $x - r = -i$ is in $I$. And $x = s + j$, so $x - s = j$ is in $J$.

Let $x$ be one solution. If $y$ is another, then $y - x = (y - r) - (x - r)$ is in $I$, and $y - x = (y - s) - (x - s)$ is in $J$. So $y - x \in I \cap J$. Conversely, if $z \in I \cap J$, then $x + z$ is a solution too, since $x + z - r = (x - r) + z$ is in $I$, and $x + z - s = (x - s) + z$ is in $J$. So the solutions are the elements of $x + (I \cap J)$.
:::

## Problems

In the first problem one step of a proof is wrong. In the second there are three remainders, and you can begin by joining two of them into one. There $x \equiv r \pmod m$ says that $x$ has the remainder $r$ modulo $m$.

::problem x.grp.products.crt.10

::problem x.ring.crt.three-moduli
