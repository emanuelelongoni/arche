---
id: dev.ring.factors.associates.forgetting-units
title: When are two factorisations the same?
status: draft
commission: the reading "what-mean-one-element-divides" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml (issue 1597)
mathematics: dev.ring.factors.associates.forgetting-units/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take all numbers $a + b\sqrt2$, where $a$ and $b$ are integers. Sums, differences and products of such numbers are again such numbers. Among them $7$ can be split:

$$7 = (3 + \sqrt2)(3 - \sqrt2) ,$$

because $9 - 2 = 7$. But also

$$7 = (5 + 3\sqrt2)(5 - 3\sqrt2) ,$$

because $25 - 18 = 7$. Every whole number greater than $1$ has only one factorisation into primes, apart from the order. Does $7$ have two different factorisations here?

:::write guess line
What do you think, and how would you find out? One line.
:::

## Can one go on?

As $\sqrt2$ is not a fraction, $a$ and $b$ are determined by the number $a + b\sqrt2$. Perhaps neither factorisation is finished, and one can split the factors further. There is a good instrument to find out. For $x = a + b\sqrt2$ let

$$N(x) = \lvert a^2 - 2b^2 \rvert .$$

This is a whole number, and [it respects products][^norm]: $N(xy) = N(x)N(y)$. All four factors above have $N = 7$.

[^norm]: Let $x' = a - b\sqrt2$. Then $xx' = a^2 - 2b^2$, and $(xy)' = x'y'$. So $xy(xy)' = xx' \cdot yy'$.

:::pause
Let $3 + \sqrt2 = xy$ with $x$ and $y$ among our numbers. What are $N(x)$ and $N(y)$? What does it mean for $x$ if $N(x) = 1$?
+++
$N(x)N(y) = 7$, so one of them is $1$, say $N(x) = 1$. Then $a^2 - 2b^2$ is $1$ or $-1$, so $(a + b\sqrt2)(a - b\sqrt2) = \pm1$. So $x$ has an inverse among our numbers. It is a [unit][^unit]. Conversely, if $xy = 1$, then $N(x)N(y) = 1$, and $N(x) = 1$.
:::

[^unit]: An element of a ring that has an inverse in this ring. Among the integers only $1$ and $-1$ are units.

So $3 + \sqrt2$ can be split only in the way in which every number can: a unit comes off, as in $5 = (-1)(-5)$. This does not count. The same holds for the other three factors. We are at the end in both cases, and still the factors look different.

## Divide one by the other

But are they different? Divide. For $5 + 3\sqrt2$ divided by $3 + \sqrt2$ one gets $\tfrac17(9 + 4\sqrt2)$, and this is not one of our numbers. So try the other factor.

:::pause
Compute $\dfrac{5 + 3\sqrt2}{3 - \sqrt2}$.
+++
Multiply above and below by $3 + \sqrt2$. This gives
$$\begin{aligned} \frac{(5 + 3\sqrt2)(3 + \sqrt2)}7 &= \frac{21 + 14\sqrt2}7 \\ &= 3 + 2\sqrt2 . \end{aligned}$$
This is one of our numbers, and it is a unit: $(3 + 2\sqrt2)(3 - 2\sqrt2) = 9 - 8 = 1$.
:::

With $e = 3 + 2\sqrt2$ we have $5 + 3\sqrt2 = (3 - \sqrt2)e$, and in the same way $5 - 3\sqrt2 = (3 + \sqrt2)e^{-1}$. The second factorisation is the first one, with the factors in the other order and with a unit moved from one to the other. This is no more than what happens in $6 = 2 \cdot 3 = (-3)(-2)$.

Since $e > 1$, the units $e, e^2, e^3, \dots$ are all different. And $7 = (3 + \sqrt2)e^n \cdot (3 - \sqrt2)e^{-n}$ for every integer $n$. [There are infinitely many ways to write the same factorisation][^hyper]. With positive integers one can agree to take the positive factors. Here it is less clear what to agree on. So we have to say what we mean by "the same".

[^hyper]: ![hyper]
  Each number $x = a + b\sqrt2$ is drawn at the point $(x, x')$, with $x' = a - b\sqrt2$. On the upper curve $xx' = 7$, and the four factors are marked. The outer two are $5 - 3\sqrt2$ and $5 + 3\sqrt2$, from left to right. The small circles are other numbers of the ring. On the lower curve $xx' = 1$, and there lie the units $e^{-1}$, $1$ and $e$, from left to right.

Take two factorisations of the same element, without units among the factors. Let us call them *the same* if the factors, each counted as often as it occurs, can be paired in such a way that the two elements of each pair differ by a unit: $b = ua$ with a unit $u$.

:::recall guess
So how many different factorisations of $7$ have you seen in the opening? Whether there are others is not said by this.
:::

::drills units

::live ring-factors/own-pair-of-numbers show=unit

## Each divides the other

There may be another way to say that two elements $a$ and $b$ of a ring are the same up to units. From now on let the ring be commutative. An element $a$ *divides* $b$, written $a \mid b$, if $b = ac$ for some $c$ in the ring. If $b = ua$ with a unit $u$, then $a$ divides $b$, and $b$ divides $a = u^{-1}b$.

:::atom ring.factors.associates | Associates
Two elements $a$ and $b$ of a commutative ring are **associates** if each divides the other, $a \mid b$ and $b \mid a$.
:::

Is this the same as to differ by a unit? Let $b = sa$ and $a = tb$. Then $b = stb$. Cancel $b$, and $st = 1$. So $s$ is a unit.

:::pause
Which properties of the ring and of $b$ were used when we cancelled? What if $b = 0$?
+++
From $b = stb$ we get $(1 - st)b = 0$. We may conclude $1 - st = 0$ if $b$ is not $0$ and the ring has [no zero divisors][^domain]. As the product is commutative, $ts = 1$ as well. If $b = 0$, then also $a = tb = 0$, and $b = 1 \cdot a$.
:::

[^domain]: Commutative rings of this kind are called *integral domains*: they are commutative, with $1 \ne 0$, and $xy = 0$ only if $x = 0$ or $y = 0$. Our numbers $a + b\sqrt2$ are one, since they are real numbers. [More on cancelling](/read/dev.ring.cancel.square-roots.more-than-two).

:::atom ring.factors.domain-strong | In a domain associates differ by a unit
Let $R$ be an integral domain. If $a \mid b$ and $b \mid a$, then $b = ua$ with a unit $u$.
:::

With zero divisors this can fail. For that we need two elements that divide each other, and so that no unit leads from one to the other. Take the continuous real functions on the interval from $0$ to $3$, added and multiplied point by point. [Draw two functions][^thirds] $f$ and $g$ which are equal on the first third, are both $0$ on the middle third, and are opposite on the last third, so that $g = -f$ there. Neither of them is $0$ on the whole first third, or on the whole last one.

[^thirds]: ![thirds]
  Above $f$, below $g$.

:::pause
Find a continuous function $c$ with $g = cf$. What must $c$ be where $f$ is not $0$?
+++
$c$ has to be $1$ where $f$ is not $0$ on the first third, and $-1$ where $f$ is not $0$ on the last third. Inside the middle third $c$ only has to be continuous, because $f = g = 0$ there. So let it go down from $1$ to $-1$, and let it be $1$ on the whole first third and $-1$ on the whole last one. Then $c^2 = 1$ wherever $f$ is not $0$, so also $f = cg$, and the two functions divide each other.

But a continuous function that takes the values $1$ and $-1$ has a zero in between. A unit of this ring has no zeros, since $c(t)d(t) = 1$ for some $d$. So no unit leads from $f$ to $g$.
:::

## Forget the elements

In an integral domain it is troublesome to write "up to units" again and again. One can get rid of it. Instead of the element $a$ look at the set $(a)$ of all its multiples. This is the [ideal][^ideal] generated by $a$. For example $(2) = (-2)$ among the integers, and $(5 + 3\sqrt2) = (3 - \sqrt2)$ among our numbers.

[^ideal]: An *ideal* of a commutative ring is a subset that contains $0$ and with $x$ and $y$ also $x + y$ and every multiple $rx$. Those that consist of the multiples of one element are called *principal*. [What can one element generate?](/read/dev.mod.first.cyclic.one-element)

:::atom ring.ideals.divides | To divide is to contain
Let $a$ and $b$ be elements of a commutative ring. Then $a \mid b$ if and only if $(b) \subseteq (a)$. So $a$ and $b$ are associates if and only if $(a) = (b)$.
:::

If $a$ divides $b$, then every multiple of $b$ is one of $a$. And if $(b)$ lies in $(a)$, then $b$ itself is a multiple of $a$.

:::pause
Among the integers $3$ divides $12$. Which of the ideals $(3)$ and $(12)$ is larger? Which elements have the largest ideal of all?
+++
$(3)$ is larger: every multiple of $12$ is one of $3$, but $3$ is not a multiple of $12$. The divisor has the larger ideal. The ideal $(a)$ is the whole ring exactly if $1$ is a multiple of $a$, so if $a$ is a unit.
:::

This turns things around, and one has to get used to it: *what divides, contains*. In an integral domain a divisor of $b$ that is not a unit times $b$ shows itself by a strictly larger ideal.

::live ring-factors/own-pair-of-numbers show=ideals

:::atom ring.factors.proper | Strictly larger ideals
Let $a$ divide $b$ in an integral domain. Then $a$ and $b$ do not differ by a unit if and only if $(b)$ lies in $(a)$ and is not equal to $(a)$.
:::

In the language of ideals all the factorisations of $7$ that we have seen become one. Their factors have the ideals $(3 + \sqrt2)$ and $(3 - \sqrt2)$, and no unit can be seen any more.

::drills ideals

:::write whole-proof proof | From equal ideals to a unit, from memory
Let $a$ and $b$ be elements of an integral domain with $(a) = (b)$. Prove that $b = ua$ with a unit $u$. Then say at which step the proof fails for the continuous functions on an interval.
+++ hint
Write each of the two elements as a multiple of the other.
+++
As $b$ lies in $(b) = (a)$, we have $b = sa$ for some $s$. In the same way $a = tb$ for some $t$.

If $b = 0$, then $a = t \cdot 0 = 0$, and $b = 1 \cdot a$.

If $b \ne 0$, then $b = sa = stb$, so $b(1 - st) = 0$. As there are no zero divisors, $1 - st = 0$. So $st = 1$, and $s$ is a unit with $b = sa$.

For continuous functions the step from $b(1 - st) = 0$ to $1 - st = 0$ fails. The product of two functions can be $0$ although neither is $0$: it is enough that at each point one of them vanishes. If $b$ vanishes on an interval, $st$ need not be $1$ inside it.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two factorisations count as the same if they differ only by the order of the factors and by units.
- Before you call two factorisations different, ask whether their factors can be paired so that each is a unit times its partner. Among numbers one can divide one factor by the other, if it is not $0$, and see whether the quotient is a unit of the ring.
- In an integral domain elements that divide each other differ by a unit. This is a statement about cancelling, and with zero divisors it can fail.
- $a$ divides $b$ exactly if $(a)$ contains $(b)$. So two elements of an integral domain have the same ideal exactly if they differ by a unit.
:::

## Problems

:::write all-units proof | All units
We look for all units $x = a + b\sqrt2$ with integers $a$ and $b$. Let $x' = a - b\sqrt2$. Show that there is none with $1 < x < 1 + \sqrt2$. Deduce that every unit is $\pm(1 + \sqrt2)^n$ with an integer $n$. Where do the points $(x, x')$ of these units lie in the plane?
+++ hint
If $x$ is a unit, then $x' = a - b\sqrt2$ is $\pm\tfrac1x$. Between which numbers does $x + x'$ lie?
+++ hint
For the second part divide a unit $x > 0$ by the greatest power of $1 + \sqrt2$ that is not greater than $x$.
+++
If $x$ is a unit with inverse $y$, then $N(x)N(y) = 1$, so $xx' = \pm1$. Let $1 < x < 1 + \sqrt2$. Then $x' = \pm\tfrac1x$ lies between $-1$ and $1$. So $2a = x + x'$ lies between $0$ and $2 + \sqrt2 < 4$, and $a = 1$. Then $x = 1 + b\sqrt2$ with $0 < b\sqrt2 < \sqrt2$, and there is no such integer $b$.

The number $w = 1 + \sqrt2$ is a unit, because $(1 + \sqrt2)(\sqrt2 - 1) = 1$. Let $x$ be a unit. Replacing $x$ by $-x$ if necessary, let $x > 0$. As $w > 1$, its powers become as large as one likes, and $w^{-n}$ as small. So there is an integer $n$ with $w^n \le x < w^{n + 1}$. Then $xw^{-n}$ is a unit with $1 \le xw^{-n} < w$. By the first part it is $1$, and $x = w^n$.

The units with $xx' = 1$ lie on the hyperbola through $(1, 1)$ and $(-1, -1)$, and those with $xx' = -1$ on the hyperbola through $(1, -1)$ and $(-1, 1)$. Since $ww' = -1$, the units $w^n$ and $-w^n$ lie on the first one for even $n$ and on the second one for odd $n$. The number $e$ of the text is $w^2$.
:::

:::write thin-zeros proof | When the zeros fill no interval
Let $f$ and $g$ be continuous real functions on the interval from $0$ to $1$ that divide each other in the ring of such functions. Suppose that no interval of positive length consists of zeros of $f$. Show that $g = uf$ with a unit $u$, although the ring has many zero divisors.
+++ hint
Let $g = sf$ and $f = tg$. Where is $st = 1$?
+++
Let $g = sf$ and $f = tg$. Then $f = tsf$, so $s(x)t(x) = 1$ at every point $x$ with $f(x) \ne 0$. Let $x$ be a zero of $f$. By assumption, every interval around $x$ contains points where $f$ is not zero. So there is a sequence of points $x_n$ with the limit $x$ and $s(x_n)t(x_n) = 1$. As $s$ and $t$ are continuous, $s(x)t(x) = 1$ too. So $st = 1$, and $s$ is a unit with $g = sf$.
:::
