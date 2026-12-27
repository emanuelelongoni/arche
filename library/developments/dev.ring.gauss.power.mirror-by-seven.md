---
id: dev.ring.gauss.power.mirror-by-seven
title: What does the $p$-th power do to a Gaussian integer?
status: draft
commission: the reading "what-does-the-p-th-power-know" of the inquiry "gaussian" in docs/proposals/levels/designs/gaussian.yaml (issue 1632)
mathematics: dev.ring.gauss.power.mirror-by-seven/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Multiply $2 + i$ by itself until you have seven factors. The result is $-278 - 29i$. This does not look like much. But keep only [remainders modulo $7$][^modulo]. Then $-278$ becomes $2$, because $-280$ is a multiple of $7$, and $-29$ becomes $-1$. So

[^modulo]: Two Gaussian integers are equal modulo $7$ if $7$ divides their difference, that is, if the real parts agree modulo $7$ and the imaginary parts too.

$$(2 + i)^7 = 2 - i \quad \text{modulo } 7 .$$

This is the mirror image of $2 + i$.

:::write guess line
Try another number, for example $(1 + 3i)^7$ modulo $7$. Is it the mirror image again? And what is $(2 + i)^5$ modulo $5$? Calculate one of them, and guess the rule.
:::

A power is made by multiplying. How can it know what lies above the real axis and what lies below?

## Fermat does not reach $i$

For whole numbers we know what the $p$-th power does if $p$ is a prime number. It does nothing: [$c^p = c$ modulo $p$][^fermat]. This is Fermat's little theorem. One of its proofs goes like this. Modulo $p$ the power of a sum is easy,

$$(z + w)^p = z^p + w^p ,$$

because [all the mixed terms are multiples of $p$][^mixed]. So from $c^p = c$ follows $(c + 1)^p = c^p + 1 = c + 1$. One begins with $0^p = 0$ and adds $1$ again and again.

[^fermat]: Here $c = 0$ is allowed. [When does a power return to 1?](/read/dev.grp.cosets.fermat-euler.what-powers-do)

[^mixed]: The coefficients $\binom pk$ with $0 < k < p$ are divisible by $p$. This holds in every commutative ring in which $p = 0$. [When is the power of a sum the sum of the powers?](/read/dev.ring.cancel.power-additive.a-lost-mark)

:::pause
The rule for sums holds for Gaussian integers modulo $p$ too. So does the proof show that $z^p = z$ for all of them? But $(2 + i)^7$ was not $2 + i$.
+++
The step from $z$ to $z + 1$ is right for Gaussian integers. But if one begins with $0$ and adds $1$ again and again, one gets $1, 2, 3, \dots$ and never $i$. The proof does not speak about $i$.
:::

What do we know, then? The rule for sums gives

$$(x + yi)^p = x^p + y^p\,i^p = x + y\,i^p .$$

The ordinary numbers $x$ and $y$ do not change. *Everything depends on $i^p$.* And this is easy, since the powers of $i$ are $i, -1, -i, 1$ and then the same again.

:::atom ring.gauss.power | The $p$-th power
Let $p$ be an odd prime number and $z$ a Gaussian integer, with the mirror image $\bar z$ and the norm $N(z) = z\bar z$. Modulo $p$ the following holds.

If $p \equiv 1 \pmod 4$, then $z^p = z$.

If $p \equiv 3 \pmod 4$, then $z^p = \bar z$, and so $z^{p+1} = N(z)$.
:::

:::recall guess
$(1 + 3i)^7 = 1 - 3i$ modulo $7$, and $(2 + i)^5 = 2 + i$ modulo $5$.
:::

So a [reflection of the plane][^mirror] is, modulo $7$, a power. If one makes the power twice, one has reflected twice. So $z^{49} = z$ modulo $7$ for every Gaussian integer $z$.

[^mirror]: ![mirror]
  Above the numbers $x + yi$ modulo $7$, with $x$ and $y$ from $-3$ to $3$. The arrows go from $z$ to $z^7$ and back. The points on the axis stay. Below the same for the fifth power modulo $5$. Everything stays.

:::pause
Calculate $(3 + 2i)^{100}$ modulo $7$. One line is enough.
+++
$z^8 = N(z) = 13 = -1$. As $100 = 12 \cdot 8 + 4$, we get $z^{100} = (-1)^{12}\,z^4 = z^4$. Now $z^2 = 5 + 12i = 5 + 5i$ and $z^4 = 25 \cdot (1 + i)^2 = 50i = i$.
:::

For $p \equiv 1 \pmod 4$ it is even easier. If $z$ has an inverse modulo $p$, one may cancel it in $z^p = z$, and $z^{p-1} = 1$.

::drills powers

::live ring-gauss/own-power

## One power, calculated twice

Among the Gaussian integers there is one with a square that is nearly an ordinary number: $(1 + i)^2 = 2i$. Take its seventh power. One way to calculate it is

$$\begin{aligned} (1 + i)^7 &= (1 + i)\,(2i)^3 = 2^3 \cdot (-i)(1 + i) \\ &= 2^3 \cdot (1 - i) . \end{aligned}$$

The other way is the theorem: modulo $7$ it is the mirror image, $1 - i$. So $2^3 \cdot (1 - i) = 1 - i$ modulo $7$. Hence $2^3 = 1$ modulo $7$. This is of course true, $8 = 7 + 1$. But notice what has happened. *We have found the power of $2$ without calculating it.*

:::pause
Do the same with $p = 5$. What does one learn about $2^2$ modulo $5$?
+++
$(1 + i)^5 = (1 + i)(2i)^2 = -2^2 \cdot (1 + i)$. By the theorem this is $1 + i$ modulo $5$. So $2^2 = -1$ modulo $5$.
:::

The powers $2^3$ modulo $7$ and $2^2$ modulo $5$ are not just any powers. The exponent is $\frac{p-1}2$, and [this power tells whether $2$ is a square][^euler] modulo $p$. It is $1$ for squares and $-1$ for all other numbers that $p$ does not divide. So $2$ is a square modulo $7$, and indeed $3^2 = 9 = 2$. Modulo $5$ it is no square.

[^euler]: Euler's criterion. The squares other than $0$ are roots of $X^{(p-1)/2} - 1$, and there are already as many of them as this polynomial can have. [Which primes stay prime?](/read/dev.ring.gauss.worlds.three-tables)

Now for every odd prime number $p$. Put $h = \frac{p-1}2$. The first way gives

$$(1 + i)^p = (1 + i)\,(2i)^h = 2^h\,i^h\,(1 + i) .$$

:::pause
By the theorem this is $1 + i$ or $1 - i = -i\,(1 + i)$ modulo $p$. Why may one cancel the factor $1 + i$? Modulo $2$ one may not, because there $(1 + i)^2 = 0$.
+++
Because $(1 + i)(1 - i) = 2$, and $2$ has an inverse modulo the odd number $p$. So $1 + i$ has an inverse too.
:::

If $p \equiv 1 \pmod 4$, this leaves $2^h\,i^h = 1$. Here $h$ is even, so $i^h = (-1)^{h/2}$ is $1$ or $-1$, and $2^h$ is the same sign. It is $1$ exactly if $4$ divides $h$, that is, if $p \equiv 1 \pmod 8$.

If $p \equiv 3 \pmod 4$, it leaves $2^h\,i^h = -i$, so $2^h\,i^{h+1} = 1$. Here $h + 1 = \frac{p+1}2$ is even, and $2^h = 1$ exactly if $4$ divides $h + 1$, that is, if $p \equiv 7 \pmod 8$.

:::atom nt.reciprocity.two | When $2$ is a square
Let $p$ be an odd prime number. Then $2$ is a square modulo $p$ exactly if $p$ leaves the remainder $1$ or $7$ on division by $8$.
:::

What had to be known about $p$ was only on which side the powers of $i$ stop. [Why does $8$ appear][^eight], when only $4$ had to do with $i$? Because $1 + i$ stands at an eighth of a turn.

[^eight]: ![eighth]
  The angle of $1 + i$ is half the angle of $i$. The square of $1 + i$ is $2i$, and so $1 + i$ is a square root of $i$ up to the factor $\sqrt2$.

::drills two

:::write whole-proof proof | When is 2 a square, from memory
Let $p$ be a prime number with $p \equiv 3 \pmod 8$. Show that $2$ is not a square modulo $p$. You may use that $(x + yi)^p \equiv x - yi$ modulo $p$, since $p \equiv 3 \pmod 4$.
+++ hint
If $2 \equiv b^2$, what is $2^{(p-1)/2}$ modulo $p$?
+++ hint
Calculate $(1 + i)^p$ in two ways.
+++
Put $h = \frac{p-1}2$. We have $p = 8k + 3$, so $h = 4k + 1$ and $i^h = i$. We calculate modulo $p$. On the one hand

$$(1 + i)^p = (1 + i)(2i)^h = 2^h\,i\,(1 + i) .$$

On the other hand $(1 + i)^p = 1 - i = -i(1 + i)$. As $(1 + i)(1 - i) = 2$ has an inverse modulo $p$, so has $1 + i$, and we may cancel it. So $2^h\,i = -i$, and $2^h = -1$.

If $2$ were equal to $b^2$, then $p$ would not divide $b$, and $2^h = b^{p-1} = 1$ by Fermat's theorem. But $1$ and $-1$ are different modulo the odd number $p$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Modulo $p$ the $p$-th power respects sums and products. So it is known as soon as one knows what it does to $i$.
- Modulo a prime number $p \equiv 3 \pmod 4$ the mirror image is a power. So the norm is a power too, $z^{p+1}$.
- A proof by adding $1$ again and again reaches only the ordinary numbers.
- To learn something about a number, build it into a power that can be calculated in two ways.
:::

## Problems

::problem x.ring.gauss.count-by-power
