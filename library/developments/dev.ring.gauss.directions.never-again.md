---
id: dev.ring.gauss.directions.never-again
title: If one turns again and again by the angle of $a+bi$, does one ever look in the first direction again?
status: draft
commission: the reading "which-angles-never-close" of the inquiry "gaussian" in docs/proposals/levels/designs/gaussian.yaml (issue 1632)
mathematics: dev.ring.gauss.directions.never-again/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Go one step forward and one step to the left, [as seen from where you look][^step]. Then look in the direction in which you have gone. Do this again, and again. Each time you turn by $45°$, so after eight times you look as at the beginning.

Now go *two* steps forward and one to the left, and then look where you have gone. How many times must you do this until you look in the first direction again?

[^step]: ![step]
  Two steps forward and one to the left, three times. The thin lines are the steps. After each time one looks along the last arrow. The long line is the first direction.

:::write guess line
Guess a number, or guess that it never happens. If you like, take a pocket calculator. One turns each time by $26.565\ldots$ degrees.
:::

After $14$ times one has turned by a little more than one full turn, about $12°$ too much. After $27$ times it is almost two full turns, and less than $3°$ are missing. After $40$ times it is almost three turns, but more than $17°$ are missing. Will it be exact at some time?

:::pause
Can a calculator that shows ten digits decide this?
+++
No. Suppose that it shows after some time a multiple of $360°$ with ten correct digits. The eleventh digit may still be wrong. And if it shows no such multiple for the first million turns, it may come later. A calculator shows some digits, and the question is about all of them.
:::

## An exact question

So we need a question without decimals. Call the first direction the positive real axis. Two steps forward and one to the left is then the complex number $2 + i$. If two complex numbers are multiplied, [their angles are added][^angles]. So after $n$ times we look in the direction of $(2 + i)^n$. We look as at the beginning exactly if this number is real and positive.

[^angles]: ![angles]
  Multiplication by $2 + i$ turns the plane by the angle of $2 + i$ and stretches it. So $(2 + i)^2 = 3 + 4i$ has twice the angle.

These powers are numbers $a + bi$ with whole $a$ and $b$, *Gaussian integers*, and we can calculate them exactly:

$$\begin{aligned} (2 + i)^2 &= 3 + 4i \\ (2 + i)^3 &= 2 + 11i \\ (2 + i)^4 &= -7 + 24i \\ (2 + i)^5 &= -38 + 41i \end{aligned}$$

We ask whether the imaginary part is ever $0$.

:::pause
Look at the imaginary parts $1, 4, 11, 24, 41$, and take their remainders on division by $5$. What do you see? Can you prove it?
+++
They are $1, 4, 1, 4, 1$. If one keeps only remainders modulo $5$, the powers themselves alternate between $2 + i$ and $3 + 4i$. The reason is that

$$(2 + i)^3 = 2 + 11i = (2 + i) + 10i .$$

So modulo $5$ the third power is the first again, the fourth is the second, and so on.
:::

So the imaginary part leaves the remainder $1$ or $4$, for ever. It is never $0$, and [we never look in the first direction again][^cosine], nor in the opposite one. *A million decimals would not have shown it. A remainder on division by $5$ does.* Let us say that an angle *closes* if some number of turns by it, at least one, leads back to the first direction. So the angle of $2 + i$ does not close.

[^cosine]: Here is another way. Suppose that the angle closes. Then so does the doubled angle, whose cosine is $\frac35$. But twice the cosine of an angle that closes is a sum of two roots of $x^n - 1$, and if such a sum is rational, it is a whole number. $\frac65$ is not. The reason is in [Which numbers deserve to be called whole?](/read/dev.nt.whole.powers.which-numbers-are-whole) This settles one angle at a time. What follows is about several angles at once.

:::pause yes
Does one at least come as near to the first direction as one likes?
+++
Yes. Divide the full turn into $N$ equal parts. Among the directions after $0, 1, \dots, N$ times there are two in the same part, say after $k$ and after $l$ times, with $k < l$. Then $l - k$ times turn by a full number of turns, up to an error of less than one part. And $N$ can be as large as one likes.
:::

::drills close

## Two angles at once

The same can be done for $3 + i$. Its angle is $18.434\ldots$ degrees, and it does not close either. But take both together. The angle of $2 + i$ and the angle of $3 + i$ are [$45°$ together][^euler], and not only nearly:

$$(2 + i)(3 + i) = 5 + 5i .$$

[^euler]: ![euler]
  Below the angle of $2 + i$, and on top of it the angle of $3 + i$. This was known to Euler in the form $\arctan \frac12 + \arctan \frac13 = \frac\pi4$.

So two angles, neither of which ever closes, can have something to do with each other. What about $2 + i$ and $3 + 2i$? Are there a number of turns by the one and a number of turns by the other, not both $0$, that lead back together?

One can again try with remainders. But now there are two exponents, and with a third angle there would be three. We should understand why $2 + i$ and $3 + i$ are related. [Factor them][^primes] as Gaussian integers. $2 + i$ is prime, and

$$3 + i = (1 + i)(2 - i) .$$

There is $2 - i$, the mirror image of $2 + i$ in the real axis, and its angle is the same with the other sign. *In both numbers a factor of $5 = (2 + i)(2 - i)$ is at work.*

[^primes]: Every Gaussian integer other than $0$ is a product of Gaussian primes and one of the units $1, i, -1, -i$. The factorisation is unique up to order and units. Up to units the primes are $1 + i$, the prime numbers with the remainder $3$ modulo $4$, and for each prime number $p = x^2 + y^2$ with the remainder $1$ the two numbers $x + yi$ and $x - yi$. [What becomes of a prime number when i is admitted?](/read/dev.nt.whole.gaussian-table.when-i-is-admitted)

:::pause
Suppose that $(2 + i)^m(3 + 2i)^n$ is a real number, with $m, n \ge 0$ and not both $0$. A real number is its own mirror image. Write this down, and look at the prime factors on both sides.
+++
The mirror image of a product is the product of the mirror images. So

$$(2 + i)^m(3 + 2i)^n = (2 - i)^m(3 - 2i)^n .$$

If $m \ge 1$, the prime $2 + i$ divides the left side. So it must be associated to one of the primes on the right, that is, equal to it up to a unit. But it is not associated to $3 - 2i$, which has another norm. (The norm of $a + bi$ is $a^2 + b^2$. Norms are multiplied when numbers are, and units have the norm $1$.) And it is not associated to $2 - i$, since the numbers associated to $2 - i$ are $2 - i$, $1 + 2i$, $-2 + i$ and $-1 - 2i$. If $m = 0$, then $n \ge 1$, and the same works with $3 + 2i$. So the product is never real, and turns by the two angles to the same side never lead back together.
:::

The trick is the mirror. It turns the question whether a product is real into an equation between two products, and there factors can decide. It does not matter how many primes there are, as long as none of them occurs together with its mirror image, and $1 + i$ does not occur.

## An angle for each prime

Now we can say what all directions of grid points, that is, of Gaussian integers, look like. Two numbers other than $0$ have the same *direction* if one is a positive real number times the other. Directions can be multiplied, and then the angles are added.

What does a prime factor do to the direction?

- A prime number like $3$ or $7$, with the remainder $3$ modulo $4$, stays prime. It is positive, so it does nothing.
- Multiplication by $i$ is a quarter of a turn, and every unit is a power of $i$. And $1 + i$ gives an eighth. As $(1 + i)^2 = 2i$, the units have the directions of powers of $1 + i$, so [there are eight directions][^rays] here in all.
- For a prime number $p$ with the remainder $1$ modulo $4$ we choose one of its two factors and call it $\pi_p$. Let $\pi_5 = 2 + i$, $\pi_{13} = 3 + 2i$, $\pi_{17} = 4 + i$, and for the others any choice will do. The other factor is the mirror image $\overline{\pi_p}$. It has the same angle with the other sign, since $\pi_p \overline{\pi_p} = p$ is positive. So it has the direction of $\pi_p^{-1}$.

:::aloud
$\pi_p$ | pi sub p
$\overline{\pi_p}$ | pi sub p, bar
:::

[^rays]: ![rays]
  On the left the directions of the powers of $1 + i$. On the right those of the first forty powers of $2 + i$. No two of these are equal.

So each direction of a grid point is a power of $1 + i$ times powers of the $\pi_p$, where negative exponents are allowed. For example, $3 + i$ has the direction of $(1 + i)\,\pi_5^{-1}$. The surprise is that there is only one way to write it.

:::atom ring.gauss.directions | The directions of the grid points
Every Gaussian integer other than $0$ has the direction of

$$(1 + i)^e \, \pi_5^{\,n_5} \, \pi_{13}^{\,n_{13}} \, \pi_{17}^{\,n_{17}} \cdots$$

with exactly one $e$ from $0$ to $7$ and exactly one choice of integers $n_p$, one for each prime number $p$ with the remainder $1$ modulo $4$, all but finitely many of them $0$.
:::

[Suppose that two such products have the same direction][^group]. Divide the one with the larger exponent of $1 + i$ by the other. Then we have a product of this kind, with $e$ from $0$ to $7$, that has the direction of $1$. We must show that $e$ and all $n_p$ are $0$. Replace each $\pi_p^{-1}$ by $\overline{\pi_p}$, which has the same direction. We get a Gaussian integer $(1 + i)^e w$ that is real and positive, where $w$ is a product of Gaussian primes, and *for each $p$ only one of the two factors $\pi_p$ and $\overline{\pi_p}$ occurs in $w$*.

[^group]: In the language of groups: the directions form an abelian group. It is the product of a cyclic group of order $8$ and a *free abelian group*, one in which the $\pi_p$ satisfy no relation at all.

The factor $1 + i$ is a nuisance, but $(1 + i)^4 = -4$ is real. So we take the fourth power, and find that $w^4$ is real.

:::pause
Finish the proof. Suppose that a prime $\rho$ occurs in $w$, and use the mirror.
+++
We have $w^4 = \overline{w}^4$. So $\rho$ divides $\overline{w}^4$, and it is associated to the mirror image $\overline\sigma$ of some prime $\sigma$ that occurs in $w$. Then $\rho$ and $\sigma$ have the same norm $p$. But only one of the two factors of $p$ occurs in $w$. So $\sigma = \rho$, and $\rho$ is associated to its own mirror image. This is not so for the factors of $p$: for $\rho = x + yi$ it would mean $x = 0$, $y = 0$ or $x = \pm y$, and $x^2 + y^2$ would not be an odd prime number.

So no prime occurs in $w$, and all $n_p$ are $0$. Then $(1 + i)^e$ is positive, and $e$ is divisible by $8$. As $e$ is one of $0, \dots, 7$, it is $0$.
:::

So each prime number has said what it can say about directions. [The number $3$ says nothing. The number $2$ gives an eighth of a turn. The number $5$ gives an angle that never closes, and so does $13$, and no combination of the two closes either.][^table]

[^table]: *Three kinds of prime numbers, three effects.* They are those that stay prime, the number $2$ with its two associated factors, and those with two factors that are not associated.

And the first question can be answered for the angle of every grid point other than $0$. The $n$-th power of a direction has the exponents $n \cdot n_p$. It is the first direction for some $n \ge 1$ only if all $n_p$ are $0$. Then it is one of the eight directions of the powers of $1 + i$, and these come back after at most eight turns.

*If one turns again and again by the angle of $a + bi$, one looks in the first direction again exactly if $a + bi$ lies on an axis or on a diagonal.*

:::recall guess
It never happens. And now the same is known for three steps forward and two to the left, or for $1000$ steps and one.
:::

::drills exponents

::live ring-turns/own-turns

::live ring-turns/own-both

## Triangles that can be multiplied

The triangle with the sides $3, 4, 5$ has a right angle, since $3^2 + 4^2 = 5^2$. In the plane it is the number $3 + 4i$, at the distance $5$ from $0$. Such numbers, whose distance from $0$ is a whole number, can be multiplied, for distances are multiplied. So

$$(3 + 4i)(5 + 12i) = -33 + 56i$$

gives $33^2 + 56^2 = 65^2$. And $3 + 4i$ taken twice gives $-7 + 24i$, the triangle $7, 24, 25$.

:::pause
Sometimes the product of two triangles is no triangle. Find an example with $3 + 4i$.
+++
$(3 + 4i)(4 + 3i) = 25i$. The two angles add up to a right angle, because they are the two smaller angles of one triangle.
:::

Which directions belong to numbers with a whole or rational distance from $0$? $3 + 4i$ is $(2 + i)^2$. In general write $w = t(1 + i)^e\pi_5^{n_5}\pi_{13}^{n_{13}}\cdots$ with a positive rational number $t$. Then

$$|w|^2 = t^2 \cdot 2^e \cdot 5^{n_5} \cdot 13^{n_{13}} \cdots .$$

This is the square of a rational number exactly if all exponents are even. So these directions, too, are built in one way only, from a quarter of a turn and one triangle for each prime number with the remainder $1$. For $5$ it is $3, 4, 5$, for $13$ it is $5, 12, 13$, and for $17$ it is $8, 15, 17$.

:::atom ring.gauss.rational-points | Points with rational coordinates on the circle
Let $C$ be the set of the complex numbers $u + vi$ with rational $u$ and $v$ and $u^2 + v^2 = 1$. Products of elements of $C$ are in $C$. Every element of $C$ can be written in exactly one way as

$$i^k \left(\frac{\pi_5}{\overline{\pi_5}}\right)^{m_5} \left(\frac{\pi_{13}}{\overline{\pi_{13}}}\right)^{m_{13}} \cdots$$

with $k$ from $0$ to $3$ and integers $m_p$, all but finitely many of them $0$.
:::

This follows from what we have seen. An element of $C$ is known from its direction, since its distance from $0$ is $1$. All exponents of this direction are even. And $(1 + i)^2$ has the direction of $i$, and $\pi_p^2$ that of $\frac{\pi_p}{\overline{\pi_p}}$. For example $\frac{2 + i}{2 - i} = \frac{(2 + i)^2}5 = \frac{3 + 4i}5$.

::drills triangles

:::write whole-proof proof | Two angles, from memory
Let $m$ and $n$ be integers, not both $0$. Show that $m$ turns by the angle of $2 + i$ and $n$ turns by the angle of $3 + 2i$ never lead back to the first direction. A negative number of turns goes the other way round. You may use that factorisation into Gaussian primes is unique, and that $2 + i$, $2 - i$, $3 + 2i$ and $3 - 2i$ are Gaussian primes no two of which are associated.
+++ hint
Which number has the angle of $2 + i$ with the other sign?
+++ hint
A real number is equal to its mirror image.
+++
Let $\rho = 2 + i$ if $m \ge 0$ and $\rho = 2 - i$ if $m < 0$. In the same way let $\sigma$ be $3 + 2i$ or $3 - 2i$, according to the sign of $n$. The mirror image of a number has the same angle with the other sign. So after all the turns we look in the direction of $w = \rho^{|m|}\sigma^{|n|}$.

Suppose that this is the first direction. Then $w$ is real, so $\rho^{|m|}\sigma^{|n|} = \overline\rho^{\,|m|}\,\overline\sigma^{\,|n|}$. If $m \ne 0$, then $\rho$ divides the right side. By unique factorisation it is associated to $\overline\rho$ or to $\overline\sigma$. But no two of the four primes are associated, and $\rho$ is different from both. If $m = 0$, then $n \ne 0$, and the same argument works with $\sigma$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Decimals can make one suspect that something is never exact, but not prove it. Look for an exact form of the question.
- That a whole number is never $0$ can sometimes be seen from its remainders.
- To show that a product is not real, compare it with its mirror image, and look at the prime factors on both sides.
- When two things turn out to be related, factor them. The angles of $2 + i$ and $3 + i$ are related because the same prime number is behind both.
- Unique factorisation says more than that one can factor. It says that different prime numbers are independent of each other, and here this became a statement about angles.
:::

## Problems

::problem x.ring.gauss.arctangents

:::write polygons proof | Regular polygons on squared paper
A regular polygon with $n \ge 3$ corners has all its corners at crossings of squared paper, that is, at points with whole coordinates. Show that it is a square.
+++ hint
Look at two sides that follow one another as Gaussian integers $u$ and $v$. What is the angle from $u$ to $v$?
+++ hint
$v\overline u$ is a Gaussian integer too. What is its angle? For $n = 8$ look at $\frac vu$ more closely.
+++
Go round the polygon counterclockwise, and let $u$ and $v$ be the differences of neighbouring corners for two sides that follow one another. They are Gaussian integers of the same length. From $u$ to $v$ one turns to the left by $\frac{360°}n$.

The number $v\overline u = \frac vu \cdot |u|^2$ is a Gaussian integer with the angle $\frac{360°}n$. After $n$ turns by this angle one looks in the first direction again. So $v\overline u$ lies on an axis or on a diagonal, and $\frac{360°}n$ is a multiple of $45°$. For $n \ge 3$ this leaves $n = 4$ and $n = 8$.

For $n = 8$ the number $\frac vu$ would have the absolute value $1$ and the angle $45°$. So it would be $\frac{1 + i}{\sqrt2}$. But $\frac vu = \frac{v\overline u}{|u|^2}$ has rational coordinates, and $\frac1{\sqrt2}$ is not rational. So $n = 4$. In particular no triangle with three equal sides can be drawn with its corners on the crossings.
:::
