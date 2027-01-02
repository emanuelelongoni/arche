---
id: dev.nt.squares.three.a-line-through-a-sphere
title: Which numbers need a fourth square?
status: draft
commission: the reading "what-about-three" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.three.a-line-through-a-sphere/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Sums of two squares can be multiplied, and sums of four squares too. So for four squares it was enough to look at the primes. (For two squares one needs a little more, because there are primes that fail, and still $9 = 3^2 + 0^2$ is such a sum.) With three squares one cannot multiply: $3 = 1 + 1 + 1$ and $5 = 4 + 1 + 0$ are sums of three squares, and $15$ is not. The first numbers that fail are

$$7,\ 15,\ 23,\ 28,\ 31,\ 39,\ 47,\ 55,\ 60 .$$

:::write guess line
Which numbers are these? Look for a rule. Think of remainders, and explain $28$ and $60$ too.
:::

## What one sees modulo eight

The squares modulo $8$ are $0, 1, 4$ only.

:::pause
Which remainders can a sum of three squares have modulo $8$? And if the sum is divisible by $4$, what can you say about the three numbers?
+++
From $0, 1, 4$ one gets $0, 1, 2, 3, 4, 5, 6$, but never $7$: for an odd sum one needs one or three odd squares, and with one of them the sum is $1$ or $5$, and with three it is $3$.

If the sum is divisible by $4$, then none of the three numbers is odd, because odd squares are $1$ modulo $4$ and there are at most three of them.
:::

So $8b + 7$ is never a sum of three squares. And if $4n = x^2 + y^2 + z^2$, then $x, y, z$ are even, and $n = \left(\frac x2\right)^2 + \left(\frac y2\right)^2 + \left(\frac z2\right)^2$. So with $n$ also $4n$ fails. This explains $28 = 4 \cdot 7$ and $60 = 4 \cdot 15$.

:::atom nt.squares.not-three | Numbers that are not sums of three squares
For integers $a, b \ge 0$ the number $4^a(8b + 7)$ is not a sum of three squares of integers.
:::

Does every other positive integer succeed? The tables say so. But how can one prove it? We cannot take sums for the primes and multiply them, since there is no rule for products. Not even with fractions: such a rule with fractional coefficients would write $15 = 3 \cdot 5$ as a sum of three squares of fractions, and we shall see that this is impossible. [Real coefficients do not help either][^odd].

[^odd]: We mean a rule like that for two or four squares: each new number is a sum of products of an old number from the first sum and one from the second, with fixed real numbers before them. Such a rule is called *bilinear*. [For an odd number of squares from $3$ on there is none](/atom/nt.counting-squares.no-odd-rule).

::drills eight

## A line through a circle

Here is a riddle: $3 = \left(\frac53\right)^2 + \left(\frac13\right)^2 + \left(\frac13\right)^2$. Think of the sphere $x^2 + y^2 + z^2 = 3$. Near our point $\left(\frac53, \frac13, \frac13\right)$ there is the point $(2, 0, 0)$ with integer coordinates. Draw the line through both. It meets the sphere a second time, at $(1, 1, 1)$. Is this an accident?

We try it in the plane, with the circle $x^2 + y^2 = 5$ and its point $\left(\frac{11}5, \frac25\right)$. The nearest point with integer coordinates is $(2, 0)$, and [the line][^line] has the direction $(1, 2)$.

:::pause
Put $(2 + s, 2s)$ into the equation of the circle. One solution $s$ is known. What is the other one?
+++
$(2 + s)^2 + 4s^2 = 5$ is $5s^2 + 4s - 1 = 0$. The known solution is $s = \frac15$. The product of the two solutions is $-\frac15$, so the other one is $-1$. It gives the point $(1, -2)$, and $5 = 1^2 + 2^2$.
:::

[^line]: ![line]
  The line through $\left(\frac{11}5, \frac25\right)$ and its nearest crossing $(2, 0)$ meets the circle again at $(1, -2)$.

One solution of the quadratic equation is a fraction. So the other one is a fraction, too. That it is an *integer* here is more than one could expect. In general it is not one:

:::pause
Take $13 = \left(\frac{61}{17}\right)^2 + \left(\frac6{17}\right)^2$. The nearest integer point is $(4, 0)$. The second point on the line is $\left(-\frac15, \frac{18}5\right)$. What has become better? Go on.
+++
The denominator has fallen from $17$ to $5$. The nearest integer point is now $(0, 4)$. The line leads to $(-3, -2)$, and $13 = 3^2 + 2^2$.
:::

::live nt-squares/line

## Why the denominator falls

Let $n$ be an integer and $x$ a point with $x \cdot x = n$, whose coordinates are fractions with the common denominator $t$. Let $y$ be an integer point, $y \ne x$. We calculate the second point once in general. On the line the points are $y + s(x - y)$. Such a point lies on the sphere if $|y + s(x - y)|^2 = n$, that is,

$$s^2|x - y|^2 + 2s\, y \cdot (x - y) + (y \cdot y - n) = 0 .$$

The solution $s = 1$ gives $x$. So the other one is $s' = \dfrac{y \cdot y - n}{|x - y|^2}$. (If the line only touches the sphere, it is $1$ again.)

:::pause
Let $t' = t|x - y|^2$. Show that $t'$ is an integer. Then write the second point with the denominator $t'$.
+++
As $x \cdot x = n$, we have $t|x - y|^2 = tn - 2(tx) \cdot y + t(y \cdot y)$, and $n$ and the coordinates of $tx$ are integers. So $t'$ is an integer. The second point is
$$y + s'(x - y) = y + \frac{(y \cdot y - n)(tx - ty)}{t'} .$$
The numerator has integer coordinates.
:::

*So one can take as new denominator the old one times the square of the distance to the integer point.* For $\frac{61}{17}$ this is $17 \cdot \frac5{17} = 5$. If $x$ itself has integer coordinates, we are done. If not, and if the distance is less than $1$, the denominator falls. And how far is it at most to the nearest integer point? Each coordinate can be brought to a distance of at most $\frac12$. So the square of the distance is at most $\frac14, \frac24, \frac34$ for one, two and three coordinates. *This is always less than $1$.* Since denominators cannot fall for ever, one ends with $1$.

:::atom nt.counting-squares.fractions-to-integers | From fractions to integers
Let $k \in \{1, 2, 3\}$. If an integer is a sum of $k$ squares of fractions, it is a sum of $k$ squares of integers.
:::

The idea goes back to L. Aubry. It was forgotten for a long time, and it is mostly named after Harold Davenport and J. W. S. Cassels, who found it again.

::drills line

### What happens with four

With four coordinates the estimate gives only $4 \cdot \frac14 = 1$. For $7 = \left(\frac52\right)^2 + \left(\frac12\right)^2 + \left(\frac12\right)^2 + \left(\frac12\right)^2$ all nearest points are at the distance $1$, and the line through $(2, 0, 0, 0)$ leads to $\left(\frac12, -\frac32, -\frac32, -\frac32\right)$. These are halves again.

:::pause
Is the method useless here? There are $16$ nearest points. Try $(2, 1, 0, 0)$. Here $y \cdot y - n = -2$.
+++
$x - y = \left(\frac12, -\frac12, \frac12, \frac12\right)$ has the length $1$, so $s' = -2$. The second point is $(2, 1, 0, 0) - (1, -1, 1, 1) = (1, 2, -1, -1)$. And $1 + 4 + 1 + 1 = 7$.
:::

The estimate failed, and not the line. If all four coordinates are halves of odd numbers, then $s' = y \cdot y - n$, and the new point has integer coordinates if this number is even. Going from one nearest point to its neighbour changes one coordinate by $1$, and so it changes the parity of $y \cdot y$. So there is always a good one.

## Three parts make a theorem

Now we have to find three *fractions*. For this there is a strong tool: the theorem of Hasse and Minkowski. We use it for $x^2 + y^2 + z^2 = nw^2$ with a positive integer $n$. [This equation has a solution in fractions, not all of them zero, if it fails neither at a prime nor among the real numbers](/read/dev.nt.quadratic.hasse-minkowski.one-new-prime). (It *fails at* a prime $p$ if it has no solution in the $p$-adic numbers but the one with four zeros, and in the same way among the real numbers.) In such a solution $w$ is not $0$, since otherwise $x = y = z = 0$ too. So one can divide by $w^2$, and $n$ is a sum of three squares of fractions. There it is a problem with a solution that a positive integer $n$ is a sum of three squares of fractions exactly if it is not of the form $4^a(8b + 7)$. We use this result here, without proving it again.

:::pause
Put the parts together. And why do the numbers $4^a(8b + 7)$ fail even with fractions?
+++
If $n$ is not of this form, it is a sum of three squares of fractions, and by the line it is one of integers. If it is of this form, it is not a sum of three squares of integers by the remainders modulo $8$. By the line then not of fractions either.

This can also be seen directly. If $n$ is a sum of three squares of fractions with the denominator $t$, then $t^2n$ is a sum of three squares of integers. But $t^2n$ has the same form as $n$: $t$ is a power of $2$ times an odd number, and odd squares are $1$ modulo $8$.
:::

:::atom nt.quadratic.three-squares | Sums of three squares
A positive integer is a sum of three squares of integers if and only if it does not have the form $4^a(8b + 7)$ with integers $a, b \ge 0$.
:::

:::recall guess
This was your rule:
:::

Adrien-Marie Legendre and Carl Friedrich Gauss proved this around $1800$. From $4^a(8b + 7)$ one can take away the square $4^a$, and $4^a(8b + 6)$ is allowed. So the theorem on four squares follows again. But [four squares have a much simpler proof](/read/dev.nt.squares.four.the-bad-case).

::drills three

## Triangles

$1, 3, 6, 10, 15, \dots$ are the numbers $\frac{k(k+1)}2$ of balls in a triangle. We also allow $0$. How many of them does one need for each number?

:::pause
Write $8m + 3$ as a sum of three squares. Why is this possible, and why are all three odd? What follows for $m$, if one writes them as $2k + 1$?
+++
$8m + 3$ is odd and $3$ modulo $8$, so it is not excluded. Its three squares are $0, 1$ or $4$ modulo $8$, and the sum is $3$ only as $1 + 1 + 1$. So all are odd, $8m + 3 = (2k_1 + 1)^2 + (2k_2 + 1)^2 + (2k_3 + 1)^2$. Now $(2k + 1)^2 = 8 \cdot \frac{k(k+1)}2 + 1$. Subtract $3$ and divide by $8$: $m = \frac{k_1(k_1+1)}2 + \frac{k_2(k_2+1)}2 + \frac{k_3(k_3+1)}2$. One can choose all $k_j \ge 0$, since the sign of $2k_j + 1$ is free.
:::

:::atom nt.quadratic.triangular | Three triangular numbers
Every integer $m \ge 0$ is a sum of three numbers of the form $\frac{k(k+1)}2$ with integers $k \ge 0$.
:::

In July $1796$ Gauss wrote in his diary: "EUREKA! num $= \Delta + \Delta + \Delta$."

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Three squares are never $7$ modulo $8$. If their sum is divisible by $4$, all three numbers are even.
- A line through a fractional point of the sphere and an integer point meets the sphere again in a fractional point, or it only touches the sphere.
- As new denominator one can take the old one times the square of the distance. In dimensions up to $3$ the nearest integer point is closer than $1$.
- So for two and three squares it is enough to find fractions.
- Exactly the numbers $4^a(8b + 7)$ with integers $a, b \ge 0$ need a fourth square.
:::

*What comes next?* [With four squares one can even say how many ways there are.](/read/dev.nt.squares.four-ways.eight-times)

## Problems

:::write three-of-fractions proof | Down from a denominator
$6 = \left(\frac73\right)^2 + \left(\frac23\right)^2 + \left(\frac13\right)^2$. Find three integers with the line. Give the new denominator before you calculate the new point.
+++
The nearest integer point is $(2, 1, 0)$. The difference is $\left(\frac13, -\frac13, \frac13\right)$, and the square of its length is $\frac13$. So the new denominator is $3 \cdot \frac13 = 1$. We have $y \cdot y - n = 5 - 6 = -1$, so $s' = -3$. The new point is $(2, 1, 0) - (1, -1, 1) = (1, 2, -1)$, and $6 = 1 + 4 + 1$.
:::

:::write seven-times proof | Seven times a square
$2 = \left(\frac12\right)^2 + 7\left(\frac12\right)^2$. Is $2$ of the form $x^2 + 7y^2$ with integers too? Draw the line through $\left(\frac12, \frac12\right)$ and $(1, 0)$ and find the second point on the curve $x^2 + 7y^2 = 2$. What is different here?
+++ hint
By which number is the denominator multiplied?
+++
No. For $y = 0$ one gets squares, and for $y \ne 0$ at least $7$.

On the line the points are $(1, 0) + s\left(-\frac12, \frac12\right)$. Put this into the equation: $\left(1 - \frac s2\right)^2 + \frac{7s^2}4 = 2$, that is, $2s^2 - s - 1 = 0$. One solution is $s = 1$, so the other one is $-\frac12$. It gives the point $\left(\frac54, -\frac14\right)$. And $\frac{25}{16} + \frac7{16} = 2$.

The line works as always, but the denominator has *grown* from $2$ to $4$. Here it is multiplied by the "distance" $x^2 + 7y^2$ of the two points, and this is $\frac14 + \frac74 = 2$. *Only if it is below $1$ can one be sure that the denominator falls.*
:::

:::write three-odd proof | Sums of three odd squares
Which positive integers are sums of three squares of *odd* numbers?
+++ hint
What is such a sum modulo $8$?
+++
Exactly the numbers that are $3$ modulo $8$. An odd square is $1$ modulo $8$, so the sum is $3$ modulo $8$. Conversely such a number is not of the form $4^a(8b + 7)$, so it is a sum of three squares, and only $1 + 1 + 1$ gives $3$ modulo $8$ from the remainders $0, 1, 4$.
:::

::problem x.nt.counting-squares.odd-numbers

:::write exactly-2028 proof | Exactly 2028 points?
On the circle $x^2 + y^2 = 3$ there is no point whose coordinates are both fractions. (Integers count as fractions.) Is there a positive integer $n$ for which the circle $x^2 + y^2 = n$ has exactly $2028$ such points?
+++
With a point $(x, y)$ also $(-y, x)$, $(-x, -y)$ and $(y, -x)$ lie on the circle, so the number would have to be divisible by $4$. And $2028$ is. So symmetry does not answer the question. One needs a way to make new points from old ones, and the text has one: a line.

*The answer is no.* If there is one such point, there are infinitely many. Let $P = (a, b)$ be one. Take a fraction $m$ and the line through $P$ with the slope $m$, the points $(a + s, b + ms)$. Put this into the equation: $(1 + m^2)s^2 + 2(a + bm)s = 0$. The solution $s = 0$ gives $P$. The other one is $s = -\frac{2(a + bm)}{1 + m^2}$, which is a fraction. So the second point has fractions as coordinates too. It is different from $P$ unless $a + bm = 0$, and this happens for at most one $m$, since $a$ and $b$ are not both $0$. Two different lines through $P$ have only $P$ in common, so different $m$ give different second points. There are infinitely many fractions $m$.

*So such a circle has no point of this kind, or infinitely many.*
:::
