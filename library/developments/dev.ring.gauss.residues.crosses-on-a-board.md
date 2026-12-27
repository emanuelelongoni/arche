---
id: dev.ring.gauss.residues.crosses-on-a-board
title: What is left if a Gaussian integer is set to zero?
status: draft
commission: the reading "when-i-is-an-ordinary-number" of the inquiry "gaussian" in docs/proposals/levels/designs/gaussian.yaml (issue 1632)
mathematics: dev.ring.gauss.residues.crosses-on-a-board/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Let us set $2 + i$ to zero, and see what happens to [the Gaussian integers][^gauss]. If $2 + i = 0$, then $i = -2$. So $-1 = i^2 = 4$, and so $5 = 0$. Every number $x + yi$ has become the ordinary number $x - 2y$, and only its remainder modulo $5$ counts.

[^gauss]: The numbers $x + yi$ with whole $x$ and $y$. To set $z$ to zero means to identify two numbers if their difference is a multiple $qz$ with a Gaussian integer $q$. The ring that one gets is written $\mathbb Z[i]/(z)$. [Which maps leave a quotient, and which ideals does it have?](/read/dev.ring.quotient.kill.maps-out)

Now take a chessboard without edge and write the remainder of $x - 2y$ modulo $5$ into the square $(x, y)$. [Look at any square and its four neighbours.][^board] The five numbers in this cross are $0, 1, 2, 3, 4$, each once. This is so wherever the cross lies.

[^board]: ![board]
  The number of the square $(x, y)$ is the remainder of $x - 2y$ modulo $5$. The framed square is $(0, 0)$, and the washed squares are a cross. The square to the right has a number that is greater by $1$, the one above a number that is smaller by $2$.

:::write guess line
What is left if one sets $3 + 4i$ to zero? And what if one sets $5$ to zero? Both have the norm $25$. Guess.
:::

## Five numbers, and no fewer

We have found that at most five numbers are left. Could it be fewer? Perhaps a cleverer calculation gives $1 = 0$, and then nothing is left at all.

:::pause
Why are $0, 1, 2, 3, 4$ still different after $2 + i$ was set to zero? Use the numbers on the board.
+++
The rule $x + yi \mapsto x - 2y$ modulo $5$ respects sums and also products, since $(-2)^2 = 4 = -1$. It sends $2 + i$ to $0$, and so it sends all multiples of $2 + i$ to $0$. If two of the five numbers had become equal, their difference would be a multiple of $2 + i$, and $5$ would divide it. This is not so.
:::

*A calculation shows that numbers become equal. That they stay different is shown by a map.* The map sends to $0$ what was set to zero, and it still tells the numbers apart.

So $\mathbb Z[i]/(2 + i)$ is the ring of remainders modulo $5$. In it $i$ is an ordinary number, namely $3$.

## Solving for $i$

Let us try the same with any $z = a + bi$ other than $0$, and let $N = a^2 + b^2$ be its norm. After $z$ is set to zero, $N = z\bar z$ is zero too. And $bi = -a$. We want to divide by $b$.

:::pause
Set $3 + 4i$ to zero. Which ordinary number is $i$ now, modulo $25$?
+++
$4i = -3$. Modulo $25$ the inverse of $4$ is $19$, because $4 \cdot 19 = 76$. So $i = -57 = 18$. The test: $18^2 = 324 = 13 \cdot 25 - 1$.
:::

And if one sets $5$ to zero? Then $a = 5$ and $b = 0$, and there is nothing to solve. Two numbers $x + yi$ are now equal if their real parts agree modulo $5$ and their imaginary parts too. This gives $25$ numbers again. But $i$ is not among the ordinary ones, and if one adds $1$ five times, one gets $0$. After setting $3 + 4i$ to zero one must add $1$ twenty-five times.

:::recall guess
Both times twenty-five numbers are left. For $3 + 4i$ they are the remainders modulo $25$. For $5$ they are not, though $3 + 4i$ and $5$ have the same norm.
:::

What decides is whether $b$ has an inverse modulo $N$. Suppose that a prime number divides $b$ and $N = a^2 + b^2$. Then it divides $a^2$, so it divides $a$ and $b$. So if $a$ and $b$ have [no common factor][^coprime] greater than $1$, one can solve for $i$. If they have such a factor $d$, one cannot. For if $c - i$ with a whole number $c$ is a multiple of $a + bi$, then it is a multiple of $d$, and $d$ divides the coefficient $-1$.

[^coprime]: Here $0$ and $b$ have the common factor $b$, and $0$ and $1$ have none greater than $1$. For $z = 5$ the common factor is $5$.

:::atom ring.gauss.residues | When $i$ becomes an ordinary number
Let $z = a + bi$ be a Gaussian integer other than $0$ and $N = a^2 + b^2$. After $z$ is set to zero, $i$ is equal to an ordinary integer exactly if $a$ and $b$ have no common factor greater than $1$. Then every Gaussian integer is equal to an ordinary one.

In this case let $c$ be an integer with $bc \equiv -a \pmod N$. Then $x + yi \mapsto x + cy$ is an isomorphism of $\mathbb Z[i]/(z)$ with the ring of remainders modulo $N$.
:::

Almost everything is proved. As $b^2c^2 \equiv a^2 \equiv -b^2$, we have $c^2 \equiv -1$ modulo $N$, and so the map respects products. It sends $z$ to $a + cb \equiv 0$. So there are *at least* $N$ classes. For $2 + i$ we saw that there are no more, because $5 = 0$. In the same way every number is now equal to some $x + cy$, and $N = 0$. So there are *at most* $N$.

::drills ordinary

::live ring-gauss/own-zero

## How many, in every case?

But what if $a$ and $b$ have a common factor, as in $2 + 2i$? How many classes are left then? For $5$ there were $25$, again the norm. Is it always the norm?

One could try to list the classes modulo $2 + 2i$. Modulo an ordinary number $n$ this is easy: there are $n$ possibilities for the real part and $n$ for the imaginary part, so $n^2$ classes. Modulo $z$ it is not clear at all how a list should look. But near $z$ there is an ordinary number, the norm $N = z\bar z$.

Let us write $c(z)$ for the number of classes modulo $z$. We know $c(N) = N^2$. What has this to do with $c(z)$?

:::pause
Go from everything to the multiples of $v$, and from there to the multiples of $zv$. How many classes modulo $zv$ are there in each class modulo $v$?
+++
$c(z)$. It is enough to look at the class of the multiples of $v$ itself, for [the others are translates][^translate] of it. Its elements are the $wv$. Two of them, $wv$ and $w'v$, are equal modulo $zv$ exactly if $w$ and $w'$ are equal modulo $z$.
:::

[^translate]: Two sets are translates of each other if one adds a fixed number to go from one to the other. The classes modulo $v$ are translates of the multiples of $v$. [Why do all the cosets of a subgroup have the same size?](/read/dev.grp.cosets.lagrange.equal-cosets)

So $c(zv) = c(z)\,c(v)$. With $v = \bar z$ we get $c(z)\,c(\bar z) = c(N) = N^2$. And $z$ and $\bar z$ leave equally many classes, because the mirror image carries one situation into the other. So $c(z)^2 = N^2$, and $c(z) = N$. *We have counted without having a list.*

What did we use about $i$? Only that every number has two whole coordinates, that there is a mirror image, and that $z\bar z$ is an ordinary positive number. So let us say it at once for [more rings][^theta].

[^theta]: Let $t$ and $k$ be integers with $t^2 < 4k$, and let $\theta$ be a complex root of $X^2 - tX + k$. It is not real. The numbers $x + y\theta$ with whole $x$, $y$ form a ring, since $\theta^2 = t\theta - k$. The other root is $\bar\theta = t - \theta$, so it is in the ring. For $t = 0$ one has $\theta = \sqrt{-k}$, and for $t = 0$, $k = 1$ it is $i$.

:::atom ring.quadratic.residue-count | How many classes are left
Let $R$ be the ring of the numbers $x + y\theta$ with integers $x$ and $y$, where $\theta$ is a complex number that is not real and satisfies $\theta^2 = t\theta - k$ with integers $t$ and $k$. For $z$ in $R$ let $N(z) = z\bar z$.

If $z \ne 0$, there are exactly $N(z)$ classes modulo $z$.
:::

So modulo $1 + \sqrt{-5}$ there are $6$ classes, and modulo $2 + 2i$ there are $8$.

::drills count

## Tiles

Let us go back to the board. The crosses were not only a curiosity. The squares with the number $0$ are the multiples of $2 + i$, and [the crosses around them][^cover] cover the board without overlap. Each cross contains every class once, and so each square belongs to exactly one of these crosses.

[^cover]: ![crosses]
  The black points are the multiples of $2 + i$. The square on $0$ and $2 + i$ has the area $5$, and a cross has five points.

:::pause
Is there another such tile? Take all points $x + yi$ with $|x| + |y| \le 2$. How many are there? Which number could have as many classes?
+++
There are $1 + 4 + 8 = 13$ points. And $13 = 3^2 + 2^2$ is the norm of $3 + 2i$.
:::

In general let $r \ge 0$ be an integer. The diamond of all points with $|x| + |y| \le r$ has $1 + 4 + 8 + \dots + 4r = 2r^2 + 2r + 1 = (r + 1)^2 + r^2$ points. This is the norm of $(r + 1) + ri$.

:::atom ring.gauss.tiles | Diamonds tile the grid
Let $r \ge 0$ be an integer and $z = (r + 1) + ri$. Every Gaussian integer can be written in exactly one way as $qz + s$ with a Gaussian integer $q$ and a point $s = x + yi$ of the diamond $|x| + |y| \le r$.
:::

*Proof.* There are as many points in the diamond as classes modulo $z$. So it is enough that two different points of the diamond lie in different classes. Their difference $u + vi$ satisfies $|u| + |v| \le 2r$. So we have to show that a multiple $qz$ with $q \ne 0$ is farther away, that is, $|u| + |v| \ge 2r + 1$ for $qz = u + vi$.

The number $|u| + |v|$ is the larger one of $|u + v|$ and $|v - u|$. Let $q = m + ni$. Then $qz$ has the coordinates $u = (r + 1)m - rn$ and $v = rm + (r + 1)n$, so

$$\begin{aligned} u + v &= (2r + 1)m + n, \\ v - u &= (2r + 1)n - m . \end{aligned}$$

- If $|m| > |n|$, then $|u + v| \ge (2r + 1)|m| - |n| \ge 2r|m| + 1 \ge 2r + 1$.
- If $|n| > |m|$, then the same holds for $|v - u|$.
- If $|m| = |n|$, both are at least $1$, and one of $|u + v|$ and $|v - u|$ is $(2r + 2)|m|$. $\blacksquare$

::live ring-gauss/own-zero show=tile

:::write whole-proof proof | The number of classes, from memory
Let $z$ be a Gaussian integer other than $0$, and $N = z\bar z$. Prove that there are exactly $N$ classes modulo $z$. You may use that there are $n^2$ classes modulo an ordinary integer $n \ge 1$.
+++ hint
Compare the classes modulo $z$, modulo $\bar z$ and modulo $z\bar z$.
+++
Let $c(z)$ be the number of classes modulo $z$. It is finite, because every multiple of $N$ is a multiple of $z$, and there are only $N^2$ classes modulo $N$.

Every class modulo $\bar z$ is a translate of the set of the multiples $w\bar z$. Two of these are equal modulo $z\bar z$ exactly if $z\bar z$ divides $(w - w')\bar z$, that is, if $z$ divides $w - w'$. So every class modulo $\bar z$ consists of $c(z)$ classes modulo $z\bar z$. So $c(z\bar z) = c(z)\,c(\bar z)$.

The map $w \mapsto \bar w$ respects sums and sends the multiples of $z$ to the multiples of $\bar z$. So $c(\bar z) = c(z)$.

Together $N^2 = c(N) = c(z)^2$. Both $N$ and $c(z)$ are positive, so $c(z) = N$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To set $z$ to zero is a calculation. That nothing more has become zero needs a map that sends $z$ to $0$.
- The norm of $z$ is the number of classes modulo $z$. Whether they are the ordinary remainders is another question.
- If something cannot be listed, find a larger or a smaller thing nearby that can, and compare.
- To tile, it is enough to have as many points as classes, and no two in one class.
:::

## Problems

:::write thirteen proof | Thirteen numbers in a diamond
Set $3 + 2i$ to zero.

(a) Which ordinary number is $i$ now, modulo $13$?

(b) Write into each of the thirteen points $x + yi$ with $|x| + |y| \le 2$ the ordinary number that it has become. Choose the numbers from $-6$ to $6$. Which numbers occur?

(c) Conclude from (b) alone that the translates of the diamond by the multiples of $3 + 2i$ cover the grid without overlap.
+++ hint
In (a) you need the inverse of $2$ modulo $13$.
+++
(a) From $2i = -3$ and $7 \cdot 2 = 14 = 1$ we get $i = -21 = 5$. The test: $25 = 2 \cdot 13 - 1$.

(b) The point $x + yi$ becomes $x + 5y$. For $y = 0$ these are $-2, -1, 0, 1, 2$. For $y = 1$ they are $4, 5, 6$, and for $y = -1$ they are $-6, -5, -4$. For $y = 2$ one gets $10 = -3$ and for $y = -2$ one gets $-10 = 3$. So each of the numbers from $-6$ to $6$ occurs exactly once.

(c) The map $x + yi \mapsto x + 5y$ modulo $13$ respects sums and products and sends $3 + 2i$ to $13 = 0$. Conversely, if $x + 5y$ is $0$ modulo $13$, then $x + yi$ is a multiple of $3 + 2i$: after $3 + 2i$ is set to zero, $i = 5$ and $13 = 0$, so $x + yi$ is $x + 5y = 0$. So two points lie in the same class exactly if they have the same number. By (b) every class contains exactly one point $s$ of the diamond. So for each $w$ there is exactly one $s$ in the diamond such that $w - s$ is a multiple of $3 + 2i$, and this means that $w$ lies in exactly one translate.
:::
