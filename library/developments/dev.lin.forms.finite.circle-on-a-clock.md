---
id: dev.lin.forms.finite.circle-on-a-clock
title: What are the forms over a finite field?
status: draft
commission: the reading "what-forms-over-finite-field" of the inquiry "quadratic" in docs/proposals/levels (issue 1651)
checks: dev.lin.forms.finite.circle-on-a-clock/checks/
mathematics: dev.lin.forms.finite.circle-on-a-clock/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

How many points has a circle?

Take the numbers from $0$ to $6$ and calculate as on a clock with seven hours. So $4 + 4 = 1$. Which pairs satisfy $x^2 + y^2 = 1$? The squares are $0, 1, 2, 4$. So $1 = 1 + 0 = 0 + 1 = 4 + 4$, and

$$(\pm1, 0),\quad (0, \pm1),\quad (\pm2, \pm2)$$

are all solutions. [The circle has eight points][^circle].

[^circle]: ![circle]
  The circle $x^2 + y^2 = 1$ on the clock with seven hours. The numbers go from $-3$ to $3$.

Count for clocks with other numbers of hours, for odd primes:

$$\begin{array}{r|ccccccc} \text{hours} & 3 & 5 & 7 & 11 & 13 & 17 & 19 \\ \hline \text{points} & 4 & 4 & 8 & 12 & 12 & 16 & 20 \end{array}$$

It is always one more or one less than the number of hours. The squares lie scattered on the clock, with no order that one could see. Who has counted so evenly?

:::write guess line | Write your guess
How many points has this circle on the clock with $101$ hours, $102$ or $100$? What might decide between one more and one less?
:::

## Two sets that are too large

Let $K$ be a finite field with an odd number $s$ of elements, for example [the clock][^clock] with $s$ hours for an odd prime $s$. Then $1 + 1 \ne 0$, and [every quadratic form is a sum of squares with coefficients](/read/dev.lin.forms.diagonal.table-of-squares). We write $\langle a_1, \dots, a_n\rangle$ for $a_1x_1^2 + \cdots + a_nx_n^2$, and look only at forms with all $a_i \ne 0$. These are the nondegenerate ones.

[^clock]: The remainders after division by a prime $s$. One can add, multiply, and divide by everything except $0$.

What are the values of such a form? One variable is not enough for all values: $x^2$ takes on the clock with seven hours only $0, 1, 2, 4$.

:::pause
How many values has $ax^2$ with $a \ne 0$ in general? When do $x$ and $x^\prime$ have the same square?
+++
$x^2 = x^{\prime2}$ means $(x - x^\prime)(x + x^\prime) = 0$, so $x^\prime = x$ or $x^\prime = -x$. For $x \ne 0$ these are two different elements, because $2 \ne 0$. So the $s - 1$ elements other than $0$ have $\frac{s - 1}2$ squares. Together with $0$ there are $\frac{s + 1}2$. Multiplying by $a$ does not change the number.
:::

This is a little more than half of $K$. Now take two variables and look for a solution of $ax^2 + by^2 = c$. Write it as

$$ax^2 = c - by^2 .$$

On both sides stand $\frac{s + 1}2$ different values. Two sets that both have more than half of all elements must meet.

:::atom lin.forms.finite-values | Two variables are enough
Let $K$ be a finite field with an odd number of elements, and let $q$ be a nondegenerate quadratic form on a space over $K$ of finite dimension at least $2$. For every $c \ne 0$ in $K$ there is a vector $v$ with $q(v) = c$.
:::

The proof gives also $c = 0$, but there perhaps only the solution $v = 0$. For $x^2 + y^2$ on the clock with seven hours this is so. On the clock with five hours $1^2 + 2^2 = 0$.

::drills values

::live lin-forms/two-sets

## Lines through one point

Now we count. On the circle we know one point, $P = (-1, 0)$. Draw all lines through $P$. For the real circle every line except the tangent meets it in exactly one more point. Is this so here too?

A line through $P$ that is not vertical consists of the points $(-1 + t, mt)$. Put this into the equation:

$$\begin{aligned} (-1 + t)^2 + m^2t^2 &= 1, \\ \text{so}\quad t\bigl((1 + m^2)t - 2\bigr) &= 0 . \end{aligned}$$

:::pause
For which slopes $m$ does the line meet the circle in one more point? What about the vertical line? How many points are there in all?
+++
The solution $t = 0$ is $P$. If $1 + m^2 \ne 0$, there is one more point, for $t = \frac2{1 + m^2}$. If $1 + m^2 = 0$, there is none. The vertical line consists of the points $(-1, y)$, and $1 + y^2 = 1$ only for $y = 0$: it is the tangent and gives only $P$.

Every point other than $P$ lies on exactly one line through $P$. So count: $P$ itself, and one point for each of the $s$ slopes, except for the slopes with $m^2 = -1$. There are two such slopes, or none. So the circle has $s - 1$ or $s + 1$ points.
:::

So this is what counts so evenly: *a circle has nearly as many points as there are lines through one of its points.* What seems irregular is only whether $-1$ is a square. The directions with $m^2 = -1$ are those in which the form $x^2 + y^2$ is zero. The real circle has no such directions, and nobody notices them there.

:::recall guess
On the clock with $101$ hours $10^2 = 100 = -1$. So $-1$ is a square, and there are $100$ points:
:::

:::atom lin.forms.conic-count | The points of a conic
Let $K$ be a finite field with an odd number $s$ of elements, and let $a, b, c$ be elements of $K$ other than $0$. The equation

$$ax^2 + by^2 = c$$

has $s - 1$ solutions in $K^2$ if $-ab$ is a square in $K$, and $s + 1$ solutions if it is not.
:::

The idea of the proof is the same. Let $q = ax^2 + by^2$, with the symmetric product $\beta$. A first point $P$ exists by the theorem before. There are $s + 1$ lines through $P$, one for each direction $D$. The vector $P + tD$ lies on the conic if

$$t\bigl(2\beta(P, D) + t\,q(D)\bigr) = 0 .$$

So there is a second point on the line exactly if $q(D) \ne 0$ and $\beta(P, D) \ne 0$. Exactly one direction is perpendicular to $P$, and it belongs to the tangent. For it $q(D) \ne 0$, because $q(P) \ne 0$ and $q$ is nondegenerate. So the number of points is $1$ for $P$, and $s$ for the other directions, less the number of directions with $q(D) = 0$. There are two of these, or none: the direction $(x, y)$ is one with $ax^2 + by^2 = 0$ exactly if $x \ne 0$ and $\bigl(\frac{by}x\bigr)^2 = -ab$. [There is a second proof][^signs], which counts square roots.

[^signs]: Let $\eta(u)$ be $1$ if $u \ne 0$ is a square, $-1$ if it is not, and $0$ for $u = 0$. Then $x^2 = u$ has $1 + \eta(u)$ solutions. So the number of points is the sum of $\bigl(1 + \eta(\frac ua)\bigr)\bigl(1 + \eta(\frac{c - u}b)\bigr)$ over all $u$. The ones give $s$. The terms with one $\eta$ add up to $0$, because there are as many squares as non-squares among the elements other than $0$. For $u \ne c$ the last term is $\eta(ab)\,\eta(\frac u{c - u})$, and $\frac u{c - u}$ takes every value except $-1$ once. So these terms add up to $-\eta(ab)\eta(-1)$. Together this is $s - \eta(-ab)$. For equations of higher degree a line through a known point can leave an equation of degree two or more, so one point need not give the count. Sums of this kind are still of use there.

:::pause
Here is a test. Every one of the $s^2$ pairs $(x, y)$ gives $x^2 + y^2$ *some* value. How many pairs give the value $0$? Check that everything adds up to $s^2$, for $s = 7$ and for $s = 5$.
+++
If $-1$ is not a square, only $(0, 0)$ gives $0$. Each of the $s - 1$ other values occurs $s + 1$ times, and $1 + (s - 1)(s + 1) = s^2$. For $s = 7$ this is $1 + 6 \cdot 8 = 49$.

If $-1$ is a square, there are two lines on which the form is $0$. Together they have $2s - 1$ points, and $2s - 1 + (s - 1)(s - 1) = s^2$. For $s = 5$ this is $9 + 4 \cdot 4 = 25$.
:::

::drills points

::live lin-forms/clock-curve

## Only two forms

How many different forms are there? Over the real numbers a nondegenerate form in $n$ variables has [from $0$ to $n$ plus signs](/read/dev.lin.forms.inertia.no-more-plus). So there are $n + 1$ kinds, and more and more of them with growing $n$.

Over a finite field one might expect more, because there is no positive and negative that brings order. Let us see. If $n \ge 2$, there is a vector $e$ with $q(e) = 1$, by "Two variables are enough". It splits off: the form is $x_1^2$ plus a form on $e^\perp$, which has one dimension less and is nondegenerate too. Go on.

:::pause
Where does this end? What is left, and how much of it can still be changed?
+++
It ends when one variable is left, because then we can no longer be sure of the value $1$. What remains is $dx_n^2$ with some $d \ne 0$. Replacing $x_n$ by $tx_n$ changes $d$ by the factor $t^2$. And [the determinant is known up to squares](/read/dev.lin.forms.diagonal.table-of-squares), so more cannot be changed. And $dx_n^2$ has the value $1$ exactly if $d$ is a square. So there are two cases: $d$ is a square, or it is not. And any two elements that are not squares differ by a square factor: multiplying by one of them makes non-squares out of the squares other than $0$, and there are equally many of both, so all non-squares arise in this way.
:::

:::atom lin.forms.finite-classification | Two kinds in every dimension
Let $K$ be a finite field with an odd number of elements, and $q$ a nondegenerate quadratic form on a space of finite dimension $n \ge 1$ over $K$. In suitable coordinates

$$q = x_1^2 + \cdots + x_{n - 1}^2 + dx_n^2$$

with some $d \ne 0$. Two such forms, for $d$ and $d^\prime$, are the same in different coordinates if and only if $\frac{d^\prime}d$ is a square in $K$. So for each $n \ge 1$ there are exactly two kinds.
:::

So over a finite field the determinant, up to squares, is everything. For the real numbers it is not: $x^2 + y^2$ and $-x^2 - y^2$ have the same determinant, but one is positive and the other negative. On a clock they are the same.

:::pause
On the clock with seven hours $3$ is not a square. Still $3x^2 + 3y^2$ is the same form as $x^2 + y^2$, because $9$ is a square. Find the change of coordinates.
+++
We need $e$ with $3x^2 + 3y^2 = 1$. As $3 \cdot 5 = 15 = 1$, this means $x^2 + y^2 = 5$, and $1 + 4 = 5$. So $e = (1, 2)$. The vector $(2, -1)$ is perpendicular to it and has the same value. So put $x = u + 2v$ and $y = 2u - v$:

$$\begin{aligned} 3(u + 2v)^2 + 3(2u - v)^2 &= 15u^2 + 15v^2 \\ &= u^2 + v^2 . \end{aligned}$$
:::

::drills kinds

:::write whole-proof proof | From the sizes to the list
Let $K$ be a finite field with an odd number $s$ of elements, and let $q$ be a nondegenerate form on a space of dimension $n \ge 1$ over $K$. Prove without looking back that $q = x_1^2 + \cdots + x_{n - 1}^2 + dx_n^2$ in suitable coordinates, for some $d \ne 0$. You may use that every form is a sum of squares with coefficients.
+++ hint
First show that for $n \ge 2$ the value $1$ occurs.
+++
Use induction on $n$. For $n = 1$ the form is $dx^2$, and $d \ne 0$, because $q$ is nondegenerate.

Let $n \ge 2$. In suitable coordinates $q = a_1x_1^2 + \cdots + a_nx_n^2$ with all $a_i \ne 0$. Each of the sets $\{a_1x^2\}$ and $\{1 - a_2y^2\}$ has $\frac{s + 1}2$ elements, since $x$ and $x^\prime$ have the same square only if $x^\prime = \pm x$. If the sets had no common element, $K$ would have at least $s + 1$ elements. So there are $x, y$ with $a_1x^2 + a_2y^2 = 1$, and a vector $e$ with $q(e) = 1$.

As $q(e) \ne 0$, the space is the direct sum of the line of $e$ and $e^\perp$. A vector of $e^\perp$ that is perpendicular to all of $e^\perp$ is perpendicular to everything, so it is $0$. So $q$ is nondegenerate on $e^\perp$, and by induction it has the wanted shape there. Together with $e$ this gives the coordinates.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a finite field with an odd number of elements a little more than half of the elements are squares, if one counts $0$. So two variables are enough for every value other than $0$.
- In a finite field with an odd number of elements let $a, b, c$ be different from $0$. The points with $ax^2 + by^2 = c$ are counted by the lines through one of them. There is one more or one less than there are elements, and the directions in which the form is zero decide.
- In each dimension $n \ge 1$ there are two kinds of nondegenerate forms. The determinant, up to squares, tells them apart.
- For real forms there are $n + 1$ kinds. There one cannot always reach the value $1$.
:::

## Problems

:::write sphere proof | The points of a sphere
Let $K$ be a finite field with an odd number $s$ of elements.

(a) How many solutions has $x^2 + y^2 + z^2 = 1$ in $K^3$? Go through the values of $z$ one by one.

(b) How many solutions has $x_1x_2 + x_3x_4 = 1$ in $K^4$?

(c) The form in (b) has the same number of variables and the same determinant, up to squares, as $x_1^2 + x_2^2 + x_3^2 + x_4^2$. Why? What follows for the number of solutions of $x_1^2 + x_2^2 + x_3^2 + x_4^2 = 1$?
+++ hint
(a) For given $z$ one has $x^2 + y^2 = 1 - z^2$. When is the right side $0$? (b) Distinguish whether $(x_1, x_3) = (0, 0)$. (c) $x_1x_2$ is $u^2 - v^2$ in other coordinates.
+++
(a) For the two values $z = \pm1$ the right side is $0$, and for the other $s - 2$ values it is not. If $-1$ is not a square, there are $2 \cdot 1 + (s - 2)(s + 1) = s^2 - s$ solutions. If $-1$ is a square, there are $2(2s - 1) + (s - 2)(s - 1) = s^2 + s$. For $s = 7$ the sphere has $42$ points, and for $s = 5$ it has $30$.

(b) If $(x_1, x_3) = (0, 0)$, there is no solution. For each of the $s^2 - 1$ other pairs the condition on $(x_2, x_4)$ is one linear equation with $s$ solutions. So there are $s(s^2 - 1) = s^3 - s$ solutions.

(c) With $x_1 = u + v$ and $x_2 = u - v$ we get $u^2 - v^2$, and for the other pair the same. So the form is $\langle1, -1, 1, -1\rangle$ in other coordinates, with the determinant $1$. The sum of four squares has the determinant $1$ too. By the theorem the two forms are the same in different coordinates, and a change of coordinates carries solutions to solutions. So there are $s^3 - s$ solutions here too, *whether $-1$ is a square or not*.
:::
