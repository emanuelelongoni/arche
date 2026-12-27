---
id: dev.ana.integral.gaussian.under-the-bell
title: Which areas can be calculated?
status: draft
commission: the reading "what-can-calculated" of the inquiry "riemann-integral" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.integral.gaussian.under-the-bell/checks/
mathematics: dev.ana.integral.gaussian.under-the-bell/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Everybody knows that $\pi$ is a little less than $\frac{22}7$. Archimedes proved it with polygons of $96$ sides. Here is a proof that fits into one line:

$$\int_0^1 \frac{x^4(1 - x)^4}{1 + x^2}\,dx = \frac{22}7 - \pi .$$

Between $0$ and $1$ the function under the integral is positive. So the area is positive, and $\pi < \frac{22}7$.

:::write guess line
The line even says *how much* is missing. Look at the function at $x = \frac12$, where $x(1 - x)$ is largest. Is the area nearer to one tenth, one hundredth or one thousandth?
:::

But why is this line true? And how does somebody find the area of such a strange function at all? We know [one way][^back]: guess a function that has it as its slope.

[^back]: If $F' = f$ and $f$ is continuous, then $\int_a^b f(x)\,dx = F(b) - F(a)$. [Why are area and slope inverse to each other?](/read/dev.ana.integral.fundamental-one.broken-milometer)

## A line about π

Multiply $x^4(1 - x)^4$ out and divide by $1 + x^2$, as one divides whole numbers:

$$\begin{aligned}\frac{x^4(1 - x)^4}{1 + x^2} = {}& x^6 - 4x^5 + 5x^4 \\ & - 4x^2 + 4 - \frac4{1 + x^2} .\end{aligned}$$

The powers are easy, for $\frac{x^{n + 1}}{n + 1}$ has the slope $x^n$. But the last part?

:::pause
The tangent has the slope $1 + \tan^2$. For angles between $-\frac\pi2$ and $\frac\pi2$ it has an inverse, the *arcus tangens*. What is its slope at $x$?
+++
The inverse has the reciprocal slope. Where the tangent has the value $x$, its slope is $1 + x^2$. So $\arctan x$ has the slope $\frac1{1 + x^2}$.
:::

:::aloud
$\arctan x$ | the arc tangent of x
:::

Since $\tan\frac\pi4 = 1$, the last part gives $4\arctan1 = \pi$. The circle comes in here. Everything together is $\frac17 - \frac46 + \frac55 - \frac43 + 4 - \pi = \frac{22}7 - \pi$. [How small it is][^small] one sees without calculating it.

[^small]: The divisor $1 + x^2$ lies between $1$ and $2$. And $\int_0^1 x^4(1 - x)^4\,dx = \frac1{630}$, as one finds by multiplying out. So the area lies between $\frac1{1260}$ and $\frac1{630}$. [The whole calculation](/atom/ana.integral.eg-twenty-two-sevenths)

## The rules, read backwards

Guessing is an art. But one can use every rule for slopes as a rule for guessing.

The product rule says $(uv)' = u'v + uv'$. Read as areas: $\int u'v\,dx + \int uv'\,dx$ is the change of $uv$. One also writes $\int v\,du$ for the first and $\int u\,dv$ for the second. There is [a picture][^parts] for this. And the chain rule says that $F(g(x))$ has the slope $F'(g(x))\,g'(x)$.

[^parts]: ![parts]
  The point $(u, v)$ moves from corner to corner. Under its path lies the area $\int v\,du$, and to the left of it the area $\int u\,dv$. Together they fill the large box without the small one. (Here $u$ and $v$ are positive and rise. Otherwise some areas count as negative.)

:::atom ana.integral.parts | By parts, and by a new variable
Let $u$, $v$ and $g$ have continuous slopes on the numbers from $a$ to $b$, and let $f$ be continuous on an interval that contains all values of $g$. Then

$$\int_a^b u\,v'\,dx = u(b)v(b) - u(a)v(a) - \int_a^b u'\,v\,dx ,$$

$$\int_a^b f(g(x))\,g'(x)\,dx = \int_{g(a)}^{g(b)} f(t)\,dt .$$
:::

:::pause
Find $\int_0^\pi x\sin x\,dx$, and $\int_0^1 x\,e^{x^2}dx$. Which factor would you like to get rid of?
+++
The second formula is true because of the chain rule: if $F$ has the slope $f$, then both sides are $F(g(b)) - F(g(a))$.

In the first integral we would like to lose the $x$. Its slope is $1$. So $u = x$ and $v = -\cos x$:
$$\int_0^\pi x\sin x\,dx = \pi + \int_0^\pi\cos x\,dx = \pi .$$

In the second integral $x$ is, up to the factor $2$, the slope of $x^2$. With $t = x^2$ we get $\frac12\int_0^1 e^t\,dt = \frac{e - 1}2$.
:::

Neither rule finds the area by itself. They turn one area into another, and one hopes that the new one is easier.

::drills backwards

## A loaf cut in two directions

A loaf of bread can be cut into slices along its length or across it. The bread stays the same. In numbers: let $f(x, y)$ be the height of the loaf over the point $(x, y)$ of a rectangle. For a fixed $x$ the slice has the area $\int_c^d f(x, y)\,dy$. If $x$ changes a little, this area changes little, because $f$ varies little on short steps, everywhere at once. So it is a continuous function of $x$, and we can add up the slices.

:::atom ana.integral.fubini | The order of integration
Let $f$ be continuous for $a \le x \le b$ and $c \le y \le d$. Then

$$\int_a^b\!\left(\int_c^d f(x, y)\,dy\right)\!dx = \int_c^d\!\left(\int_a^b f(x, y)\,dx\right)\!dy .$$
:::

:::aloud
$\int_a^b\bigl(\int_c^d f(x, y)\,dy\bigr)\,dx$ | the integral from a to b of the integral from c to d of f of x, y, first d y and then d x
:::

:::pause
Cut the rectangle into small boxes. On each let $m$ be the smallest and $M$ the largest value of $f$. Where do the two sides of the equation lie?
+++
Both lie between the sum of $m$ times the area of the box, over all boxes, and the sum of $M$ times this area. For on each box one has $m \le f \le M$, and one may integrate this in either order. If the boxes are small enough, $M - m$ is as small as we like, for all boxes at once, because $f$ is continuous on a closed rectangle. So the two sides cannot differ.
:::

For [an endless table of numbers][^table] the order could matter. Here the rectangle is closed and $f$ is continuous on all of it, and so nothing can escape.

[^table]: [May one add infinitely many numbers in any order?](/read/dev.ana.exchange.double-sum.coins-and-debts)

:::pause
Throw a coin a hundred times, count the heads, and repeat this very often. The counts pile up nearly in the shape of a bell. After shifting and stretching it is close to the graph of $e^{-x^2}$. Try to guess a function with the slope $e^{-x^2}$.
+++
There is such a function, because $e^{-x^2}$ is continuous. But you will not find a finite formula for it. It has been proved that none can be put together from powers, roots, $e^x$, the sine, their inverses and the four operations. We only quote this.
:::

## Under the bell

So the area under the bell has to be found without a formula for a function with this slope. We want the whole of it, from left to right without end. This means the limit of $\int_{-R}^R e^{-x^2}dx$ for growing $R$. [There is a limit][^exists].

[^exists]: The integral rises with $R$ and stays below a bound, for $e^{-x^2} \le e^{-x}$ for $x \ge 1$, and $\int_1^R e^{-x}dx < 1$. The part from $-1$ to $1$ is at most $2$, and the left side is like the right one.

The idea is a surprise: it is easier to find the *square* of the area. Put a second bell across the first. Over the point $(x, y)$ of the plane stands the height $e^{-x^2}e^{-y^2} = e^{-(x^2 + y^2)}$. This is [a hill][^hill], and it is perfectly round! For $x^2 + y^2$ is the square of the distance from the centre. The two bells know nothing of a circle, but their product does.

[^hill]: ![hill]
  The hill from above. Cut in slices, each slice is a bell. Cut in rings, each ring has one height.

Cut the hill in two ways.

- *In slices.* The slice at $x$ is a bell, made lower by the factor $e^{-x^2}$. If $I$ is the area under the bell, the slice has the area $e^{-x^2}I$. All slices together have the volume $\int_{-\infty}^\infty e^{-x^2}I\,dx = I \cdot I$.
- *In rings.* A thin ring at the distance $r$ is $2\pi r$ long and has nearly the height $e^{-r^2}$ everywhere. All rings together have the volume $\int_0^\infty 2\pi r\,e^{-r^2}dr$.

:::pause
The ring has given us a factor $r$. Why is this a present? Finish the calculation.
+++
$2r\,e^{-r^2}$ is the slope of $-e^{-r^2}$. So the volume of the rings is $\pi\,(1 - 0) = \pi$. Hence $I \cdot I = \pi$, and $I = \sqrt\pi$.
:::

:::atom ana.integral.gaussian | The area under the bell
$$\int_{-\infty}^\infty e^{-x^2}\,dx = \sqrt\pi .$$
:::

:::aloud
$\int_{-\infty}^\infty e^{-x^2}\,dx$ | the integral from minus infinity to infinity of e to the minus x squared, d x
:::

::live ana-integral/round

This is a proof if one knows what a volume over the whole plane is, and that slices and rings may both be used. We do not know this yet. Can the idea be saved with what we have?

## The same idea on a line

By symmetry it is enough to look at $a(X) = \int_0^X e^{-t^2}dt$ and to show that $a(X)^2$ goes to $\frac\pi4$. The slope of an area is the height at its end. So, by the chain rule, $a(X)^2$ has the slope

$$2\,a(X)\,e^{-X^2} = 2e^{-X^2}\int_0^X e^{-t^2}dt .$$

In the plane $a(X)^2$ is the volume over a square. We cannot use rings here. But we can use [rays][^rays]: put $t = Xs$, with $s$ from $0$ to $1$.

[^rays]: ![rays]
  A new strip at the edge of the square consists of two halves of the same size. On the one half the point $(X, Xs)$ lies on the ray with the slope $s$.

:::write one-line proof | A proof that stays on the line
1. Show that the slope of $a(X)^2$ is $\int_0^1 2X\,e^{-X^2(1 + s^2)}ds$.
2. Since $a(0) = 0$, $a(R)^2$ is the integral of this from $X = 0$ to $X = R$. Change the order of the two integrations. Which of the two is now easy?
3. Let $R$ grow. What is the limit?
+++ hint
$2X(1 + s^2)\,e^{-X^2(1 + s^2)}$ is, but for the sign, the slope of $e^{-X^2(1 + s^2)}$, as a function of $X$.
+++
1. With $t = Xs$ we have $\int_0^X e^{-t^2}dt = \int_0^1 X\,e^{-X^2s^2}ds$. Multiply by $2e^{-X^2}$.
2. The function under the integral is continuous in both variables. In the other order one first integrates over $X$, for a fixed $s$, and this is easy:
$$a(R)^2 = \int_0^1\frac{1 - e^{-R^2(1 + s^2)}}{1 + s^2}\,ds .$$
3. What is subtracted is at most $e^{-R^2}$, and goes to $0$. So $a(R)^2$ goes to $\int_0^1\frac{ds}{1 + s^2} = \arctan1 = \frac\pi4$.
:::

So $a(R)$ goes to $\frac{\sqrt\pi}2$, and the whole bell has the area $\sqrt\pi$. $\blacksquare$ This is the same $\int\frac{ds}{1 + s^2}$ that gave the $\pi$ in the first line of the page. In the rings and in the rays $\pi$ comes from an angle: the rings go all around, $2\pi$, and the rays go up to the diagonal, $\frac\pi4$.

::proofs bell

There are [more proofs][^more]. One of them squeezes the bell between powers, and the same powers lead from throwing coins to the bell.

[^more]: [Five proofs compared](/atom/ana.integral.gaussian.comparison)

::drills bell

## When adding is too much work

Areas help even with sums. How large is $1 + \frac12 + \frac13 + \cdots + \frac1n$ for $n = 1000$? One could add a thousand fractions. Or one looks at [the curve $\frac1x$][^staircase].

[^staircase]: ![staircase]
  Boxes of the width $1$ and the heights $1, \frac12, \frac13, \dots$, and the curve $\frac1x$ through their left upper corners. On the left the pieces between the boxes and the curve are pushed together.

:::pause
The pieces between the stairs and the curve: push them all to the left, into the box of the height $1$ between $0$ and $1$. How large can they be together, however many there are?
+++
They fit into one box of the width $1$ and the height $1$ without overlap, for the piece number $k$ lies between the heights $\frac1{k + 1}$ and $\frac1k$. So together they are less than $1$. And the more of them there are, the more they make. So their sum has a limit.
:::

The last box, with the area $\frac1n$, is still to be added. It goes to $0$.

We have used little: that the function never rises and is not negative. Then the last box $f(n)$ never rises either, and so it has a limit, too. The pieces lie between the heights $f(n)$ and $f(1)$. So together with the last box they make at most $f(1)$.

:::atom ana.integral.integral-test | A sum and its area
Let $f(x) \ge 0$ for $x \ge 1$, and let $f$ never rise. Then

$$f(1) + f(2) + \cdots + f(n) - \int_1^n f(x)\,dx$$

has a limit between $0$ and $f(1)$. So $\sum f(n)$ has a value if and only if the areas $\int_1^n f(x)\,dx$ stay below a bound.
:::

For $\frac1x$ the limit is called [Euler's constant][^gamma], $0.5772\dots$ So $1 + \frac12 + \cdots + \frac1n$ is close to $\ln n + 0.5772$. For $n = 1000$ this gives $7.485$, and all three decimals are right. And now one can answer a question about [a pile of books][^books] that nobody wants to answer by adding: if the books lie one on another, it takes $272\,400\,600$ of them to reach ten lengths over the edge. For $e^{20 - 0.5772\dots}$ is about $272\,400\,600$. ([The last digit][^digit] needs more care.)

[^gamma]: Nobody knows whether it is a fraction.

[^digit]: The sum is larger than $\ln n + 0.5772\dots$ by about $\frac1{2n}$. This moves the number of books by about one half.

[^books]: In such a pile $n$ books reach $\frac12\left(1 + \frac12 + \cdots + \frac1n\right)$ lengths over the edge. [How can one see whether an infinite sum has a value?](/read/dev.ana.series.blocks.over-the-edge)

:::recall guess
One thousandth. At $x = \frac12$ the function is $\frac1{256} \cdot \frac45$, about $0.003$, and nowhere between $0$ and $1$ is it larger than $\frac1{256}$. The area is $0.00126\dots$
:::

::drills test

::live ana-integral/stairs

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find an area, guess a function with the given slope. The product rule and the chain rule, read backwards, turn one area into another.
- For a continuous function on a closed rectangle the order of two integrations does not matter.
- The bell $e^{-x^2}$ has no simple formula for its area up to $x$. But the product of two bells is round, and so the whole area is $\sqrt\pi$.
- If a function never rises and is not negative, the sum of its values at $1, 2, \dots, n$ is at least the area under its curve from $1$ to $n$, and larger by at most the first value. So the infinite sum has a value exactly if these areas stay below a bound.
- An area can be known exactly even if no formula gives a function with that slope. For the bell it helped to cut in another direction.
:::

## Problems

:::write mirror proof | In the mirror
Let $s \ge 0$. Calculate

$$\int_0^{\pi/2}\frac{(\sin x)^s}{(\sin x)^s + (\cos x)^s}\,dx .$$

(For $s = 0$ let every power be $1$.) Begin with $s = 0$ and with $s = 2$. What do you suspect?
+++ hint
What becomes of the area if one looks at it in a mirror, that is, with $\frac\pi2 - x$ in the place of $x$?
+++
It is $\frac\pi4$ for every $s$. In the mirror the sine and the cosine change places, and the area stays the same. So the integral is also $\int_0^{\pi/2}\frac{(\cos x)^s}{(\sin x)^s + (\cos x)^s}dx$. Add the two. The sum of the functions is $1$, and so the sum of the two equal areas is $\frac\pi2$. ([The problem on its own](/atom/x.ana.integral.mirror).)
:::

:::write logs proof | On the edge
1. For which numbers $p > 0$ does $\frac1{2(\ln 2)^p} + \frac1{3(\ln 3)^p} + \frac1{4(\ln 4)^p} + \cdots$ have a value?
2. The condition that $f$ never rises cannot be left out. Find a continuous function $f \ge 0$ with $f(n) = 1$ for all $n = 1, 2, 3, \dots$ for which all areas $\int_1^n f(x)\,dx$ stay below $1$.
+++ hint
What is the slope of $\ln(\ln x)$?
+++
1. For $p > 1$. The function $\frac1{x(\ln x)^p}$ falls for $x \ge 2$ and is positive. (The test works as well if one begins at $2$.) With $t = \ln x$ the area from $2$ to $n$ becomes $\int_{\ln 2}^{\ln n}t^{-p}dt$. For $p > 1$ it is less than $\frac{(\ln 2)^{1 - p}}{p - 1}$. For $p = 1$ it is $\ln(\ln n) - \ln(\ln 2)$, and this passes every bound, though very slowly. For $p < 1$ the terms with $n \ge 3$ are larger than for $p = 1$.
2. Let $f$ be $0$ but for a narrow peak of the height $1$ over each $n$, a triangle with $n$ in the middle of its base, which has the width $2^{-n}$. Its area is $\frac12 \cdot 2^{-n}$. All of them together have less than $1$. The areas stay bounded, and the sum $1 + 1 + 1 + \cdots$ does not.
:::
