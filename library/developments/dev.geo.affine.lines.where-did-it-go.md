---
id: dev.geo.affine.lines.where-did-it-go
title: Must a map that keeps straight lines be linear?
status: draft
commission: the reading "maps-that-keep-lines" of the inquiry "affine" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.affine.lines.where-did-it-go/checks/
mathematics: dev.geo.affine.lines.where-did-it-go/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Last night somebody rearranged all the points of the plane. No point was lost, and no two points were put in the same place. We are told only one thing about the new order: the points of every straight line form a straight line again.

We are not told that points which were close together are still close together. The points of a line may have been thrown about on the new line in any order.

[Three points have been found again.][^found] The point $A = (0, 0)$ is now at $A'$, the point $B = (1, 0)$ at $B'$, and the point $C = (0, 1)$ at $C'$.

[^found]: ![found]
  Left the old plane, right the new one. Where is the hollow point now?

:::write guess line
Where is the point $(\sqrt 2, 0)$ now? Can one know it at all? Guess in one line.
:::

## Parallels, although nobody promised them

The point must be somewhere on the line $A'B'$, for lines went to lines. That is all we know so far. And $C'$ is not on this line: the points of the line $AB$ fill it completely, so there was no place left for $C$. In the same way, *points that are not on one line stay so*.

Let us first look for easier points.

Two different parallel lines have no common point. After the rearrangement they still have none, because no two points were put in the same place. And two lines of a plane without a common point are parallel. So *parallel lines went to parallel lines*.

This finds the point $D = (1, 1)$. It lies on the parallel to $AB$ through $C$ and on the parallel to $AC$ through $B$. So its new place is the fourth corner of a parallelogram, $D' = B' + C' - A'$. With parallels and crossings [one can go on][^going].

[^going]: ![going]
  The parallel to $BC$ through $D$ meets the line $AB$ in $(2, 0)$. The two diagonals of the square cross in $M$, and the parallel to $AC$ through $M$ meets $AB$ in $(\frac12, 0)$.

Every step uses only lines, their common points and parallels. So every step can be repeated in the new plane. The point $(2, 0)$ is now at $A' + 2\,(B' - A')$, and $(\frac12, 0)$ is now in the middle between $A'$ and $B'$.

::drills fourth

In this way we find sums. Write the new place of the point $A + v$ as

$$f(A + v) = A' + g(v) .$$

If $v$ and $w$ have different directions, so that neither is a multiple of the other, then $A + v + w$ is the fourth corner of a parallelogram, and so

$$g(v + w) = g(v) + g(w) .$$

For vectors with the same direction there is no parallelogram, but the equation is still true. This is the exercise "Sums in one direction" below.

## One rule for all directions

And multiples? The line through $A$ with the direction $v$ goes to the line through $A'$ with the direction $g(v)$. So $g(xv)$ is a multiple of $g(v)$, and we can write

$$g(xv) = \sigma(x)\, g(v)$$

with a number $\sigma(x)$. It takes every value exactly once, for the points of the old line fill the new one. We know that $\sigma(2) = 2$ and $\sigma(\frac12) = \frac12$. In the end we want to know $\sigma(\sqrt 2)$.

Does the rule $\sigma$ depend on the direction? Take $v$ and $w$ with different directions, and $x \neq 0$. The line through $A + xv$ and $A + xw$ [is parallel][^same] to the line through $A + v$ and $A + w$. This is still so after the rearrangement. So the same number stands in front of $g(v)$ and of $g(w)$. If $v$ and $w$ have the same direction, compare both with a vector in a third one. *There is one rule $\sigma$ for the whole plane.*

[^same]: ![same]
  Equal ratios give parallel lines, and in the new plane parallel lines give equal ratios. The theorem of Thales says both.

Now calculate. From $g(xv + yv) = g(xv) + g(yv)$ and from $g(x\,(yv)) = \sigma(x)\, g(yv)$ we get

$$\sigma(x + y) = \sigma(x) + \sigma(y) , \qquad \sigma(xy) = \sigma(x)\, \sigma(y) .$$

A bijection $\sigma$ of a field to itself with these two properties is called an *automorphism* of the field. So the question about the plane has become a question about numbers: *which automorphisms do the real numbers have?*

## Where is the square root of two?

From $\sigma(1) = 1$ we get $\sigma(2) = 1 + 1 = 2$, and in the same way $\sigma(m) = m$ for every whole number $m$. For a fraction we have $n \cdot \sigma(\frac mn) = \sigma(m) = m$. So $\sigma(r) = r$ for every rational number $r$. For $\sqrt 2$ we know an equation:

$$\sigma(\sqrt 2)^2 = \sigma(\sqrt 2 \cdot \sqrt 2) = \sigma(2) = 2 .$$

:::pause
So $\sigma(\sqrt 2)$ is $\sqrt 2$ or $-\sqrt 2$. Can you exclude one of the two?
+++
The number $\sqrt 2$ is positive, so it is itself a square: $\sqrt 2 = s^2$ with a real number $s \neq 0$. Then $\sigma(\sqrt 2) = \sigma(s)^2$ is a square, too, and so it is not negative. It is $\sqrt 2$.
:::

So the point is found. It is at $A' + \sqrt 2\,(B' - A')$, exactly where a ruler would have put it.

The same trick works for all numbers at once. A positive number is a square, so $\sigma$ sends positive numbers to positive numbers. If $a < b$, then $b - a$ is positive, and $\sigma(a) < \sigma(b)$. Hence $\sigma$ respects the order, although nobody had said a word about order. And it leaves all rational numbers where they are. Suppose that $\sigma(a) \neq a$ for some $a$. Then there is a rational number $r$ between $a$ and $\sigma(a)$. If $a < r < \sigma(a)$, then $\sigma(a) < \sigma(r) = r$, and this is a contradiction. The case $\sigma(a) < r < a$ is no different. So *the real numbers have only one automorphism, the identity*.

With this all points are found. The point $(x, y)$ is now at

$$A' + x\,(B' - A') + y\,(C' - A') .$$

A map of this form is called [affine][^affine]. So the answer to the question at the top is yes, if one also allows a shift. What was close together is still close together, midpoints are still midpoints, and three points that are not on one line tell everything.

[^affine]: An affine map satisfies $f(P + v) = f(P) + L(v)$ with a linear map $L$. That three points that are not on one line decide it is the theme of [another page](/read/dev.geo.affine.determined.three-points).

## Numbers that can move

Where did we use that the numbers are real? Only at the end: positive numbers were squares, and between two numbers there was a rational one. Now take fewer numbers. The numbers $a + b\sqrt 2$ with rational $a$ and $b$ form a field. In it $2$ has a square root, but $\sqrt 2$ is not a square: from $(a + b\sqrt 2)^2 = \sqrt 2$ we would get $a^2 + 2b^2 = 0$, and so $a = b = 0$. And now nothing excludes the other sign. The map

$$\sigma(a + b\sqrt 2) = a - b\sqrt 2$$

respects sums and products, and it is its own inverse.

Take the plane of all points $(x, y)$ with coordinates in this field, and send $(x, y)$ to $(\sigma(x), \sigma(y))$. The points with $y = mx + c$ go to the points with $y = \sigma(m)\,x + \sigma(c)$, and those with $x = c$ to those with $x = \sigma(c)$. So every line goes to a line. The points $A$, $B$ and $C$ stay where they are, and so does every point with rational coordinates. But $(\sqrt 2, 0)$ goes to $(-\sqrt 2, 0)$. And what was close together [is torn apart][^torn]. The number $(\sqrt 2 - 1)^n$ is as near to $0$ as we like if $n$ is large. Its image is $(-\sqrt 2 - 1)^n$, and this is as far away as we like.

[^torn]: ![torn]
  Above, some numbers $a + b\sqrt 2$ from $0$ to $1$. Below, on a smaller scale, where $\sigma$ sends them.

So such a wild rearrangement exists, and lines alone do not notice it. In the plane over the real numbers it is impossible.

The complex numbers have an automorphism that we know well: $\sigma(z) = \overline z$. So over them, too, a map can keep all lines and [not be affine](/atom/geo.affine.false-lines).

:::atom geo.affine.lines | Maps that keep lines
Let $X$ and $Y$ be affine spaces over the fields $K$ and $K'$, with the spaces of shifts $V$ and $V'$. Suppose that $\dim V \geq 2$ and that $K$ has more than two elements. Let $f \colon X \to Y$ be a bijection such that the image of every line of $X$ is a line of $Y$. Then there are a bijection $\sigma \colon K \to K'$ that respects sums and products and a map $g \colon V \to V'$ with

$$\begin{aligned} f(P + v) &= f(P) + g(v) , \\ g(v + w) &= g(v) + g(w) , \\ g(xv) &= \sigma(x)\, g(v) \end{aligned}$$

for all $P \in X$, $v, w \in V$ and $x \in K$. If $K = K'$ and the identity is the only automorphism of $K$, then $f$ is affine.
:::

The two fields must even be the same up to a new naming of the numbers. A plane over one field cannot be passed off as a plane over another, for [the lines know the numbers](/read/dev.geo.affine.coordinates.nine-players).

::drills moving

::live geo-affine/two-faces

## Why more than two numbers?

This statement is about all dimensions, and our proof was about the plane. There is one gap. In space, two lines without a common point need not be parallel. Could two parallel lines $\ell$ and $m$ go to lines that pass each other in space?

Choose $P$ on $\ell$ and $Q$ on $m$. The images of the lines $\ell$ and $PQ$ meet, so they lie in a plane $E'$. We want to show that every other point $R$ of $m$ goes into this plane. Draw a line through $R$ that [meets $\ell$ and $PQ$ in two different points][^caught]. These two go into $E'$. So the whole line does, and $R$ is caught. The images of $\ell$ and $m$ are then two lines in one plane without a common point, and so they are parallel.

[^caught]: ![caught]
  One line through $R$ meets $\ell$ and $PQ$ in two different points. The line $m$ and the two dashed lines are of no use.

Is there such a line? Three lines through $R$ in the plane of $\ell$ and $m$ are of no use: the line $m$ itself, the parallel to $PQ$, and the line through $P$. How many lines are there through a point of a plane? There is one for each slope, and the vertical one. So a fourth line exists as soon as the field has *three* numbers.

And if there are only two, $0$ and $1$ with $1 + 1 = 0$? Then a line has exactly two points, and any two points form a line. So *every* rearrangement keeps the lines, and the condition says nothing at all. The space of three dimensions has $8$ points. Exchange two of them and leave the other six in their places. This map [is not affine](/atom/geo.affine.false-eight). For among the six fixed points there are four that do not lie in one plane, and an affine map that fixes these four fixes everything. And this happens although the field with two elements has no automorphism except the identity.

:::pause yes
In the *plane* over this field there are four points. Every rearrangement of them keeps the lines. Is every one of them affine?
+++
Yes. For the proof in the plane two numbers were enough. One can also count. An affine bijection is given by the images of three points that are not on one line. In this plane no three points are on one line, so there are $4 \cdot 3 \cdot 2 = 24$ affine bijections. And there are only [$24$ rearrangements][^elsewhere] of four points.
:::

[^elsewhere]: So the group $S_4$ of all these rearrangements contains the four shifts as a normal subgroup, with exactly one shift from any point to any other. From five points on, $S_n$ has [no such subgroup](/read/dev.grp.products.point-stabiliser-normal-complement.which-n).

::drills third

:::recall guess
This was your guess about the point $(\sqrt 2, 0)$. What did you expect to need, that was not needed?
:::

:::write whole-proof proof | Sums in one direction
Let $V$ be a vector space of dimension at least $2$ over a field, and let $g \colon V \to V$ be a map with $g(0) = 0$. Suppose that $g(v + w) = g(v) + g(w)$ whenever $v$ and $w$ are linearly independent. Prove that $g(v + w) = g(v) + g(w)$ for all $v$ and $w$.
+++ hint
There is a vector $u$ that is not a multiple of $v$. Make a detour.
+++ hint
Calculate $g(v + w + u)$ in two ways. Which pairs are linearly independent?
+++
If $v = 0$ or $w = 0$, the equation holds because $g(0) = 0$. So let $v$ and $w$ be linearly dependent and both different from $0$. Then $w$ is a multiple of $v$, and $v$ is one of $w$. As the dimension is at least $2$, there is a vector $u$ that is not a multiple of $v$.

*First way.* The vectors $w$ and $u$ are linearly independent. So are $v$ and $w + u$, for otherwise $u$ would be a multiple of $v$. Hence
$$g(v + (w + u)) = g(v) + g(w + u) = g(v) + g(w) + g(u) .$$

*Second way.* If $v + w \neq 0$, then $v + w$ and $u$ are linearly independent, and $g((v + w) + u) = g(v + w) + g(u)$. If $v + w = 0$, this equation holds, too, because $g(0) = 0$.

Compare the two and take away $g(u)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Look for what must survive although nobody has promised it. Here it was the parallels, then the sums, then the products.
- A question about figures can turn into a question about numbers.
- For real numbers, "positive" means "a square and not zero". So a bijection of the real numbers that respects sums and products respects the order.
- If a proof needs a third number, look at what happens when there are only two.
:::

## Problems

:::write one-line proof | Only one line
What happens in dimension $1$? Let $f \colon \mathbb R \to \mathbb R$ be a bijection. The space $\mathbb R$ has only one line, and $f$ sends it to itself.

1. Give such an $f$ that is not affine.
2. At which place does the proof above break down?
3. Suppose now that $f$ also respects midpoints, $f(\frac{x + y}{2}) = \frac{f(x) + f(y)}{2}$, and that $f(x) < f(y)$ for $x < y$. Show that $f$ is affine.
+++ hint
For the third part, first make $f(0) = 0$ and $f(1) = 1$ by an affine change. Which numbers does $f$ then leave in their places?
+++
1. For example $f(x) = x^3$. It is a bijection, and it is not of the form $ax + b$.

2. There are no two vectors with different directions, so there are no parallelograms. Already the equation $g(v + w) = g(v) + g(w)$ can fail. For $f(x) = x^3$ and $A = 0$ it would say $(v + w)^3 = v^3 + w^3$.

3. Let $h(x) = \dfrac{f(x) - f(0)}{f(1) - f(0)}$. The denominator is positive. So $h$ respects midpoints and the order, too, and $h(0) = 0$, $h(1) = 1$. From $h(\frac{x + 0}{2}) = \frac{h(x)}{2}$ and $h(\frac{x + y}{2}) = \frac{h(x) + h(y)}{2}$ we get $h(x + y) = h(x) + h(y)$. So $h(m) = m$ for whole numbers $m$, and $n \cdot h(\frac mn) = h(m) = m$. Hence $h(r) = r$ for all rational numbers $r$. As $h$ respects the order, a rational number between $a$ and $h(a)$ would again give a contradiction. So $h(a) = a$ for all $a$, and $f(x) = f(0) + (f(1) - f(0))\,x$.
:::

:::write two-clocks proof | Two observers
Ada and Bo watch the same events on a long straight road. Ada writes down for each event its time $t$ and its place $x$, and Bo writes down $t'$ and $x'$ with a clock and a ruler of their own. Each pair of real numbers belongs to exactly one event, for Ada and also for Bo. A body that moves uniformly makes a straight line in Ada's plane. Suppose that every straight line of Ada's plane is a straight line in Bo's plane.

1. Which form do the formulas for $t'$ and $x'$ have? Ada looks at Bo's clock from a body that moves uniformly. Why does its reading $t'$ change by equal amounts in equal intervals of $t$, although nobody has assumed this?
2. The event $t = 0$, $x = 0$ has $t' = 0$, $x' = 0$ for Bo. Light moves with the speed $1$ for both of them. Suppose also that they agree on its two directions: the line $x = t$ becomes the line $x' = t'$, and $x = -t$ becomes $x' = -t'$. Show that there are numbers $a, b \neq 0$ with
$$t' + x' = a\,(t + x) , \qquad t' - x' = b\,(t - x) .$$
3. When is $t'^2 - x'^2 = t^2 - x^2$ for all events?
4. Suppose that this is so, and that $a > 0$. Bo is always at $x' = 0$. With which velocity does Bo move for Ada?
+++ hint
The second part becomes short in the coordinates $p = t + x$ and $q = t - x$.
+++
1. The change from $(t, x)$ to $(t', x')$ is a bijection of the real plane that sends lines to lines. So it is affine: $t'$ and $x'$ are expressions of the first degree in $t$ and $x$. For a body that moves uniformly $x = vt + c$ with fixed numbers $v$ and $c$. Put this in: $t' = kt + m$ with fixed numbers $k$ and $m$. So in equal intervals of $t$ the reading changes by equal amounts. (Nothing said so far excludes $k = 0$ for some body.)

2. Because the event $(0, 0)$ stays, there are no constant terms. Put $p = t + x$, $q = t - x$, and $p' = t' + x'$, $q' = t' - x'$. Then $p' = ap + cq$ and $q' = dp + bq$ with some numbers $a, b, c, d$. The line $x = -t$ is $p = 0$, and it becomes $p' = 0$. So $cq = 0$ for all $q$, and $c = 0$. In the same way $d = 0$. As the map is a bijection, $a$ and $b$ are not $0$.

3. We have $t'^2 - x'^2 = p'q' = ab\,pq = ab\,(t^2 - x^2)$. So this holds for all events exactly when $ab = 1$.

4. Now $b = \frac1a$. Bo is at $x' = 0$, so $p' = q'$, and $a\,(t + x) = \frac1a\,(t - x)$. This gives
$$x = \frac{1 - a^2}{1 + a^2}\; t .$$
The velocity is $\dfrac{1 - a^2}{1 + a^2}$. It always lies between $-1$ and $1$, so Bo is slower than light. For $b = \frac1a$ and $a > 0$ the formulas of the second part are those of Lorentz, on which the special theory of relativity rests.
:::
