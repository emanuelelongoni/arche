---
id: dev.ana.linearise.level-point.every-line-goes-up
title: What does the second derivative decide?
status: draft
commission: the reading "what-second-derivative-decide" of the inquiry "second-order" in docs/proposals/levels
checks: dev.ana.linearise.level-point.every-line-goes-up/checks/
mathematics: dev.ana.linearise.level-point.every-line-goes-up/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

You stand in the fog, at a place where the ground is level. You want to know whether you are at the bottom of a hollow. So you lay a straight line through the place where you stand, and walk a little along it, forwards and backwards. The ground rises on both sides. You come back, turn a little, and try another line. It rises on both sides again.

You try every direction, and each time the ground rises on both sides.

:::write guess line
Are you at the bottom of a hollow?
:::

::live ana-second-order/turn

## Between two parabolas

The height in this land, at the place $(x, y)$, is

$$f(x, y) = (y - x^2)(y - 2x^2) .$$

Along the line $y = mx$ with $m \ne 0$ it is $x^2(m - x)(m - 2x)$. For small $x$ the last two factors have the same sign as $m$, so the height is positive. Along the $x$-axis it is $2x^4$, and along the $y$-axis it is $y^2$. So on each line through $(0, 0)$ the lowest place nearby is $(0, 0)$.

:::pause
Now find places as near to $(0, 0)$ as you like where the ground is lower than at $(0, 0)$.
+++
The product is negative where exactly one of its factors is negative. This is so between the two parabolas, for $x^2 < y < 2x^2$. For instance, $f\left(x, \frac32x^2\right) = -\frac14x^4$.
:::

[^between]: ![between]
  In the shaded region the ground is below zero. Each straight line through the middle avoids it for a while, but the flatter the line, the shorter the while. Only the two axes never meet it.

So you are not at the bottom of a hollow. [Between the two parabolas][^between] the ground is lower. If you walk along the curve $y = \frac32x^2$, you go down from the start.

:::atom ana.linearise.false-every-line | A false conclusion
Let $f$ be a function on the plane with continuous partial derivatives of all orders. Suppose that on every line through $(0, 0)$ it has a strict local minimum at $(0, 0)$. *Then it has a local minimum there.* This is false.
:::

What went wrong? Each line has its own hollow, and each hollow has a width. On the line $y = mx$ the height is positive up to $x = \frac m2$ and no further. If you turn the line towards the $x$-axis, this width shrinks to nothing. No single width serves for all directions.

*So we need a margin that all directions have in common.* This is the thought of the whole page.

::drills lines

## The formula of second order

For a function of one variable one knows what to do at a level place. One looks at the second derivative, and at $f(a + h) \approx f(a) + \frac12f''(a)h^2$. In several variables [the second derivative](/read/dev.ana.linearise.symmetric.four-corners) $D^2f(a)$ takes two steps $h$ and $k$ to a number. It is linear in each, and symmetric. For the plane one writes it as a matrix of four numbers:

$$D^2f(a)(h, h) = f_{xx}\,h_1^2 + 2f_{xy}\,h_1h_2 + f_{yy}\,h_2^2 .$$

:::atom ana.linearise.second-order | Up to second order
Let $f$ be a real function that is differentiable on an open set of $\mathbb R^n$, or of any normed space, and let $Df$ be differentiable at the point $a$. Then
$$f(a + h) = f(a) + Df(a)h + \tfrac12D^2f(a)(h, h) + r(h),$$
where $\dfrac{r(h)}{|h|^2} \to 0$ for $h \to 0$.
:::

It is tempting to prove this on each line separately, with the formula in one variable. But we have just been warned. The error must be small in all directions *at the same time*.

:::pause
Let $r(h)$ be the error. What is its derivative at $h$? How large is it at most, for small $h$? And what does [a bound for the derivative](/read/dev.ana.linearise.antiderivatives.two-altimeters) say about $r(h) - r(0)$?
+++
The derivative of $h \mapsto D^2f(a)(h, h)$ in the direction $k$ is $D^2f(a)(h, k) + D^2f(a)(k, h)$, and by the symmetry this is $2D^2f(a)(h, k)$. So
$$Dr(h)k = Df(a + h)k - Df(a)k - D^2f(a)(h, k) .$$
This says how well $Df$ is followed by its own derivative at $a$. Since $Df$ is differentiable at $a$, for each $\varepsilon > 0$ there is a $\delta > 0$ such that the norm of $Dr(h)$ is at most $\varepsilon|h|$ for $|h| < \delta$.

On the way from $0$ to $h$ the derivative of $r$ has at most the norm $\varepsilon|h|$. And $r(0) = 0$. So $|r(h)| \le \varepsilon|h| \cdot |h|$.
:::

Nothing was asked of the second derivative at other points. It need not even exist there.

## A margin for all directions

Now let $a$ be a [critical point][^critical], that is, $Df(a) = 0$. Write $q(h) = D^2f(a)(h, h)$. Then

$$f(a + h) - f(a) = \tfrac12q(h) + r(h) .$$

[^critical]: The ground is level there. A point where the ground is not level is neither a pit nor a peak.

The function $q$ is a quadratic form: if one doubles $h$, the value becomes four times as large. Suppose that $q(h) > 0$ for each $h \ne 0$. Is the right side positive for all small $h$? The error $r(h)$ is small in comparison with $|h|^2$. So we want to know that $q(h)$ is *not* small in comparison with $|h|^2$, whatever the direction is.

:::pause
Find a number $m > 0$ with $q(h) \ge m|h|^2$ for all $h$. Why is there one?
+++
Look at the unit sphere, that is, at all $h$ with $|h| = 1$. It is closed and bounded, and $q$ is continuous. So $q$ [has a least value](/atom/ana.contract.compact) $m$ there. This value is taken at some $h \ne 0$, so $m > 0$. For any $h \ne 0$ the vector $\frac h{|h|}$ lies on the sphere, and $q(h) = |h|^2\,q\!\left(\frac h{|h|}\right) \ge m|h|^2$.
:::

This is [the common margin][^sphere]. Choose $\delta$ with $|r(h)| \le \frac m4|h|^2$ for $|h| < \delta$. Then

$$f(a + h) - f(a) \ge \tfrac m2|h|^2 - \tfrac m4|h|^2 = \tfrac m4|h|^2 .$$

[^sphere]: In infinitely many dimensions the unit sphere is not compact, and the conclusion fails. The third problem has an example.

:::atom ana.linearise.level-point | The test at a level point
Let $f$ be differentiable on an open set of $\mathbb R^n$, let $Df(a) = 0$, and let $Df$ be differentiable at $a$. Let $q(h) = D^2f(a)(h, h)$.

(a) If $q(h) > 0$ for all $h \ne 0$, then $f$ has a strict local minimum at $a$.

(b) If $q(h) < 0$ for all $h \ne 0$, then $f$ has a strict local maximum at $a$.

(c) If $q$ takes a positive and a negative value, then $f$ has neither at $a$.
:::

We have proved (a). For (b) apply (a) to $-f$. For (c) one direction in which $q$ is positive and one in which it is negative are enough, and here one may look at single lines.

:::pause
Prove (c). Why is a single line enough now?
+++
Let $q(u) > 0$. Then $f(a + tu) - f(a) = \frac{t^2}2q(u) + r(tu)$, and $\frac{r(tu)}{t^2} \to 0$ for $t \to 0$. So it is positive for all small $t \ne 0$, and there are higher points as near to $a$ as we like. In the same way a direction $v$ with $q(v) < 0$ gives lower points. To *refute* a minimum, one line with lower points is enough. To *prove* one, we need all points nearby.
:::

What does the test say about our land? There $f(x, y) = y^2 - 3x^2y + 2x^4$. So $q(h) = 2h_2^2$, which is zero in the direction of the $x$-axis. There is no common margin, and the test is silent.

## Complete the square

How does one see which signs a form takes? One might look at the numbers $f_{xx}$ and $f_{yy}$. They are the second derivatives in the directions of the axes. If both are positive, is the point a pit?

:::pause
Take $q(x, y) = x^2 + 4xy + y^2$. Is it positive everywhere except at $(0, 0)$?
+++
No: $q(1, -1) = -2$. One sees it if one completes the square: $q = (x + 2y)^2 - 3y^2$. The form is positive along both axes, and it is negative in some directions between them. The point is a pass.
:::

[^contours]: ![contours]
  Contour lines near a pit, near a pass, and in a level valley. The form of the first is positive in every direction. That of the second takes both signs. That of the third is nowhere negative, and zero along a line.

The same works for each form in two variables. If $a \ne 0$, then

$$ax^2 + 2bxy + cy^2 = a\left(x + \frac bay\right)^2 + \frac{ac - b^2}a\,y^2 .$$

So the number $ac - b^2$ decides [what the land looks like][^contours].

| $ac - b^2$ | the form | the level point |
| --- | --- | --- |
| positive, and $a > 0$ | positive for all $h \ne 0$ | a pit |
| positive, and $a < 0$ | negative for all $h \ne 0$ | a peak |
| negative | takes both signs | a pass |
| zero | zero along a line, or everywhere | not decided |

The third row is true also for $a = 0$: then $b \ne 0$, and $2bxy + cy^2 = y(2bx + cy)$ takes both signs.

::live ana-second-order/forms

:::atom lin.forms.definite-minors | The test by determinants
Let $A$ be a real symmetric $n \times n$ matrix, and let $d_k$ be the determinant of the $k \times k$ matrix in its upper left corner. Then $x^{\mathsf T}Ax > 0$ for all $x \ne 0$ if and only if $d_1, \dots, d_n$ are all positive.
:::

For $n = 2$ this is the first row of the table. For larger $n$ one completes one square after the other.

::drills squares

## When the form is silent

If the form is nowhere negative, but zero in some direction, then every ending is possible. Look at three functions near $(0, 0)$:

$$x^2 + y^4, \qquad x^2 - y^4, \qquad x^2 + y^3 .$$

They have the same second derivative there, the form $2x^2$. The first has a pit. The second goes down in both directions of the $y$-axis. The third goes down in one direction and up in the other. In the direction in which the form is zero, what is left beyond the second order decides. And as our first land shows, they need not decide on straight lines.

:::pause
Somebody says: “If the form is nowhere negative, then at least the point cannot be a peak.” Is this right?
+++
It is right if the form is positive in at least one direction $u$. Then $f$ is larger than $f(a)$ at points near $a$ on the line in this direction. If the form is zero everywhere, it is wrong: $-x^4 - y^4$ has a peak.
:::

## Bent coordinates

If the matrix of the second derivatives is invertible, then the test does more than decide. The function *is* then a form, if one looks at it in the right way.

:::atom top.morse.lemma | Morse’s lemma
Let $f$ have continuous partial derivatives of all orders near $0$ in $\mathbb R^n$. Let $Df(0) = 0$, and let the matrix of the second derivatives at $0$ be invertible. Then there are new smooth coordinates $y_1, \dots, y_n$ near $0$ in which
$$f = f(0) - y_1^2 - \cdots - y_k^2 + y_{k+1}^2 + \cdots + y_n^2 .$$
Here $k$ is the number of negative eigenvalues of this matrix.
:::

So near such a point in the plane there are only three landscapes, up to bending: $x^2 + y^2$, $-x^2 - y^2$ and $x^2 - y^2$. The proof completes squares, as we did, but with functions in the place of the numbers. We do not give it here. Our land of the beginning is not on the list.

:::recall guess
This was your guess in the fog.
:::

:::write whole-proof proof | The test, with nothing in front of you
Let $f$ be differentiable near $a \in \mathbb R^n$, let $Df(a) = 0$, and let $Df$ be differentiable at $a$. Let $D^2f(a)(h, h) > 0$ for all $h \ne 0$. Show that $f$ has a strict local minimum at $a$. You may use that $D^2f(a)$ is symmetric.
+++ hint
First the formula with an error that is small in all directions at once, and then a margin that serves for all directions.
+++
Let $q(h) = D^2f(a)(h, h)$ and $r(h) = f(a + h) - f(a) - \frac12q(h)$. By the symmetry, $Dr(h)k = Df(a + h)k - D^2f(a)(h, k)$. Since $Df(a) = 0$ and $Df$ is differentiable at $a$, for each $\varepsilon > 0$ there is $\delta > 0$ with $|Dr(h)k| \le \varepsilon|h||k|$ for $|h| < \delta$ and all $k$. For such $h$ the function $t \mapsto r(th)$ on $[0, 1]$ has slopes of at most $\varepsilon|h|^2$ in absolute value, and it is $0$ for $t = 0$. So $|r(h)| \le \varepsilon|h|^2$.

The form $q$ is continuous, and the unit sphere is closed, bounded and not empty. So $q$ has a least value $m$ on it, and $m > 0$ by assumption. Hence $q(h) \ge m|h|^2$ for all $h$.

Take $\varepsilon = \frac m4$ and the $\delta$ that belongs to it. For $0 < |h| < \delta$
$$f(a + h) - f(a) = \tfrac12q(h) + r(h) \ge \tfrac m2|h|^2 - \tfrac m4|h|^2 > 0 .$$
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- It is not enough to look along straight lines. One needs a margin that all directions have in common.
- At a level point $f(a + h) - f(a)$ is $\frac12D^2f(a)(h, h)$, with an error that is small in comparison with $|h|^2$ in all directions at once.
- If the form is positive in all directions, its least value on the unit sphere is the margin. If it takes both signs, the point is neither a pit nor a peak.
- If the form is zero in some direction and does not change its sign, look further.
:::

## Problems

:::write must proof | What a pit must have
Let $f$ be differentiable near $a \in \mathbb R^n$, let $Df$ be differentiable at $a$, and let $f$ have a local minimum at $a$. Show that $Df(a) = 0$ and $D^2f(a)(h, h) \ge 0$ for all $h$. Then find all level points of $f(x, y) = x^3 + y^3 - 3xy$, and say of each what it is.
+++ hint
For the first part suppose that it is not so, and look at one line.
+++
On the line $t \mapsto a + th$ the function $\varphi(t) = f(a + th)$ has a local minimum at $t = 0$. So $\varphi'(0) = Df(a)h = 0$, for every $h$. If $D^2f(a)(h, h) < 0$ for some $h$, then
$$f(a + th) - f(a) = \tfrac{t^2}2D^2f(a)(h, h) + r(th)$$
would be negative for all small $t \ne 0$. This contradicts the minimum.

For the example $f_x = 3x^2 - 3y$ and $f_y = 3y^2 - 3x$. At a level point $y = x^2$ and $x = y^2 = x^4$. So $x = 0$ or $x = 1$, and the points are $(0, 0)$ and $(1, 1)$. The second derivatives are $6x$, $-3$ and $6y$. At $(0, 0)$ we have $ac - b^2 = -9 < 0$, which is a pass. At $(1, 1)$ it is $36 - 9 > 0$, and $a = 6 > 0$. So this is a pit, with the value $-1$. It is not the lowest place of all, since $f(x, 0) = x^3$ falls without bound for $x \to -\infty$.
:::

:::write perimeter proof | The largest triangle
Of all triangles with the perimeter $2$, which has the largest area? By Heron’s formula the square of the area is $(1 - a)(1 - b)(1 - c)$ if the sides are $a, b, c$. Put $x = 1 - a$ and $y = 1 - b$, find the level points for $x, y > 0$ and $x + y < 1$, and decide them with the second derivative. Does this prove that the triangle is the largest? What is missing, and how can it be repaired?
+++ hint
$1 - c = a + b - 1 = 1 - x - y$.
+++
The square of the area is $f(x, y) = xy(1 - x - y)$. We have $f_x = y(1 - 2x - y)$ and $f_y = x(1 - x - 2y)$. Since $x$ and $y$ are positive, $2x + y = 1$ and $x + 2y = 1$, so $x = y = \frac13$, and $a = b = c = \frac23$.

The second derivatives at this point are $f_{xx} = -2y = -\frac23$, $f_{yy} = -2x = -\frac23$ and $f_{xy} = 1 - 2x - 2y = -\frac13$. So $ac - b^2 = \frac49 - \frac19 > 0$, and the first number is negative. This is a strict local maximum. But the test speaks only about points nearby.

To repair it, look at the closed triangle $x \ge 0$, $y \ge 0$, $x + y \le 1$. It is closed and bounded, so $f$ has a largest value on it. On the border $f = 0$, and inside $f > 0$. So the largest value is taken inside, at a level point, and there is only one. The largest triangle is the one with three equal sides. We did not need the second derivative.
:::

:::write endless proof | Infinitely many directions
Let $H$ be the space of all sequences $x = (x_1, x_2, \dots)$ of real numbers with $|x|^2 = \sum x_n^2 < \infty$, and let
$$f(x) = \sum_{n=1}^\infty\left(\frac{x_n^2}n - x_n^3\right) .$$
Show that $Df(0) = 0$ and $D^2f(0)(h, h) > 0$ for all $h \ne 0$, but that $f$ has no local minimum at $0$. Which step of our proof fails?
+++ hint
Look at multiples of the sequence $e_n$ that is $1$ at the place $n$ and $0$ elsewhere.
+++
The series converges, since $|x_n|^3 \le |x|\,x_n^2$. For $x, k \in H$ we get
$$f(x + k) - f(x) = \sum_n\left(\frac{2x_n}n - 3x_n^2\right)k_n + \sum_n\left(\frac{k_n^2}n - 3x_nk_n^2 - k_n^3\right) .$$
The last sum is at most $(1 + 3|x| + |k|)\,|k|^2$ in absolute value. So $f$ is differentiable, and $Df(x)k = \sum\left(\frac{2x_n}n - 3x_n^2\right)k_n$. In particular $Df(0) = 0$. The part $\sum 3x_n^2k_n$ is at most $3|x|^2|k|$, so $Df$ is differentiable at $0$ with $D^2f(0)(h, k) = \sum\frac{2h_nk_n}n$. For $h \ne 0$ we have $D^2f(0)(h, h) = 2\sum\frac{h_n^2}n > 0$.

But $f\left(\frac2n e_n\right) = \frac4{n^3} - \frac8{n^3} = -\frac4{n^3} < 0$, and $\left|\frac2ne_n\right| = \frac2n \to 0$. So $0$ is no local minimum.

On the unit sphere the form takes the value $\frac2n$ at $e_n$. So it is positive everywhere on the sphere, and there is no margin $m > 0$. The sphere is closed and bounded, but in this space that is not enough for a least value.
:::
