---
id: dev.ana.complex.cauchy-riemann.square-every-point
title: What does complex differentiability say about directions?
status: draft
commission: the reading "what-complex-differentiability-say-about" of the inquiry "holomorphic" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.complex.cauchy-riemann.square-every-point/checks/
mathematics: dev.ana.complex.cauchy-riemann.square-every-point/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Square every point of the plane. Of course this needs complex numbers: the point $(x, y)$ is $z = x + iy$, and it goes to $z^2$.

What becomes of [two straight lines][^lines]? The points $1 + iy$ go to $1 - y^2 + 2iy$. The points $x + i$ go to $x^2 - 1 + 2ix$. Two parabolas, one open to the left and one to the right.

[^lines]: ![lines]
  Above the two lines, below their squares. Each mark below shows the square of the point or points with the same mark above.

The two lines cross at a right angle, in $1 + i$. So do the parabolas, in $(1 + i)^2 = 2i$. But the parabolas cross a second time, in $-2i$. There the angle is a right one again. And yet there the two lines have nothing to do with each other.

:::write guess line
Which point of the first line goes to $-2i$, and which point of the second? Is the right angle at $-2i$ luck?
:::

## A step becomes a step

Stand at $z$ and take a small step $h$, in any direction. The square moves from $z^2$ to

$$(z + h)^2 = z^2 + 2z\,h + h^2 .$$

If $h$ is small, $h^2$ is much smaller. So nearly, the step $h$ becomes the step $2zh$. It is multiplied by one number, $2z$, whatever its direction is. And what does it mean to multiply all arrows by one number $c \ne 0$? [All are turned by the same angle][^turn], and all are stretched by the same factor $|c|$. Then two arrows at a right angle stay at a right angle.

[^turn]: For $c = |c|e^{it}$ this is the turn by $t$ and the stretch by $|c|$. For $c = i$ it is the quarter turn to the left. [What can one do in a space whose points are maps?](/read/dev.ana.operators.exponential.carousel)

:::pause
Now look at $-2i$. Let a point run upwards along the first line and another one to the right along the second, both with speed $1$. With which velocities do their squares pass through $-2i$? Why is the angle a right one?
+++
$1 - i$ lies on the first line and $-1 + i$ on the second, and both have the square $-2i$. In a short time $t$ the first point makes the step $h = it$ from $1 - i$, and its square makes the step $2(1 - i)\,it + h^2$. Here $h^2 = -t^2$. Divide by $t$ and let $t$ go to $0$: the square has the velocity $2(1 - i)\,i = 2 + 2i$. In the same way the second point has the velocity $1$, and its square the velocity $2(-1 + i) = -2 + 2i$. This is $i(2 + 2i)$, a quarter turn further.
:::

:::recall guess
It is not luck. We have $(-z)^2 = z^2$, so a half turn of the plane about $0$ changes nothing in the squares. It carries the second line to the line of all $x - i$, and *this* line does meet the first one, in $1 - i$, at a right angle.
:::

::proofs two-reasons

Squaring is one example. Let $f$ be a function with complex numbers as values that is defined at least on a small disc around $z$. Then we may ask if small steps from $z$ are nearly multiplied by one number. If so, this number is

$$f'(z) = \lim_{h \to 0}\frac{f(z + h) - f(z)}h ,$$

where $h$ comes to $0$ through complex numbers, from all sides and in any way it likes. It is called the *complex derivative* of $f$ at $z$. The formula is the one from the line. So the rules for sums, products, quotients and composites stay, with the same proofs.

:::pause no
Has $f(z) = \bar z$, the reflection in the real axis, a complex derivative at some point?
+++
The quotient is $\frac{\bar h}h$. For real $h$ it is $1$, and for $h = it$ with real $t$ it is $\frac{-it}{it} = -1$. So there is no limit, at no point.
:::

This is strange. A reflection is as harmless as a map can be. It is even linear, so as a map of the plane it [is its own derivative][^derivative]. What does the complex derivative want, that a reflection does not have?

[^derivative]: The derivative of a map of the plane at a point is a linear map that gives the change for small steps, up to an error that is small in comparison with the step. [What takes the place of the slope?](/read/dev.ana.linearise.derivative.step-that-vanished) *Linear* here means: compatible with sums and with real factors.

## Two arrows

To see this, take apart *all* linear maps of the plane. We know two kinds. One can multiply $h$ by a number $a$. Or one can reflect first, and then multiply by a number $b$. Now add the two results.

:::atom ana.plane.two-parts | Every linear map of the plane has two parts
Let $A : \mathbb C \to \mathbb C$ be linear over the *real* numbers. There are exactly one $a$ and exactly one $b$ in $\mathbb C$ with

$$A(h) = ah + b\bar h \qquad\text{for all } h .$$

- $A(ih) = i\,A(h)$ holds for all $h$ if and only if $b = 0$.
- If $h$ runs through the circle $|h| = 1$, the greatest value of $|A(h)|$ is $|a| + |b|$, and the least is $\bigl||a| - |b|\bigr|$.
:::

Think of $h$ as running round the circle, to the left, and let $a$ and $b$ both be different from $0$. [The arrow $ah$ turns along with $h$][^ellipse], by the same angle in the same time. The arrow $b\bar h$ turns just as fast the other way. Their sum draws an ellipse. Somewhere the two arrows point in the same direction. A quarter of a round later each has made a quarter turn, but in opposite senses, so now they point in opposite directions. There are the two half axes. If $|a| = |b|$, the shorter one is $0$, and the ellipse is pressed flat to a segment. (If only one of the two numbers is $0$, the other arrow draws a circle. If both are $0$, only a point is left.)

[^ellipse]: ![ellipse]
  Here $|a| = 2|b|$. For some points of the circle: first the arrow $ah$, which ends on the thin circle, and then the arrow $b\bar h$, in red. The ends lie on an ellipse.

:::pause
Let $A$ stretch the plane by $2$ in the direction of the real axis and leave the direction of the imaginary axis alone, so $A(x + iy) = 2x + iy$. Find $a$ and $b$.
+++
We have $x = \frac{h + \bar h}2$ and $iy = \frac{h - \bar h}2$. So $A(h) = h + \bar h + \frac{h - \bar h}2 = \frac32h + \frac12\bar h$. The half axes are $\frac32 + \frac12 = 2$ and $\frac32 - \frac12 = 1$, as it must be.
:::

:::write parts proof | Why there are two parts
1. Let $A$ be linear over the real numbers. Express $a$ and $b$ by $A(1)$ and $A(i)$, and show that then $A(h) = ah + b\bar h$ for all $h$.
2. Show that there is no other choice of $a$ and $b$.
3. Show that $A(ih) = iA(h)$ for all $h$ if and only if $b = 0$.
+++ hint
$h = x + iy$ gives $A(h) = xA(1) + yA(i)$. What do $x$ and $y$ look like, written with $h$ and $\bar h$?
+++
1. $x = \frac{h + \bar h}2$ and $y = \frac{h - \bar h}{2i}$. Put this into $xA(1) + yA(i)$ and collect. As $\frac1i = -i$, this gives

$$\begin{aligned}a &= \tfrac12\bigl(A(1) - iA(i)\bigr) ,\\ b &= \tfrac12\bigl(A(1) + iA(i)\bigr) .\end{aligned}$$

2. If $A(h) = ah + b\bar h$ for all $h$, then $A(1) = a + b$ and $-iA(i) = a - b$. Add and subtract: $a$ and $b$ are the numbers above.
3. $A(ih) = iah - ib\bar h$ and $iA(h) = iah + ib\bar h$. For $h = 1$ these agree only if $b = 0$. And if $b = 0$, they agree for all $h$.
:::

::drills parts

::live ana-complex/two-arrows

## One of them must go

Now let $f$ be differentiable at $z$ as a map of the plane. Then a small step $h$ becomes nearly $ah + b\bar h$, with two numbers $a$ and $b$ that depend on $z$. The number $f'(z)$ exists exactly when this is $ch$, with one number $c$ for all $h$. By what we have just seen, this means that [the second arrow is missing][^names]: $b = 0$, and then $f'(z) = a$. Conversely, if $f'(z)$ exists, then $h$ becomes $f'(z)h$ up to an error that is small in comparison with $h$. So $f$ is then differentiable as a map of the plane, and $b = 0$.

[^names]: Many write $\frac{\partial f}{\partial z}$ for $a$ and $\frac{\partial f}{\partial\bar z}$ for $b$. These are names. One does not differentiate "with $\bar z$ fixed", for if $\bar z$ is fixed, so is $z$.

How does one see this in a formula with $x$ and $y$? The step $1$ goes to the partial derivative $\partial_xf$, the step $i$ goes to $\partial_yf$. By the formula for $b$ we need $\partial_xf + i\,\partial_yf = 0$, and this is the same as

$$\partial_yf = i\,\partial_xf .$$

*What the derivative does to a step upwards is what it does to a step to the right, turned by a quarter.* So it treats all directions alike. If we write $f = u + iv$ with real $u$ and $v$, this is a pair of equations.

:::atom ana.complex.cauchy-riemann | The equations of Cauchy and Riemann
Let $f = u + iv$ be a function on an open part of $\mathbb C$, and let $z$ be a point there. The complex derivative $f'(z)$ exists if and only if $f$ is differentiable at $z$ as a map of the plane and at $z$

$$\partial_xu = \partial_yv, \qquad \partial_yu = -\partial_xv .$$

Then $f'(z) = \partial_xu + i\,\partial_xv$.
:::

:::pause
Let $f(x + iy) = e^x(\cos y + i\sin y)$. Has it a complex derivative, and which one?
+++
$\partial_xf = f$, and $\partial_yf = e^x(-\sin y + i\cos y) = i\,f$. So $\partial_yf = i\,\partial_xf$ everywhere. The partial derivatives are continuous, so [$f$ is differentiable as a map of the plane](/read/dev.ana.linearise.partials.fog-on-the-mountain). Hence $f'(z) = f(z)$ for all $z$. Which function could it be, that is its own derivative and has the value $1$ at $0$?
:::

If a formula is written with $z$ and $\bar z$, one need not go back to $x$ and $y$. Take the step and collect. For $f(z) = z^2\bar z$:

$$(z + h)^2(\bar z + \bar h) = z^2\bar z + 2z\bar z\,h + z^2\,\bar h + \cdots$$

The dots contain only products of two or three small factors. So $b = z^2$, and this is $0$ only for $z = 0$.

:::pause
At which points has $f(z) = |z|^2$ a complex derivative?
+++
$|z|^2 = z\bar z$, and $(z + h)(\bar z + \bar h) = z\bar z + \bar z\,h + z\,\bar h + h\bar h$. So $b = z$. There is a complex derivative at $0$ only, and it is $0$.
:::

At a single point a complex derivative is thus not worth much. The good notion asks for more. A function on an [open][^open] set $U$ of the plane is called *holomorphic* if it has a complex derivative at every point of $U$.

[^open]: A set is open if around each of its points a small disc lies in it. So one can take a step in every direction. [What surrounds a point?](/read/dev.top.nearness.axioms.all-around)

## Only two directions

The two equations compare a step to the right with a step upwards. Why not be satisfied with these two?

:::atom ana.plane.false-axes | Are the two equations enough?
Let $f = u + iv$ be continuous on the whole plane. Let the four partial derivatives of $u$ and $v$ exist at $0$ and satisfy both equations there. Then $f'(0)$ exists.
:::

:::pause no
Test it with $f(z) = \frac{z^5}{|z|^4}$ and $f(0) = 0$. What happens to a step $h$ on an axis? And to a step in the direction $e^{i\theta}$?
+++
For $h = re^{i\theta}$ with $r > 0$ we get $f(h) = re^{5i\theta}$, so the quotient $\frac{f(h) - f(0)}h$ is $e^{4i\theta}$. On both axes this is $1$. So $\partial_xf = 1$ and $\partial_yf = i$ at $0$, and the equations hold. But for $\theta = 45°$ the quotient is $-1$, however small $r$ is. There is no limit. And the function is continuous: away from $0$ it is a quotient of continuous functions whose denominator is not $0$, and at $0$ it is continuous because $|f(z)| = |z|$.
:::

What went wrong is not the complex part. This function is not differentiable at $0$ even as a map of the plane. For every real $t > 0$ the steps $t$ and $it$ go to themselves, and the step $t(1 + i)$ goes to $-t(1 + i)$. Divide by $t$: a derivative at $0$ would have to take $1$ to $1$, $i$ to $i$ and $1 + i$ to $-1 - i$. No linear map does this. [Two directions tell all only of a linear map][^fog]. That is why the theorem asks for a derivative in the plane first.

[^fog]: Usually this costs nothing. If the partial derivatives exist near a point and are continuous there, the derivative exists. [Is it enough to know how a map changes along the axes?](/read/dev.ana.linearise.partials.fog-on-the-mountain)

::drills equations

## Angles

Let two paths go through $z$, with velocities $p$ and $q$ at $z$, both not $0$. If $f'(z)$ exists, then the images go through $f(z)$ with the velocities $f'(z)p$ and $f'(z)q$. If $f'(z) \ne 0$, both have been turned by the same angle. So *a holomorphic function keeps the angle between two paths, and its sense, at every point where its derivative is not $0$.*

[Look at a net][^net] of small squares under $f(x + iy) = e^x(\cos y + i\sin y)$. The derivative is never $0$. A vertical line is wound round a circle. A horizontal line goes to a ray from $0$, without the point $0$ itself. And every circle about $0$ meets every ray from $0$ at a right angle.

[^net]: ![net]
  A net of squares and its image under $e^z$. The squares become nearly squares again, of different sizes. In red one square and its image, with the same corner marked. The small circle is $0$.

:::pause
What does $f(z) = z^2$ do with the angles at $0$, where the derivative is $0$?
+++
$re^{i\theta}$ goes to $r^2e^{2i\theta}$. So if one must turn the first of two rays by $\theta$ to reach the second, one must turn the image of the first by $2\theta$. The two axes, which cross at a right angle, are folded onto one line: the real axis goes to the positive half and the imaginary axis to the negative half.
:::

::live ana-complex/near

## Sums of powers

Where do holomorphic functions come from? $z$ is one, with the derivative $1$, and so are constants, with the derivative $0$. Products and sums give all polynomials, and $(z^k)' = kz^{k - 1}$ for $k \ge 1$ as on the line. Now let us be bold and add infinitely many terms.

:::atom ana.complex.power-series | Power series
Let $f(z) = a_0 + a_1z + a_2z^2 + \cdots$ converge for all $z$ with $|z| < R$. (It may be that $R = \infty$.) Then $f$ is holomorphic in this disc, and

$$f'(z) = a_1 + 2a_2z + 3a_3z^2 + \cdots$$

there. So $f$ has derivatives of all orders in the disc.
:::

[On the line we did this already][^line], but the proof walked along an interval from one point to the next. Here $h$ comes from all sides, so we look directly at the error. It must be small for *all* terms together.

[^line]: [When may one differentiate a series term by term?](/read/dev.ana.exchange.derivative.stairs-and-diagonal) That a power series has a disc in which it converges, and how one finds the radius: [What does a power series do at its border?](/read/dev.ana.series.abel.fading-weights)

:::write termwise proof | All errors together
Let $|z| < s < r < R$, and let $h \ne 0$ be so small that $|z + h| \le s$.

1. Show for $w = z + h$ that $\frac{w^k - z^k}h$ is the sum of the $k$ products $w^jz^{k - 1 - j}$ with $j = 0, \dots, k - 1$.
2. Show that this sum differs from $kz^{k - 1}$ by at most $|h|\,k^2s^{k - 2}$, for $k \ge 2$.
3. Conclude. Why does the sum of all $|a_k|\,k^2s^{k - 2}$ exist?
+++ hint
For the second part compare each product with $z^jz^{k - 1 - j}$, and use the first part for $w^j - z^j$. For the third part: the terms $a_kr^k$ are bounded.
+++
1. Multiply the sum by $w - z = h$. All terms cancel except $w^k$ and $-z^k$.
2. The $j$-th product differs from $z^{k - 1}$ by $(w^j - z^j)z^{k - 1 - j}$. By the first part $w^j - z^j$ is $h$ times a sum of $j$ products, each of absolute value at most $s^{j - 1}$. So the difference is at most $j\,|h|\,s^{j - 1}s^{k - 1 - j} = j\,|h|\,s^{k - 2}$. The sum over $j$ is at most $k^2|h|\,s^{k - 2}$.
3. As the series converges at $r$, there is a $C$ with $|a_k|r^k \le C$ for all $k$. So $|a_k|k^2s^k \le Ck^2q^k$ with $q = \frac sr < 1$, and the sum of all $k^2q^k$ is finite by the ratio test. Therefore $M = \sum|a_k|k^2s^{k - 2}$ is finite, and so is the sum of all $k|a_k|s^{k - 1}$. The quotient $\frac{f(z + h) - f(z)}h$ differs from $a_1 + 2a_2z + \cdots$ by at most $M|h|$. This tends to $0$. The derivative is a power series in the same disc, so one may go on.
:::

So $e^z = 1 + z + \frac{z^2}2 + \frac{z^3}6 + \cdots$ is holomorphic on the whole plane and is its own derivative. We have met it above: [$e^{x + iy} = e^xe^{iy}$][^exp] $= e^x(\cos y + i\sin y)$.

[^exp]: For numbers that commute the exponential of a sum is the product, and $e^{iy}$ is the turn by $y$. [What can one do in a space whose points are maps?](/read/dev.ana.operators.exponential.carousel)

For a function that is a sum of powers, the first derivative brings all others with it. Is every holomorphic function such a sum? On the line nothing like this is true. Nothing that we have seen so far speaks for it. We only know that such a function treats all directions alike.

::drills angles

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A linear map of the plane is $ah + b\bar h$. If neither number is $0$ and $h$ runs round the circle $|h| = 1$, one arrow turns with $h$ and the other against it. Their sum draws an ellipse, or a segment if both arrows are equally long.
- A complex derivative exists exactly when there is a derivative in the plane and the second arrow is missing. Then the derivative takes the step upwards to the image of the step to the right, turned by a quarter.
- Where the derivative is not $0$, angles are kept. At $0$ the function $z^2$ doubles them, if one counts the turn from one ray to the other.
- At a single point it is not enough to check two directions. It is enough if one knows that there is a derivative in the plane.
- A power series may be differentiated term by term inside its disc.
:::

## Problems

:::write one-each proof | One part for each coordinate
Which holomorphic functions on an open disc have the form $f(x + iy) = u(x) + iv(y)$, with real functions $u$ and $v$ of one variable?
+++ hint
What does the first equation compare?
+++
Exactly the functions $f(z) = az + b$ with real $a$ and complex $b$.

These have the form. Conversely let $f$ have it. The equation $\partial_xu = \partial_yv$ says $u'(x) = v'(y)$ for all points $x + iy$ of the disc. Let $x_0 + iy_0$ be the centre. With $x + iy$ also $x + iy_0$ and $x_0 + iy_0$ lie in the disc. So $u'(x) = v'(y_0) = u'(x_0)$. This is one number $a$ for all $x$. In the same way $v'(y) = a$ for all $y$. So $u(x) = ax + c$ and $v(y) = ay + d$, and $f(z) = az + (c + id)$.
:::

:::write right-angles proof | Only right angles
Let $A \ne 0$ be linear over the real numbers and map the plane to itself. Suppose that $A$ takes any two arrows at a right angle to two arrows at a right angle. (We say that $0$ is at a right angle to every arrow.)

1. Show that $A(h) = ah$ for all $h$, or $A(h) = b\bar h$ for all $h$.
2. A map of the plane is differentiable at a point, and its derivative there is not $0$. Take any two arms $p$ and $q$ at a right angle, and shrink this cross to $tp$ and $tq$ at the point. Suppose that the angle between the images of the two arms tends to a right one as $t > 0$ goes to $0$. What does this say about other angles?
+++ hint
$h$ and $ih$ are at a right angle. The arrows $p$ and $q$ are at a right angle if and only if the real part of $p\bar q$ is $0$. Let $P = ah$ and $Q = b\bar h$. What are $A(h)$ and $A(ih)$?
+++
1. With $P = ah$ and $Q = b\bar h$ we have $A(h) = P + Q$ and $A(ih) = i(P - Q)$. The product $(P + Q)\,\overline{i(P - Q)}$ is $-i\,(|P|^2 - |Q|^2 + Q\bar P - P\bar Q)$. Here $Q\bar P - P\bar Q = -2i$ times the imaginary part of $P\bar Q$. So the real part of the product is $-2$ times the imaginary part of $P\bar Q = a\bar b\,h^2$. It must be $0$ for all $h$. For $h = 1$ and $h = e^{i\pi/4}$ we get that $a\bar b$ and $i\,a\bar b$ have the imaginary part $0$. So $a\bar b = 0$, and one of the two numbers is $0$.
2. For small $t > 0$ the arms $tp$ and $tq$ of a cross become $tA(p)$ and $tA(q)$, up to errors that are small in comparison with $t$. Divide by $t$ and let $t$ go to $0$: also $A(p)$ and $A(q)$ are at a right angle. So the derivative $A$ satisfies the assumption, and it is $ah$ or $b\bar h$. In both cases $A$ keeps all angles, not only the right ones, and in the second case it reverses their sense. So for the map itself every angle between two small arms at the point is kept in the limit $t \to 0$.
:::

:::write corner proof | Water in a corner
Let $f = u + iv$ be holomorphic. The arrow $\nabla u = (\partial_xu, \partial_yu)$ is at a right angle to the contour line of $u$ through the point, and it points in the direction in which $u$ grows fastest, wherever it is not $0$.

1. Show that $\nabla v$ is $\nabla u$, turned by a quarter to the left. What does this say about the contour lines of $u$ and of $v$ where $f' \ne 0$?
2. Water flows in the corner $x \ge 0$, $y \ge 0$ between two walls. At the point $(x, y)$ it has the velocity $\nabla u$ with $u = x^2 - y^2$. Find $v$, and describe the lines along which the water flows. Does any water go through a wall?
3. The *divergence* of the velocity $(p, q)$ is $\partial_xp + \partial_yq$. We take water to have the same density everywhere and at all times. Then the divergence is $0$ wherever no water is added or taken away. Calculate it here. Can you do it for every holomorphic $f$, if second partial derivatives exist and do not depend on the order?
+++ hint
$x^2 - y^2$ is the real part of a function that you know.
+++
1. By the two equations $\nabla v = (\partial_xv, \partial_yv) = (-\partial_yu, \partial_xu)$, and this is $\nabla u$ after a quarter turn to the left. Both arrows have the length $|f'|$. Where $f' \ne 0$, the contour lines of $u$ and of $v$ cross at a right angle. So a line that always follows $\nabla u$ stays on one contour line of $v$.
2. $u$ is the real part of $z^2$, so take $v = 2xy$. The velocity is $(2x, -2y)$. Along a line of flow $v$ does not change, so the water flows on the curves on which $xy$ has a constant value. For a value that is not $0$ these are hyperbolas, and for $0$ they are the walls. The water comes down along the $y$-axis and goes away along the $x$-axis. On the wall $x = 0$ the velocity is $(0, -2y)$, and on the wall $y = 0$ it is $(2x, 0)$. So it goes along the walls, and none goes through. In the corner itself the water stands still.
3. $\partial_x(2x) + \partial_y(-2y) = 2 - 2 = 0$. In general $\partial_x\partial_xu + \partial_y\partial_yu = \partial_x\partial_yv - \partial_y\partial_xv = 0$. So every holomorphic function with this property gives a flow without sources.
:::
