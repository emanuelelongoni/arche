---
id: dev.geo.triangle.ellipse.two-nails
title: What does the derivative know about the triangle?
status: draft
commission: the reading "what-derivative-knows" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.ellipse.two-nails/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.parts.two-that-run-round, dev.geo.conics.cone.same-at-both-ends]
---

The polynomial $f(z) = z^3 - 6z - 9$ has three complex zeros. They are the corners of a triangle.

Its derivative $3z^2 - 6$ has the zeros $\sqrt2$ and $-\sqrt2$. Drive two nails into the paper there, tie the ends of a thread of length $3$ to them, and draw the ellipse with a pencil that keeps the thread tight.

*It touches all three sides of the triangle, each one exactly in the middle.*

:::write guess line | Write your guess
The derivative comes from a rule of calculation, $z^3$ becomes $3z^2$. What could it have to do with the middles of the sides?
:::

## An ellipse without a search

First, forget the polynomial. Let $a, b, c$ be three points that are not on one line. Is there an ellipse that touches the three sides of their triangle in the middles? If the triangle is equilateral, there is a circle that does it, the incircle.

:::pause
How can one use the equilateral triangle for all others?
+++
An [affine map](/read/dev.geo.affine.determined.three-points) carries the corners $1, \omega, \omega^2$ of an equilateral triangle to $a, b, c$. As $a, b, c$ are not on one line, this map is a bijection. It carries middles to middles, lines to lines, and points inside to points inside. So the image of the incircle meets each side in its middle, and everywhere else it is inside the triangle.
:::

No tangent had to be computed. But is the image of the circle an *ellipse*, a curve with two nails? For this we need the map in a good form. We have it already. [Each triangle is $g$ and two equilateral triangles](/read/dev.geo.triangle.parts.two-that-run-round) that run around in opposite directions:

$$\begin{gathered}
a = g + Q + P, \\[2pt]
b = g + \omega Q + \bar\omega P, \\[2pt]
c = g + \bar\omega Q + \omega P .
\end{gathered}$$

:::pause
Find a formula $\varphi(z)$ with $\varphi(1) = a$, $\varphi(\omega) = b$, $\varphi(\bar\omega) = c$.
+++
$\varphi(z) = g + Qz + P\bar z$. It is of the first degree in the two coordinates of $z$. From here on let $a, b, c$ run against the clock. Then $|Q| > |P|$, and $\varphi$ is a bijection: from $Qz = -P\bar z$ it follows that $|Q||z| = |P||z|$, so $z = 0$.
:::

The incircle of the triangle $1, \omega, \bar\omega$ has the radius $\frac12$. So let $z = \frac12e^{it}$ run around. Then

$$\varphi(z) - g = \tfrac12Qe^{it} + \tfrac12Pe^{-it} .$$

*This is a sum of two arrows that turn in opposite directions with the same speed.* The first has the length $\frac12|Q|$ and the second $\frac12|P|$.

::live geo-triangle/own-nails

:::pause
For $P = 0$ the second arrow is $0$, and the sum always has the length $\frac12|Q|$. Now let $P \ne 0$. When is the sum of the two arrows as long as possible, and when as short as possible? How long is it then?
+++
It is longest when both point in the same direction, with the length $A = \frac12(|Q| + |P|)$. It is shortest when they point in opposite directions, with the length $B = \frac12(|Q| - |P|)$. In between each arrow makes a quarter turn. So the longest and the shortest position are perpendicular to each other.
:::

If $P = 0$, the sum runs on a circle with the radius $\frac12|Q|$ around $0$. So the image of the incircle is the circle with this radius around $g$. Both foci are $g$, and $PQ = 0$. Now let $P \ne 0$. Measure the time from a moment in which both arrows point in the same direction $e^{i\kappa}$. After the angle $s$ they are $\frac12|Q|e^{i\kappa}e^{is}$ and $\frac12|P|e^{i\kappa}e^{-is}$. Now $e^{\pm is} = \cos s \pm i\sin s$, so the sum is

$$e^{i\kappa}\,(A\cos s + iB\sin s) .$$

This is an ellipse with the half axes $A$ and $B$, turned by $\kappa$. [Its foci](/read/dev.geo.conics.cone.same-at-both-ends) have the distance $\sqrt{A^2 - B^2}$ from the centre, on the longer axis.

:::pause
Compute $A^2 - B^2$. Then compute the square of the complex number $\sqrt{A^2 - B^2}\,e^{i\kappa}$, which leads from $g$ to a focus.
+++
$A^2 - B^2 = (A + B)(A - B) = |Q||P|$. If both arrows point in the direction $e^{i\kappa}$ at the same moment, one of them has turned forwards from the direction of $Q$ and the other one backwards from the direction of $P$ by the same angle. So $2\kappa$ is the sum of the angles of $Q$ and $P$. The square is $|Q||P|e^{2i\kappa} = QP$. For $P = 0$ both sides are $0$. *The foci are $g$ plus the two square roots of $PQ$.*
:::

::drills axes

## Where the cubic comes in

Now multiply out the polynomial that has $a, b, c$ as zeros. Let the centroid be $0$, so that $a = Q + P$, $b = \omega Q + \bar\omega P$, $c = \bar\omega Q + \omega P$.

:::pause
The sum of the zeros is $0$. Compute $bc$, then $abc$, and then $ab + bc + ca = bc + a(b + c) = bc - a^2$. (Remember $\omega + \bar\omega = -1$ and $\omega\bar\omega = 1$.)
+++
$bc = Q^2 + P^2 + (\omega^2 + \bar\omega^2)PQ = Q^2 + P^2 - PQ$. So $abc = (Q + P)(Q^2 - PQ + P^2) = Q^3 + P^3$, and $bc - a^2 = -3PQ$.
:::

So

$$(z - a)(z - b)(z - c) = z^3 - 3PQ\,z - (P^3 + Q^3) .$$

The derivative is $3z^2 - 3PQ$. It is $0$ exactly for $z^2 = PQ$. *These are the two foci.*

:::atom geo.shapes.ellipse | The ellipse in a triangle
Let the complex numbers $a, b, c$ be in counterclockwise order the corners of a triangle, with the centroid $g$ and the parts $Q$ and $P$.

There is an ellipse with the centre $g$ that contains the midpoints of the three sides, and all its other points are inside the triangle. Its half axes are $\frac12(|Q| + |P|)$ and $\frac12(|Q| - |P|)$. Its foci are the zeros of the derivative of $(z - a)(z - b)(z - c)$. They are equal exactly if the triangle is equilateral.
:::

[^wheels]: ![wheels]
  The triangle of $z^3 - 6z - 9$, its ellipse and the two nails.

In the example $PQ = 2$ and $P^3 + Q^3 = 9$. The numbers $Q = 2$ and $P = 1$ satisfy both. So the zeros are $3$ and $-\frac32 \pm \frac{\sqrt3}2i$, the half axes are $\frac32$ and $\frac12$, and the thread has [the length $2A = 3$][^wheels].

The theorem is often named after Morris Marden, who made it known. He himself gave the credit to Jörg Siebeck, who published it in 1864.

::drills foci

## Many triangles, one ellipse

Let the centroid stay at $0$. Then the ellipse depends only on $|P|$, $|Q|$ and the product $PQ$. So turn $Q$ forwards by some angle and $P$ backwards by the same angle.

:::pause
What stays the same? What happens to the triangle? And to the polynomial?
+++
$|P|$, $|Q|$ and $PQ$ stay. So the ellipse stays, with its foci. The corner $a = Q + P$ moves, and all three corners slide on one curve: by the same calculation as above it is the ellipse with the half axes $|Q| + |P|$ and $|Q| - |P|$, twice as large. In the polynomial only the last coefficient, $-(P^3 + Q^3)$, can change. *The derivative does not see it.*
:::

The tool above shows it, too. Choose "turn the triangle".

What if the polynomial has a higher degree? Then there is no such ellipse in general. The derivative of $z^4 - 4z$ is $4(z^3 - 1)$, with three different zeros, and an ellipse has at most two foci. But something remains. The zeros of the derivative are never outside the [smallest convex region](/atom/ring.roots.gauss-lucas) that contains the zeros of the polynomial. For a polynomial of degree three whose zeros are not on one line we know more: the exact place.

## Read it backwards

Suppose that one does not know the triangle, but only the equation $z^3 - 3mz - n = 0$. Then one can look for $P$ and $Q$.

:::pause
Which two equations must $P$ and $Q$ satisfy? How does one find $P^3$ and $Q^3$ from them?
+++
$PQ = m$ and $P^3 + Q^3 = n$. So $P^3$ and $Q^3$ have the sum $n$ and the product $m^3$. They are the zeros of $t^2 - nt + m^3$, a quadratic equation. Let $u$ and $v$ be these zeros, so $uv = m^3$. If $m \ne 0$, take any cube root $P$ of $u$ and put $Q = \frac mP$. Then $Q^3 = \frac{m^3}u = v$. If $m = 0$, one of $u$, $v$ is $0$, and any cube roots of the two will do.
:::

So the solutions of this equation are $Q + P$, $\omega Q + \bar\omega P$ and $\bar\omega Q + \omega P$. (Any other cubic equation gets this form if one divides it by its first coefficient and shifts the mean $g$ of the three solutions to $0$. At the end one adds $g$ again.) This is the formula that Gerolamo Cardano printed in 1545. *It takes the triangle of the solutions apart into its two equilateral triangles.* If the three solutions are real and different, the triangle is flat. Then $|P| = |Q|$, and neither of them is real. This is why the old masters had to go through strange numbers to reach ordinary ones.

::drills cubic

:::write whole-proof proof | The foci, from memory
Let $a = Q + P$, $b = \omega Q + \bar\omega P$, $c = \bar\omega Q + \omega P$ with $|Q| > |P| > 0$ and $\omega = e^{2\pi i/3}$. Show without looking back:

(a) The curve $\frac12(Qe^{it} + Pe^{-it})$ is an ellipse with the centre $0$, and the squares of its foci are $PQ$.

(b) The zeros of the derivative of $(z - a)(z - b)(z - c)$ are these foci.
+++ hint
Write $Q = |Q|e^{i\sigma}$ and $P = |P|e^{i\tau}$ and put $\kappa = \frac{\sigma + \tau}2$.
+++
(a) Let $Q = |Q|e^{i\sigma}$, $P = |P|e^{i\tau}$, $\kappa = \frac{\sigma + \tau}2$ and $s = t + \frac{\sigma - \tau}2$. Then $t + \sigma = \kappa + s$ and $-t + \tau = \kappa - s$. So the point is $\frac12e^{i\kappa}(|Q|e^{is} + |P|e^{-is}) = e^{i\kappa}(A\cos s + iB\sin s)$ with $A = \frac12(|Q| + |P|)$ and $B = \frac12(|Q| - |P|) > 0$. This is an ellipse with the half axes $A > B$, turned by $\kappa$. Its foci are $\pm\sqrt{A^2 - B^2}\,e^{i\kappa}$, and the square of both is $(A^2 - B^2)e^{2i\kappa} = |P||Q|e^{i(\sigma + \tau)} = PQ$.

(b) We have $a + b + c = 0$ and $bc = Q^2 + P^2 - PQ$. So $ab + bc + ca = bc - a^2 = -3PQ$. The polynomial is $z^3 - 3PQz - abc$, and its derivative is $3(z^2 - PQ)$. Its zeros are the two numbers with the square $PQ$.
:::

:::recall guess
Relative to the centroid both are described by the same two numbers $P$ and $Q$. The middles come from the incircle of an equilateral triangle, and the derivative keeps of the polynomial only the product $PQ$. This was your guess about the derivative:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For triangles, a property that affine maps keep needs a proof only for the most beautiful case. The others follow.
- Two arrows of different lengths that turn in opposite directions with the same speed draw an ellipse. The sum and the difference of their lengths are the half axes. (If the lengths are equal, but not $0$, they draw a segment.)
- The foci of the ellipse and the zeros of the derivative satisfy the same equation, $(z - g)^2 = PQ$.
- To solve a cubic equation, first shift the mean of its solutions to $0$. Then look for two numbers with a known product and a known sum of cubes.
:::

## Problems

:::write another-cubic proof | A cubic, a triangle, an ellipse
(a) Solve the equation $z^3 - 9z - 28 = 0$ by looking for $P$ and $Q$.

(b) Find the ellipse that touches the sides of the triangle of the solutions in their middles: half axes, foci, length of the thread.

(c) Where does it touch the side between the two solutions that are not real? Check it with the ellipse.
+++ hint
You need $PQ = 3$ and $P^3 + Q^3 = 28$.
+++
(a) $P = 1$ and $Q = 3$ have the product $3$ and the sum of cubes $28$. The solutions are $Q + P = 4$ and $\omega Q + \bar\omega P = -2 + \sqrt3\,i$, $\bar\omega Q + \omega P = -2 - \sqrt3\,i$. Test: $64 - 36 - 28 = 0$.

(b) The half axes are $\frac12(3 + 1) = 2$ and $\frac12(3 - 1) = 1$. The foci are the numbers with $z^2 = PQ = 3$, so $\pm\sqrt3$. They are the zeros of $3z^2 - 9$. The thread has the length $4$. The ellipse is $\frac{x^2}4 + y^2 = 1$.

(c) The middle of this side is $-2$. The side lies on the line $x = -2$, and the ellipse has there exactly one point, $(-2, 0)$.
:::

:::write other-tangent proof | An equilateral triangle from its derivative
Let $f$ be a polynomial of degree three with the leading coefficient $1$ and three different complex zeros. Show: the zeros are the corners of an equilateral triangle if and only if $f'$ has only one zero. How does $f$ look then?
+++ hint
Shift the centroid to $0$. What does $PQ = 0$ mean?
+++
The formula for the polynomial holds for any three complex numbers with the mean $g$: $f(g + z) = z^3 - 3PQz - (P^3 + Q^3)$. So $f'(g + z) = 3(z^2 - PQ)$, and this has only one zero exactly if $PQ = 0$.

If $P = 0$, then $Q \ne 0$, because the zeros are different, and they are $g + Q$, $g + \omega Q$, $g + \bar\omega Q$, the corners of an equilateral triangle. In the same way for $Q = 0$. Conversely let the zeros be the corners of an equilateral triangle. With the centroid as centre they are $g + r$, $g + \omega r$, $g + \bar\omega r$ for some $r \ne 0$, in one of the two orders. So one part is $r$ and the other $0$, since the parts are determined by the corners.

Then $f(z) = (z - g)^3 - r^3$.
:::
