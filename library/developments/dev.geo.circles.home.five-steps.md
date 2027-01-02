---
id: dev.geo.circles.home.five-steps
title: When does a fractional linear map come home?
status: draft
commission: the reading "after-n-steps" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.home.five-steps/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.globe.home-in-four, dev.geo.circles.number.six-beads-twice]
---

Four formulas with whole numbers, each used again and again on its own result:

$$-z, \qquad \frac1{1 - z}, \qquad \frac{1 + z}{1 - z}, \qquad \frac{2z + 1}{1 - z} .$$

They bring every number home after $2$, $3$, $4$ and $6$ steps. *Is there a formula with whole numbers that needs exactly five?*

:::write guess line | Write your guess
Try a few matrices with small whole numbers. Do you believe that there is one with five steps, or with seven? How could one prove that there is none?
:::

::live geo-circles/own-steps

## Following one number proves little

Take $\frac{3z + 1}{3 - z}$ and begin with $0$:

$$0 \to \tfrac13 \to \tfrac34 \to \tfrac{13}9 \to \tfrac{24}7 \to -\tfrac{79}3 \to \cdots$$

The fractions become longer. This looks as if $0$ never came back. But these values only show that it has not come back yet. *We need something that one can see on the map itself.*

:::pause
In the last reading we found the thing that turns by looking for the points that stay. What are the fixed points of $\frac{3z + 1}{3 - z}$? What would you do with them?
+++
$3z + 1 = 3z - z^2$ gives $z = \pm i$. Send one of them to $0$ and the other to $\infty$. A map that leaves $0$ and $\infty$ in their places is $z \mapsto \kappa z$. *And with a multiplication one sees at once when it comes home.*
:::

## The simple form

Let $f$ be a fractional linear map, not the identity. How many fixed points does it have? For $f(z) = \frac{az + b}{cz + d}$ the fixed points other than $\infty$ are the solutions of $cz^2 + (d - a)z - b = 0$. If $c \ne 0$, there are one or two, and $\infty$ is not fixed. If $c = 0$, then $\infty$ is fixed, and the equation has one solution for $a \ne d$ and none for $a = d$, because then $b \ne 0$. *So there are always one or two fixed points.*

*Two fixed points.* Let $T$ be a fractional linear map that carries them to $0$ and $\infty$. Then $T \circ f \circ T^{-1}$ leaves $0$ and $\infty$ in their places, so it is $u \mapsto \kappa u$ with $\kappa \ne 0, 1$. It is the same map, written in the coordinate $u = T(z)$.

*One fixed point.* Send it to $\infty$. The map becomes $u \mapsto \alpha u + \beta$.

:::pause
Why is $\alpha = 1$ in the second case? What follows for the way home?
+++
If $\alpha \ne 1$, then $\frac\beta{1 - \alpha}$ is a second fixed point. So $\alpha = 1$, and the map is a shift by $\beta \ne 0$. After $n$ steps it is the shift by $n\beta$. *It never comes home.*
:::

If there are two fixed points, then after $n$ steps the map is $u \mapsto \kappa^nu$. It is the identity exactly if $\kappa^n = 1$.

:::pause
Suppose that we know of one point $z$, which is not fixed, that it is home after $n$ steps. What follows for all the others?
+++
In the coordinate $u$ we have $\kappa^nu = u$ with $u \ne 0, \infty$. So $\kappa^n = 1$, and *all* points are home. So one point is enough, if it is not a fixed point.
:::

This is the theorem about [rings of beads](/read/dev.geo.circles.beads.four-in-a-ring) in another form. There a turn, seen in other coordinates, carries each bead to the next, and if one bead comes home, all do.

[The picture shows examples of the three cases.][^ways] The usual names are: *elliptic* for $|\kappa| = 1$, *loxodromic* for other $\kappa$ (also *hyperbolic* if $\kappa$ is positive), and *parabolic* for one fixed point.

[^ways]: ![ways]
  The thick dots are the fixed points. The curves show where the other points go. On the left $|\kappa| = 1$, and each of them stays on a circle around a fixed point, or on the line between these circles. In the middle $\kappa$ is positive and not $1$, and each goes on an arc from one fixed point towards the other, or on the line through both. (For other $\kappa$ with $|\kappa| \ne 1$ it also turns on its way.) On the right there is one fixed point, and the others go on circles that touch each other there, or on their common tangent.

::drills simple

## Read it off the matrix

To find $\kappa$, one need not carry out the change of the coordinate. The matrix $M$ of $f$ knows it.

:::pause
Changing the coordinate replaces $M$ by $CMC^{-1}$. Which two numbers of a matrix stay the same? And the matrix is determined only up to a factor $s$. What do these two numbers do then? Which quotient is safe?
+++
The trace and the determinant stay. With the factor $s$ the trace is multiplied by $s$ and the determinant by $s^2$. So $\tau = \dfrac{(\operatorname{tr}M)^2}{\det M}$ depends only on the map.

For $u \mapsto \kappa u$ the matrix has the entries $\kappa, 0, 0, 1$, and $\tau = \frac{(\kappa + 1)^2}\kappa = \kappa + \frac1\kappa + 2$.
:::

So $\kappa + \frac1\kappa = \tau - 2$. The number $\kappa$ and its inverse are the solutions of the quadratic equation $x^2 - (\tau - 2)x + 1 = 0$. So $\tau$ gives $\kappa$ or $\frac1\kappa$, and it cannot tell which. (If one exchanges the two fixed points, $\kappa$ becomes $\frac1\kappa$. For $\kappa = -1$ the two are equal.) For a shift $\tau = 4$.

:::pause
Let $\kappa = \cos\theta + i\sin\theta$ with any angle $\theta$. What is $\tau$? And if one knows that $\tau = 2 + 2\cos\theta$ is not $4$, what is $\kappa$? When is the map home for the first time, if $\theta = \frac{360^\circ \cdot q}n$ in lowest terms?
+++
$\kappa + \frac1\kappa = 2\cos\theta$. So $\tau = 2 + 2\cos\theta = 4\cos^2\frac\theta2$.

Conversely let $\tau = 2 + 2\cos\theta \ne 4$. Then the map is no shift, and the solutions of the quadratic equation are $\cos\theta \pm i\sin\theta$. So $\kappa$ is one of these two.

After $j$ steps it has turned by $j\theta = 360^\circ \cdot \frac{jq}n$ or by $-j\theta$. Both are multiples of the full turn exactly if $n$ divides $jq$, and so exactly if $n$ divides $j$. *The first time is $j = n$.*
:::

For $\frac{2z + 1}{1 - z}$ the trace is $3$ and the determinant $3$. So $\tau = 3$ and $2\cos\theta = 1$. *It turns by $60^\circ$ around two points* that are not opposite on our globe. That is why it came home after six steps, although it was not a turn of this sphere. It is one of another sphere.

For $\frac{3z + 1}{3 - z}$ we get $\tau = \frac{36}{10}$ and $\cos\theta = \frac45$. Is this angle a rational part of a full turn?

::drills trace

## Why never five

Let the matrix have rational entries. Then $c = \kappa + \frac1\kappa = \tau - 2$ is rational. Suppose that $\kappa^n = 1$.

:::pause
Write $c_j = \kappa^j + \kappa^{-j}$. Multiply $c_j$ by $c$. How can one compute $c_2, c_3, \dots$ from $c$? What do you see in the coefficients?
+++
$c \cdot c_j = c_{j + 1} + c_{j - 1}$. So $c_{j + 1} = c\,c_j - c_{j - 1}$ with $c_0 = 2$ and $c_1 = c$:
$$c_2 = c^2 - 2, \quad c_3 = c^3 - 3c, \quad c_4 = c^4 - 4c^2 + 2, \ \dots$$
All coefficients are whole numbers, and the one with the highest power is $1$.
:::

From $\kappa^n = 1$ follows $c_n = 2$. *So the rational number $c$ is a solution of an equation $c^n + \dots = 0$ with whole coefficients and the first one equal to $1$.*

:::pause
Why must $c$ then be a whole number? Which ones are possible?
+++
Let $c = \frac uv$ in lowest terms and multiply the equation by $v^n$. All terms except $u^n$ contain a factor $v$. So $v$ divides $u^n$, and $v = \pm1$.

And $c = 2\cos\theta$ lies between $-2$ and $2$. So $c$ is $-2$, $-1$, $0$, $1$ or $2$, and $\theta$ is $180^\circ$, $120^\circ$, $90^\circ$, $60^\circ$ or $0^\circ$, up to the sign and multiples of $360^\circ$.
:::

The last case is $\kappa = 1$, which we have excluded. The others need $2$, $3$, $4$ and $6$ steps.

:::atom geo.circles.period | When a map comes home
Let $f$ be a fractional linear map other than the identity, with the matrix $M$ and $\tau = \frac{(\operatorname{tr}M)^2}{\det M}$.

- If one point that is not fixed is home after $n$ steps, all points are.
- The map is home for the first time after $n \ge 2$ steps exactly if $\tau = 4\cos^2\frac{\pi q}n$ for a whole number $q$ without a common factor with $n$.
- If the entries of $M$ are rational and $f$ comes home, it does so for the first time after $2$, $3$, $4$ or $6$ steps.
:::

So there is no formula with five steps. And for $\frac{3z + 1}{3 - z}$ we have $c = \frac85$. This is not a whole number, and $0$ never comes home.

For a turn, other than the identity, that carries a lattice in the plane to itself [the same numbers appear](/read/dev.grp.reflections.crystal.five-arrows), and for almost the same reason: twice a cosine must be a whole number.

::drills five

:::write whole-proof proof | Two, three, four or six
Let $\kappa$ be a complex number with $\kappa^n = 1$ for some $n \ge 1$, and let $c = \kappa + \frac1\kappa$ be rational. Prove without looking back that $\kappa \in \{1, -1\}$ or that $\kappa$ is home for the first time after $3$, $4$ or $6$ steps.
+++ hint
Find an equation for $c$ with whole coefficients that begins with $c^n$.
+++
Let $c_j = \kappa^j + \kappa^{-j}$. Then $c_0 = 2$, $c_1 = c$ and $c_{j + 1} = c\,c_j - c_{j - 1}$. By induction $c_j$ is for $j \ge 1$ a polynomial in $c$ of degree $j$ with whole coefficients and the leading coefficient $1$. As $\kappa^n = 1$, we have $c_n - 2 = 0$. A rational solution $\frac uv$ in lowest terms of such an equation is whole: after multiplying by $v^n$ one sees that $v$ divides $u^n$.

As $|\kappa| = 1$, $c = 2\operatorname{Re}\kappa$ is one of $-2, -1, 0, 1, 2$. For $c = \pm2$ we get $\kappa = \pm1$. For $c = 0$ we get $\kappa = \pm i$, which needs $4$ steps. For $c = -1$ the number $\kappa$ solves $\kappa^2 + \kappa + 1 = 0$, so $\kappa^3 = 1$. For $c = 1$ it solves $\kappa^2 - \kappa + 1 = 0$, so $\kappa^3 = -1$, and it needs $6$ steps.
:::

:::recall guess
There is none with five or with seven steps. One writes the map as a multiplication by $\kappa$ and sees that $\kappa + \frac1\kappa$ would be rational, therefore whole, and it lies between $-2$ and $2$. This was your guess:
:::

If one allows $\sqrt5$, there is a formula with five steps. With $\Phi = \frac{1 + \sqrt5}2$ the map $\frac1{\Phi - z}$ goes $0 \to \frac1\Phi \to 1 \to \Phi \to \infty \to 0$.

[What about circles that are to touch three given ones?](/read/dev.geo.circles.touch.where-are-six) That is another place where one counts solutions, and the count changes when the circles touch.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To understand what a map does if one repeats it, look at it from its fixed points.
- Look for a number that does not depend on the coordinates and not on the factor of the matrix. It tells $\kappa$ or $\frac1\kappa$ without any change of coordinates.
- A rational number that solves an equation with whole coefficients and leading coefficient $1$ is whole. If one also knows that it is small, only few cases are left.
- One can prove that something never comes home without following it.
:::

## Problems

:::write rings proof | Rings with rational measures
A ring has the radius $R$, the coin in it the radius $r$, and the centres are $\delta$ apart, all rational. The coin does not touch the ring. Suppose that a chain of beads closes. Show that it closes for the first time after $3$, $4$ or $6$ beads and one round.
+++ hint
For whole numbers with $0 < q < \frac n2$ a chain closes after $n$ beads and $q$ rounds exactly if $\cos\frac{2\pi q}n = \frac{3 - g}{1 + g}$, with [the number $g$ of the two circles](/read/dev.geo.circles.number.six-beads-twice).
+++
$g = \frac{R^2 + r^2 - \delta^2}{2Rr}$ is rational, and $g > 1$. Put $\alpha = \frac{\pi q}n$. Then $\tan^2\alpha = \frac{g - 1}2$ and $\cos2\alpha = \frac{1 - \tan^2\alpha}{1 + \tan^2\alpha} = \frac{3 - g}{1 + g}$. So $c = 2\cos2\alpha$ is rational, and with $\kappa = \cos2\alpha + i\sin2\alpha$ we have $\kappa^n = 1$. So $c$ is one of $-2, -1, 0, 1, 2$. Here $0 < 2\alpha < 180^\circ$, so $c = 2$ and $c = -2$ are excluded. What remains is $2\alpha = 120^\circ$, $90^\circ$ or $60^\circ$, that is $3$, $4$ or $6$ beads and one round, with $g = 7$, $3$ or $\frac53$.
:::

:::write angle proof | An angle that is no fraction
Let $\theta$ be the angle with $\cos\theta = \frac45$, as in the triangle with the sides $3$, $4$ and $5$.

(a) Show that no whole multiple $n\theta$ with $n \ge 1$ is a multiple of the full turn.

(b) For which angles $\theta$ that are a rational part of a full turn is $\cos\theta$ rational?
+++ hint
Use $\kappa = \cos\theta + i\sin\theta$.
+++
(a) If $n\theta$ were a multiple of the full turn, then $\kappa^n = 1$ and $c = 2\cos\theta = \frac85$ is rational. So it would have to be whole. This is wrong.

(b) By the same argument $2\cos\theta$ is one of $-2, -1, 0, 1, 2$. So the angles are $0^\circ$, $60^\circ$, $90^\circ$, $120^\circ$, $180^\circ$ and their negatives, plus multiples of $360^\circ$. All these cosines are rational. *This is Niven's theorem for the cosine.*
:::

:::write continued proof | A shift in disguise
Let $f(z) = \frac{3z - 4}{z - 1}$.

(a) Show that $f$ has only one fixed point, and find a coordinate $u$ in which it is a shift.

(b) Find $f^n(0)$ for every $n \ge 1$. What does the sequence approach?
+++ hint
Send the fixed point $p$ to infinity with $u = \frac1{z - p}$.
+++
(a) $z^2 - z = 3z - 4$ is $(z - 2)^2 = 0$. So $2$ is the only fixed point. With $u = \frac1{z - 2}$ the new value is $\frac1{f(z) - 2} = \frac{z - 1}{3z - 4 - 2z + 2} = \frac{z - 1}{z - 2} = 1 + u$. So it is the shift by $1$.

(b) $z = 0$ has $u = -\frac12$. After $n$ steps $u = n - \frac12$ and $z = 2 + \frac1{n - 1/2} = 2 + \frac2{2n - 1} = \frac{4n}{2n - 1}$. The first values are $4, \frac83, \frac{12}5, \dots$, and they approach $2$. The sequence never comes home, but it comes close to the fixed point, and only slowly.
:::
