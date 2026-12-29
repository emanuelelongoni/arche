---
id: dev.ana.contract.lagrange.price-of-a-fence
title: What is a best point on a surface?
status: draft
commission: the reading "what-best-point-on-surface" of the inquiry "implicit" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.ana.contract.lagrange.price-of-a-fence/checks/
mathematics: dev.ana.contract.lagrange.price-of-a-fence/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A path leads across a mountain, but not over the summit. You have a map with [the path and the contour lines][^path], and you want to know where on the path you will be highest.

[^path]: ![path]
  A path across a mountain. The contour lines are higher towards the middle.

:::write guess line
You may only look at the map. How do you recognise the highest point of the path?
:::

## Touching

Follow the path on the map. As long as it crosses contour lines on sloping ground, you are going up or down. So suppose that you are highest at a place that is not an end of the path, that the path is smooth there, and that the ground slopes. Then the path does not cross the contour line at this place. It only touches it.

This can be said with derivatives. Let $f(x, y)$ be the height of the ground, and let the path consist of the solutions of $g(x, y) = 0$. The derivative $Df(a)$ tells how the height changes for a small step from $a$, and [it is $0$ for steps along the contour line][^gradient]. The derivative $Dg(a)$ is $0$ for steps along the path. Suppose that neither of the two derivatives is $0$. Then they are $0$ only for steps along these lines. If the two lines touch, these are the same steps. So $Df(a)$ should be a multiple of $Dg(a)$.

::live ana-contract/own-path

[^gradient]: To first order. A row of partial derivatives $(f_x, f_y)$ takes the step $(s, t)$ to the number $f_x\,s + f_y\,t$. Read as an arrow, it is perpendicular to the contour line and points uphill.

That was a picture, and it needs two derivatives that are not $0$. On a level ridge, for example, a path may cross the line of the ridge at its highest point: take $f = -y^2$ and the path $x = 0$. There $Df = 0$, and this is a multiple of $Dg$ too. The proof needs neither lines nor pictures. It turns the question round. Suppose that the two derivatives were *not* multiples of each other. What could we do then?

:::pause
Let $f$ and $g$ be continuously differentiable near a point $a$ of the plane with $g(a) = 0$, and suppose that $Df(a)$ and $Dg(a)$ are linearly independent. Look at the map $x \mapsto (f(x), g(x))$ from the plane to the plane. What does [the theorem on inverses][^inverse] say about it? Can $f(a)$ be the largest value of $f$ on the path?
+++
The rows of its derivative at $a$ are $Df(a)$ and $Dg(a)$. They are linearly independent, so the derivative has an inverse. Hence the map takes every pair of values close to $(f(a), 0)$ at some point close to $a$. In particular it takes the pair $(f(a) + \varepsilon,\ 0)$ if $\varepsilon > 0$ is small. The point that belongs to it lies on the path, for $g$ is $0$ there. And it is higher than $a$. So $a$ was not the highest point.
:::

[^inverse]: If $f$ is continuously differentiable and $Df(a)$ has an inverse, then every $y$ close to $f(a)$ is the value of exactly one $x$ close to $a$. [What does an invertible derivative give?](/read/dev.ana.contract.inverse-function.arm-and-elbow)

One sentence says it all: *if one can prescribe the height and the condition independently, one can do better.* At a best point, therefore, one cannot.

The same argument works in $\mathbb R^n$, and with several conditions $g_1 = 0, \dots, g_m = 0$ at once.

:::write several proof | Several conditions
Let $f$ and $g_1, \dots, g_m$ be continuously differentiable near a point $a$ of $\mathbb R^n$ at which all $g_i$ are $0$, and suppose that the $m + 1$ derivatives $Df(a), Dg_1(a), \dots, Dg_m(a)$ are linearly independent. Show that there are points close to $a$ at which all $g_i$ are $0$ and $f$ is larger than $f(a)$.
+++ hint
$F = (f, g_1, \dots, g_m)$ goes from $\mathbb R^n$ to $\mathbb R^{m+1}$, and $n$ may be larger than $m + 1$. Do not use all directions.
+++
The derivative $DF(a)$ has $m + 1$ independent rows, so its rank is $m + 1$. So it also has $m + 1$ independent columns. They say how $F$ changes in $m + 1$ of the coordinates. Keep the other coordinates fixed. Then $F$ becomes a map from an open part of $\mathbb R^{m+1}$ to $\mathbb R^{m+1}$, and its derivative has an inverse. So it takes the value $(f(a) + \varepsilon, 0, \dots, 0)$ close to $a$, for each small $\varepsilon > 0$.
:::

For the least value take $f(a) - \varepsilon$. So at a best point the $m + 1$ derivatives are linearly dependent. If the derivatives of the *conditions* are independent among themselves, the dependence must contain $Df(a)$, and we can solve for it.

:::atom ana.contract.lagrange-several | Lagrange multipliers
Let $U$ be open in $\mathbb R^n$, and let $f, g_1, \dots, g_m$ be continuously differentiable real functions on $U$. Let $a$ be a point at which all $g_i$ are $0$ and at which $Dg_1(a), \dots, Dg_m(a)$ are linearly independent. If $f(a)$ is the largest or the least value of $f$ on the set where all $g_i$ are $0$, then there are unique numbers $\lambda_1, \dots, \lambda_m$ with

$$Df(a) = \lambda_1\,Dg_1(a) + \dots + \lambda_m\,Dg_m(a) .$$
:::

For one condition the assumption says only that $Dg(a) \ne 0$.

::drills touch

## Three ways to go wrong

Where on the circle $x^2 + y^2 = 5$ is $x + 2y$ largest? With $g = x^2 + y^2 - 5$ the equation is $(1, 2) = \lambda\,(2x, 2y)$. So $y = 2x$, and the circle gives $5x^2 = 5$. There are two solutions, $(1, 2)$ and $(-1, -2)$.

One of them is the best point, and the other is the worst. The equation does not know what we want. It is satisfied at the largest value, at the least one, and sometimes at points that are neither. It gives *candidates*, and one must compare.

:::pause
Now look for the largest and the least value of $x + y$ on the set $xy = 1$. Which candidates do you find? Which of them is the largest?
+++
$(1, 1) = \lambda\,(y, x)$ gives $x = y$, so the candidates are $(1, 1)$ and $(-1, -1)$ with the values $2$ and $-2$. Neither is the largest value or the least. At $(t, \frac1t)$ the sum is $t + \frac1t$, and this has no bound, upwards or downwards.
:::

That was the second trap. The theorem begins with "if $f(a)$ is the largest value". It does not say that there is one. This must come from elsewhere, and most often it comes from this: on a [closed and bounded][^compact] set that is not empty, a continuous function has a largest and a least value. The circle is closed and bounded, the set $xy = 1$ is not bounded.

[^compact]: The values are bounded above. Otherwise there would be points with values above $1, 2, 3, \dots$, and a subsequence of them would converge to a point of the set, near which a continuous function is bounded. Now choose points whose values approach the least upper bound. A subsequence of them converges, one coordinate after the other, and the limit is still in the set. For the least value take $-f$. For an interval see [What does a closed interval give?](/read/dev.ana.cont.extreme.fastest-kilometre)

The third trap is less visible. [The curve $y^2 = x^3$][^cusp] has a least $x$. Since $x^3 = y^2 \ge 0$, it is $0$, at the point $(0, 0)$. But there the condition $g = y^2 - x^3$ has the derivative $(0, 0)$, and $(1, 0) = \lambda\,(0, 0)$ has no solution. The method passes by the best point in silence.

[^cusp]: ![cusp]
  At the tip the derivative of the condition is $0$. The least $x$ is there, and no multiplier finds it.

So a complete search has four parts:

1. Say why there is a best point.
2. Collect the points at which the derivatives of the conditions are linearly dependent.
3. Collect the solutions of the equations with the multipliers.
4. Compare the values.

:::pause
Find the largest $z$ on the circle in space that is given by $x + y + z = 0$ and $x^2 + y^2 + z^2 = 6$.
+++
The set is closed and bounded, so there is a largest $z$. The derivatives of the conditions are $(1, 1, 1)$ and $(2x, 2y, 2z)$. They are dependent only if $x = y = z$, and then the first condition makes all three $0$, which contradicts the second. So the equation $(0, 0, 1) = \lambda\,(1, 1, 1) + \mu\,(2x, 2y, 2z)$ finds the best point. It shows $\mu \ne 0$, for $(0, 0, 1)$ is not a multiple of $(1, 1, 1)$. So $x = y$ and $z = -2x$, and $6x^2 = 6$. The candidates are $(-1, -1, 2)$ and $(1, 1, -2)$. The largest $z$ is $2$.
:::

Here is a joy that costs one line. Let $A$ be a real symmetric matrix with $n \ge 1$ rows. Where on the unit sphere is $f(x) = \langle Ax, x\rangle$ largest? There is such a point, since the sphere is closed and bounded. The derivatives of $f$ and of $\langle x, x\rangle - 1$ are $2Ax$ and $2x$, written as arrows. So at the best point

$$Ax = \lambda x .$$

Every real symmetric matrix with at least one row has an eigenvector, and the multiplier is its eigenvalue. We looked for one best point, and [one can go on from there][^spectral].

[^spectral]: If one goes on with the vectors perpendicular to $x$, one finds a whole basis of eigenvectors. [Why has a symmetric matrix an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.symmetric.tilted-ellipse)

::drills candidates

## The price

The numbers $\lambda$ came in as helpers, and one is tempted to throw them away at the end. But they answer a question. In the first example the best value of $x + 2y$ on the circle $x^2 + y^2 = 5$ was $5$, at $(1, 2)$, with $\lambda = \frac12$.

:::pause
Let the circle be a little larger: $x^2 + y^2 = c$. What is the best value now, as a function of $c$? What is its slope at $c = 5$?
+++
Again $y = 2x$, and $5x^2 = c$. The best value is $5x = \sqrt{5c}$. Its slope is $\frac{\sqrt5}{2\sqrt c}$, and at $c = 5$ this is $\frac12$. That is $\lambda$.
:::

This is no accident. Let $f$ and $g$ be differentiable, let the condition be $g(x) = c$, and suppose that for each $c$ near $0$ there is a best point $a(c)$, which depends differentiably on $c$. The best value is $f(a(c))$. We differentiate it by the chain rule, and use $Df = \lambda\,Dg$ at the point $a(c)$:

$$\begin{aligned}\frac{d}{dc}\,f(a(c)) &= Df\,a'(c) = \lambda\,Dg\,a'(c) \\ &= \lambda\,\frac{d}{dc}\,g(a(c)) = \lambda\,\frac{d}{dc}\,c = \lambda .\end{aligned}$$

So $\lambda$ says how fast the best value changes when $c$ grows. It may also be negative: for $f = -x$ and $g = x$ the best value is $-c$, and $\lambda = -1$. If $\lambda > 0$, and somebody offers to raise $c$ a little for money, then $\lambda$ is the price per unit at which it is just not worth it any more.

:::pause
A farmer has $c$ litres of water for two fields. With $x$ litres the first gives $p(x)$, and with $y$ litres the second gives $q(y)$. The functions $p$ and $q$ are differentiable, and the water can be divided at will. The farmer uses all of it, gives some to both fields, and gets as much as possible. What does the multiplier say here?
+++
The condition is $x + y = c$, with the derivative $(1, 1)$. So $(p'(x), q'(y)) = \lambda\,(1, 1)$. In both fields the yield grows at the same rate, namely $\lambda$ per litre. If the rate were higher in the first, one would carry a little water from the second to the first. And a little more water, $t$ litres in all, would bring about $\lambda t$, no matter to which field it goes. This is a statement about small amounts. The last whole litre can bring more in one field than in the other.
:::

## Fences

Most conditions in life are not equations. A budget *may* be used up, but it need not be. A garden has [fences][^fences], and one may walk everywhere inside.

[^fences]: ![fences]
  The well $w$ lies outside the garden. The best point $x_*$ leans on one of the two fences.

Take the garden of all points with $x \le 2$ and $y \le 2$. The well is at $w = (3, 1)$, and we want to be as near to it as possible. The square of the distance, $f = (x - 3)^2 + (y - 1)^2$, should be small. The best point is $(2, 1)$, which one sees at once.

What do the two fences do? The first one holds us back. We press against it, and it presses back. The second is far away, and it would change nothing if it were not there. This is the general form. Let us write the conditions as $g_i(x) \le 0$, and look for a point $x_*$ inside the fences and numbers $\lambda_i$ with

- $Df(x_*) + \lambda_1\,Dg_1(x_*) + \dots + \lambda_r\,Dg_r(x_*) = 0$,
- $\lambda_i \ge 0$ for all $i$,
- $\lambda_i\,g_i(x_*) = 0$ for all $i$.

The first line says that all forces are in balance. The second says that a fence can push but not pull. The third says that [a fence that we do not touch][^slack] does not push: if $g_i(x_*) < 0$, then $\lambda_i = 0$.

[^slack]: The sign is another than before, since here we want $f$ to be *small* under conditions $g_i \le 0$, and write all terms on one side. If all functions are convex and the fence $g_i \le 0$ is moved to $g_i \le t$ with $t > 0$, then $f \ge f(x_*) - \lambda_it$ at all points that are permitted now. So the price is a bound for what one can save. One may save less. If the same fence stands there twice, moving one of the two saves nothing.

:::pause
Find the two prices in the garden. Then move the first fence to $x \le 2 + t$ and check the price.
+++
At $(2, 1)$ we have $Df = (-2, 0)$, $Dg_1 = (1, 0)$ and $Dg_2 = (0, 1)$. So $\lambda_1 = 2$ and $\lambda_2 = 0$. With the new fence the least value is $(1 - t)^2$ for small $t$, and its slope at $t = 0$ is $-2$.
:::

::live ana-contract/own-garden

For equations the multipliers gave candidates only. Here something better happens, if all functions are [*convex*][^convex], that is, if between two points no function is above the straight line between its two values.

[^convex]: $f((1 - t)x + ty) \le (1 - t)f(x) + tf(y)$ for $0 \le t \le 1$. More about them in [When is a lowest point nearby the lowest of all?](/read/dev.ana.optimisation.convex.road-and-land)

A differentiable convex function lies above each of its tangents: $f(x) \ge f(a) + Df(a)(x - a)$. For if we go from $a$ to $x$ and have done the part $t$ of the way, the function has changed by at most $t\,(f(x) - f(a))$. Divide by $t$ and let $t$ go to $0$.

:::write enough proof | With convex functions the conditions are enough
Let $f$ and $g_1, \dots, g_r$ be differentiable convex functions on $\mathbb R^n$. Let $x_*$ with all $g_i(x_*) \le 0$ and numbers $\lambda_i$ satisfy the three conditions above. Show that $f(x_*) \le f(x)$ for every $x$ with all $g_i(x) \le 0$.
+++ hint
Look at the one function $F = f + \lambda_1g_1 + \dots + \lambda_rg_r$. Is it convex? What is its derivative at $x_*$?
+++
Since $\lambda_i \ge 0$, the function $F$ is convex. Its derivative at $x_*$ is $0$. So $F$ lies above a level tangent: $F(x) \ge F(x_*)$ for all $x$. By the third condition $F(x_*) = f(x_*)$. If all $g_i(x) \le 0$, then all $\lambda_ig_i(x) \le 0$, and so $f(x) \ge F(x)$. Together $f(x) \ge F(x) \ge F(x_*) = f(x_*)$.
:::

Whoever has found such prices has *proved* that the point is the best one. Anybody can check it, without searching.

Do such prices always exist? Nearly.

:::atom ana.optimisation.kkt | Best points between fences
Let $f, g_1, \dots, g_r$ be convex functions on $\mathbb R^n$ with continuous partial derivatives, and let $x_*$ satisfy $g_i(x_*) \le 0$ for all $i$.

(a) If there are numbers $\lambda_i$ with the three conditions, then $f(x_*) \le f(x)$ for all $x$ with $g_i(x) \le 0$ for all $i$.

(b) Suppose that there is a point $x_0$ with $g_i(x_0) < 0$ for all $i$. If $f(x_*)$ is the least value of $f$ among the points with all $g_i(x) \le 0$, then there are such $\lambda_i$.
:::

We have proved the first part. For the second we give only the idea. For each $x$ look at the numbers $(f(x) - f(x_*),\ g_1(x), \dots, g_r(x))$, and at all lists that are strictly larger in every place than one of these. These larger lists form a convex set. It does not contain $(0, \dots, 0)$, since nobody inside the fences does better than $x_*$. So [a wall][^wall] can be put between this point and the set. Let $\mu, w_1, \dots, w_r$ be the coefficients of the wall, with the set on the side where they give values $\ge 0$. None of them is negative, since each place of a list may grow as much as one likes. The point $x_0$ keeps the wall from standing upright, that is, it gives $\mu > 0$. The prices are $\lambda_i = \frac{w_i}\mu$.

[^wall]: [When does a wall fit between two convex sets?](/read/dev.geo.between.wall.sea-and-garden) For the whole proof see [Minima under inequalities](/atom/ana.optimisation.kkt).

:::pause
What can go wrong without such a point $x_0$? Look for the least value of $x$ under the condition $x^2 \le 0$.
+++
Only $x = 0$ is permitted, so it is the best point. But the first condition says $1 + \lambda \cdot 2 \cdot 0 = 0$, and there is no such $\lambda$. It is the cusp again: the condition has the derivative $0$ at the best point. A point $x_0$ with $x_0^2 < 0$ does not exist. So (b) would be false without its assumption. In a single case there may be prices all the same: for the least value of $x^2$ under the same condition $\lambda = 0$ will do.
:::

::drills price

## From memory

:::recall guess
Where the path is highest, and not at an end, it touches a contour line, or one of the derivatives $Df$ and $Dg$ is $0$ there.
:::

:::note
*Read it backwards.* The theorem says: at a best point something fails. What is it that fails? If it did not fail, how would you find a better point?
:::

:::write whole-proof proof | One condition, in the plane
Let $f$ and $g$ be continuously differentiable near a point $a$ of the plane, with $g(a) = 0$ and $Dg(a) \ne 0$. Suppose that $f(x) \le f(a)$ for all $x$ near $a$ with $g(x) = 0$. Show that $Df(a) = \lambda\,Dg(a)$ for some number $\lambda$.
+++ hint
Assume that there is no such $\lambda$. Which map to the plane has an invertible derivative?
+++
Suppose that there is no such $\lambda$. Since $Dg(a) \ne 0$, the rows $Df(a)$ and $Dg(a)$ are linearly independent. They are the rows of the derivative of $F(x) = (f(x), g(x))$ at $a$, so this derivative has an inverse. By the inverse function theorem $F$ maps an open set $W$ around $a$, as small as we like, onto an open set around $F(a) = (f(a), 0)$. For small $\varepsilon > 0$ this contains $(f(a) + \varepsilon, 0)$. So there is a point $x$ in $W$ with $g(x) = 0$ and $f(x) > f(a)$. This contradicts the assumption.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the value and the conditions could be prescribed independently near a point, one could do better there. So at a best point their derivatives are dependent.
- The equation gives candidates. That there is a best point, and what happens where the derivatives of the conditions are dependent, must be looked at separately.
- A multiplier is a price. For a condition $g = c$ it says how fast the best value changes with $c$, if the best point depends differentiably on $c$. For fences and convex functions it is a bound for what one can save.
- A fence can push but not pull, and only if one touches it.
- For convex functions the prices are a proof that nothing is better.
:::

## Problems

:::write means proof | The best box
Let $s > 0$. Look for the largest value of $xyz$ among all $x, y, z \ge 0$ with $x + y + z = s$. Go through all four parts of the search. Deduce that $\sqrt[3]{xyz} \le \frac{x + y + z}3$ for all $x, y, z \ge 0$. When are both sides equal?
+++ hint
What is $xyz$ at the rim, where one of the numbers is $0$?
+++
The permitted set is a triangle. It is closed and bounded, so there is a best point. If one of the numbers is $0$, the product is $0$. At $\left(\frac s3, \frac s3, \frac s3\right)$ it is positive. So at the best point all three are positive, and near it the only condition is $g = x + y + z - s = 0$, with the derivative $(1, 1, 1) \ne 0$. The theorem gives $yz = xz = xy = \lambda$, and so $x = y = z = \frac s3$. This is the only candidate, so it is the best point, and the only one. The largest product is $\left(\frac s3\right)^3$.

For given $x, y, z \ge 0$ let $s$ be their sum. If $s > 0$, we get $xyz \le \left(\frac{x + y + z}3\right)^3$, with equality only if all three are equal. If $s = 0$, all three are $0$.
:::

:::write bridge proof | The shortest bridge
Two lakes have shores $g(x) = 0$ and $h(y) = 0$ without a common point. Here $g$ and $h$ are continuously differentiable functions on the plane whose derivatives are not $0$ at any point of the shores. The shores are closed and bounded sets, and not empty. Show that there is a shortest bridge from the one shore to the other, and that it is perpendicular to both.
+++ hint
A bridge is a point $(x, y)$ of a space with four dimensions. Minimise the square of its length.
+++
The pairs $(x, y)$ of a point on the one shore and a point on the other form a closed and bounded set in $\mathbb R^4$, and it is not empty. So $f(x, y) = |x - y|^2$ has a least value, at a pair $(x, y)$. The conditions $g(x) = 0$ and $h(y) = 0$ have the derivatives $(Dg(x), 0)$ and $(0, Dh(y))$. Neither of the two is $0$, and they are different from $0$ in different places, so they are linearly independent.

The theorem gives $2(x - y) = \lambda\,Dg(x)$ and $-2(x - y) = \mu\,Dh(y)$, written as arrows. As the shores have no common point, $x - y \ne 0$. So the bridge has the direction of $Dg(x)$ and also of $Dh(y)$. These are perpendicular to the shores at the two ends.
:::
