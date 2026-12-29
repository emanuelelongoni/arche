---
id: dev.ana.contract.lagrange.path-touches-the-line
title: What is a best point on a surface?
status: draft
commission: the reading "what-best-point-on-surface" of the inquiry "implicit" in docs/proposals/levels
checks: dev.ana.contract.lagrange.path-touches-the-line/checks/
mathematics: dev.ana.contract.lagrange.path-touches-the-line/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A path leads across a mountain. It does not go over the summit. Somewhere on the way you are as high as you will ever be on this path. There is no sign at this place, and the mountain goes on rising beside you.

You have a map with contour lines, and the path is drawn on it.

:::write guess line
How do you find the highest point of the path on the map, without reading a single height?
:::

::live ana-implicit/path

## The path touches a line

Where the path *crosses* a contour line, one side of the line is higher and the other is lower. So you are still going up, or down. At [the highest point][^touch] the path does not cross the contour line. It only touches it.

[^touch]: ![touch]
  The path crosses the lower lines. The dark contour line is the highest that it meets, and this one it only touches.

Now without a map. Let $f(x, y)$ be the height, and let the path be given by an equation $g(x, y) = 0$. Then the path is itself a contour line, namely one of $g$. Two contour lines touch, one of $f$ and one of $g$. What does it mean for the derivatives?

The derivative $Df(a)$ is a linear map from steps to numbers. The steps $h$ with $Df(a)h = 0$ point along the contour line of $f$. Those with $Dg(a)h = 0$ point along the path. If both derivatives are different from $0$ and the directions are the same, then the two linear maps are $0$ on the same line, and one is a multiple of the other.

:::atom ana.contract.lagrange | Lagrange’s multiplier
Let $f$ and $g$ be real functions with continuous derivatives on an open set of $\mathbb R^n$. Let $g(a) = 0$ and $Dg(a) \ne 0$, and let $f(a)$ be the largest or the least value of $f$ among all points with $g = 0$. Then there is a number $\lambda$ with
$$Df(a) = \lambda\,Dg(a) .$$
:::

The picture is not a proof, and in $\mathbb R^n$ we have no picture. But the thought behind it is simple. *If one could change the value and the condition independently of each other, one would keep the condition and make the value better.*

:::pause
Turn this into a proof. Look at the map $x \mapsto (f(x), g(x))$ to the plane. Suppose that $Df(a)$ is no multiple of $Dg(a)$. What do you know about the derivative of this map, and what does [the inverse function theorem](/read/dev.ana.contract.inverse-function.arm-on-a-table) say?
+++
The two linear maps $Df(a)$ and $Dg(a)$ are linearly independent, so $h \mapsto (Df(a)h, Dg(a)h)$ takes every value in the plane. Choose steps $v$ and $w$ whose values are $(1, 0)$ and $(0, 1)$. The map
$$(s, t) \mapsto (f, g)(a + sv + tw)$$
of the plane to the plane has an invertible derivative at $(0, 0)$. So it takes all values near $(f(a), 0)$, and among them $(f(a) + \varepsilon, 0)$ and $(f(a) - \varepsilon, 0)$. There the condition holds, and the value is larger once and smaller once. So $f(a)$ was neither the largest nor the least.
:::

An example. Where on the circle $x^2 + y^2 = 5$ is $x + 2y$ largest? The derivatives are $(1, 2)$ and $(2x, 2y)$. So $1 = 2\lambda x$ and $2 = 2\lambda y$, which gives $y = 2x$. With the equation of the circle, $5x^2 = 5$. The candidates are $(1, 2)$ and $(-1, -2)$, with the values $5$ and $-5$.

And here is a present. Let $A$ be a symmetric matrix, and look for the largest value of $\langle Ax, x\rangle$ on the sphere $|x|^2 = 1$. The derivatives are $2Ax$ and $2x$. So the best point satisfies

$$Ax = \lambda x .$$

It is an eigenvector. And the multiplier is the eigenvalue. A largest value exists, since the sphere is closed and bounded. So we have shown that every real symmetric matrix has a real eigenvalue, without a word about polynomials.

::drills touch

## A list of suspects

The equation $Df(a) = \lambda Dg(a)$ together with $g(a) = 0$ gives as many equations as unknowns, and often one can solve them. What has one found then?

*The solutions are the best points.* No. On the circle $(-1, -2)$ was a solution too, and it is the worst point of all.

*Then at least one of the solutions is the best point.* Not even this. Look for the largest and the least value of $x + y$ under the condition $xy = 1$.

:::pause
Find the candidates. Which one is the largest value, and which the least?
+++
The derivatives are $(1, 1)$ and $(y, x)$. So $\lambda y = \lambda x = 1$, hence $x = y$, and the candidates are $(1, 1)$ and $(-1, -1)$ with the values $2$ and $-2$. Neither is the largest or the least value. At $\left(t, \frac1t\right)$ the value is $t + \frac1t$, and this grows without bound for large $t$ and falls without bound for $t \to -\infty$. [There is no best point][^hyperbola], and the calculation does not notice it.
:::

[^hyperbola]: ![hyperbola]
  The curve $xy = 1$ and the lines $x + y = c$. The two lines that touch the curve belong to neither a largest nor a least value.

*The best point is among the solutions.* Even this needs a look. The curve $y^2 = x^3$ has [a cusp at $(0, 0)$][^cusp]. The least $x$ on it is $0$, and it is taken there. But the derivatives are $(1, 0)$ and $(-3x^2, 2y) = (0, 0)$, and no multiple of $(0, 0)$ is $(1, 0)$.

[^cusp]: ![cusp]
  The leftmost point of the curve $y^2 = x^3$. The method does not find it.

The theorem had asked for $Dg(a) \ne 0$. So the points of the condition with $Dg = 0$ must be written on the list as well.

The method gives a list of suspects, and nothing else. A complete solution has three parts.

1. *There is a best point.* For instance since the condition describes a closed bounded set, on which [a continuous function takes a largest value](/atom/ana.contract.compact).
2. *It is on the list.* The list consists of the solutions of the equations and of all points with $g = 0$ and $Dg = 0$.
3. *Compare the values on the list.*

::drills suspects

## Several conditions

In space, one condition gives a surface as a rule, and two together give a curve. What takes the place of the multiple?

:::pause
Go through the proof again, for conditions $g_1 = 0, \dots, g_m = 0$. What has to be excluded, and where does the map go to?
+++
The map $x \mapsto (f(x), g_1(x), \dots, g_m(x))$ goes to a space of dimension $m + 1$. If the $m + 1$ derivatives at $a$ are linearly independent, the map takes all values near $(f(a), 0, \dots, 0)$, and one can do better without hurting a condition. So at a best point they are linearly dependent.
:::

:::atom ana.contract.lagrange-several | Several multipliers
Let $f, g_1, \dots, g_m$ be real functions with continuous derivatives on an open set of $\mathbb R^n$, and let all $g_i(a) = 0$. Let $Dg_1(a), \dots, Dg_m(a)$ be linearly independent, and let $f(a)$ be the largest or the least value of $f$ among the points where all $g_i$ are $0$. Then there are numbers $\lambda_1, \dots, \lambda_m$ with
$$Df(a) = \lambda_1 Dg_1(a) + \cdots + \lambda_m Dg_m(a) .$$
:::

For instance, let $x^2 + y^2 + z^2 = 6$ and $x + y + z = 4$. Which point of this circle is the highest? For $f = z$ we get

$$(0, 0, 1) = \lambda\,(2x, 2y, 2z) + \mu\,(1, 1, 1) .$$

From the first two places, $2\lambda x = 2\lambda y$. If $\lambda = 0$, then also $\mu = 0$, and the third place is wrong. So $x = y$. This leaves $(1, 1, 2)$ and $\left(\frac53, \frac53, \frac23\right)$, the only suspects. The set is closed and bounded, so there are a highest and a lowest point. The derivatives of the two conditions are dependent only where $x = y = z$, and no such point satisfies both. So the two suspects are the highest and the lowest point.

## What does the condition cost?

One calculates $\lambda$ on the way and then forgets it. That is a pity, since it is the answer to another question. Suppose that the condition is relaxed a little, from $g = 0$ to $g = c$. How much better can one do?

:::pause
For each $c$ near $0$ let $a(c)$ be a best point for the condition $g = c$, and suppose that it depends differentiably on $c$. Calculate the slope of the best value $f(a(c))$.
+++
Since $g(a(c)) = c$ for all $c$, we have $Dg(a(c))\,a'(c) = 1$. So
$$\frac{d}{dc} f(a(c)) = Df(a(c))\,a'(c) = \lambda(c)\,Dg(a(c))\,a'(c) = \lambda(c) .$$
:::

So the multiplier is [a price][^price]. It says how much one gains for each unit by which the condition is relaxed. On the circle $x^2 + y^2 = c$ the largest value of $x + 2y$ is $\sqrt{5c}$. Its slope at $c = 5$ is $\frac12$. And from $1 = 2\lambda x$ with $x = 1$ we get $\lambda = \frac12$.

[^price]: Economists call it a *shadow price*. Nobody pays it, but it says what one more unit of the scarce thing would be worth.

## Fences

Many conditions are not equations. *Spend at most this much. Do not come nearer than that.* So let there be conditions $g_i(x) \le 0$, and look for the least value of $f$. Think of a meadow with fences. You want to come as near as possible to a tree that may stand outside.

A fence that you do not touch does not matter. If you moved it a little, nothing would change. [Its price is $0$][^fences]. A fence at which you stand holds you back, and it pushes only *inwards*. So the price has a sign.

[^fences]: ![fences]
  The circles are the points with the same distance from the tree. You stand at the right fence. The upper one does not matter.

::live ana-implicit/fences

:::atom ana.optimisation.kkt | Prices for fences
Let $f, g_1, \dots, g_r$ be convex functions on $\mathbb R^n$ with continuous derivatives, and let $x_*$ satisfy $g_i(x_*) \le 0$ for all $i$. Consider the conditions: there are numbers $\lambda_1, \dots, \lambda_r \ge 0$ with
$$Df(x_*) + \sum_i \lambda_i\,Dg_i(x_*) = 0 \quad \text{and} \quad \lambda_i\,g_i(x_*) = 0 \text{ for all } i .$$
(a) If they hold, then $f(x_*)$ is the least value of $f$ among all points with $g_i \le 0$ for all $i$.

(b) If $f(x_*)$ is this least value, and if some point $x_0$ has $g_i(x_0) < 0$ for all $i$, then they hold.
:::

A function is *convex* if between any two points it is never above the line that joins its values. We need two things. If one adds convex functions, each multiplied by a number that is at least $0$, the sum is convex. And a convex function has its least value wherever its derivative is $0$.

:::pause
Prove (a). It takes three lines. Look at $F = f + \sum \lambda_i g_i$.
+++
$F$ is convex, since the $\lambda_i$ are at least $0$, and $DF(x_*) = 0$. So $F(x) \ge F(x_*)$ for all $x$. If all $g_i(x) \le 0$, then
$$f(x) \ge F(x) \ge F(x_*) = f(x_*) .$$
The last equality holds since each $\lambda_i\,g_i(x_*)$ is $0$.
:::

So here the list of suspects becomes a verdict. No comparison is needed, and nobody has to show first that a best point exists. That is what convexity pays for.

The other direction has [another proof](/atom/ana.optimisation.kkt#proof), with a wall between two convex sets, and it needs the point $x_0$ that satisfies all conditions with something to spare. Without such a point it can fail: under the condition $x^2 \le 0$ the least value of $f(x) = x$ is taken at $0$, the only point allowed. But $1 + \lambda \cdot 0$ is not $0$, whatever the price is.

::drills fences

:::recall guess
This was your guess about the map.
:::

:::write whole-proof proof | Lagrange’s condition, with nothing in front of you
Let $f$ and $g$ have continuous derivatives near $a$ in $\mathbb R^n$, let $g(a) = 0$ and $Dg(a) \ne 0$, and let $f(a)$ be the largest value of $f$ on the points with $g = 0$. Show that $Df(a) = \lambda\,Dg(a)$ for some number $\lambda$.
+++ hint
Suppose that it is not so. Then one can prescribe any values of $f$ and $g$ near $f(a)$ and $0$, and find a point near $a$ that has them.
+++
Suppose that $Df(a)$ is not a multiple of $Dg(a)$. Since $Dg(a) \ne 0$, the two linear forms are linearly independent. So the linear map $h \mapsto (Df(a)h, Dg(a)h)$ from $\mathbb R^n$ to $\mathbb R^2$ is onto. For if its image were smaller, it would lie in a line through $0$, and some combination of the two forms, not both coefficients $0$, would vanish. Choose $v$ and $w$ that are sent to $(1, 0)$ and $(0, 1)$.

Let $\Phi(s, t) = \bigl(f(a + sv + tw),\ g(a + sv + tw)\bigr)$ for small $s$ and $t$. The derivative of $\Phi$ is continuous, and at $(0, 0)$ it is the identity. By the inverse function theorem $\Phi$ takes all values in some disc around $\Phi(0, 0) = (f(a), 0)$. So it takes the value $(f(a) + \varepsilon, 0)$ for some $\varepsilon > 0$. At the point where this happens the condition holds and $f$ is larger than $f(a)$. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- At a best point under a condition the derivative of the value is a multiple of the derivative of the condition. Otherwise one could keep the condition and do better.
- The equations give suspects. Show that there is a best point, add the points where the derivative of the condition vanishes, and compare.
- The multiplier is a price: what one gains for each unit by which the condition is relaxed.
- For fences the prices are at least $0$, and $0$ for a fence that one does not touch. If everything is convex, the conditions are also enough.
:::

## Problems

:::write rescue proof | A rescue at the beach
You stand on the sand at the distance $p$ from the water. Somebody is in the water at the distance $q$ from the shore, and along the shore the distance is $d$. You run with the speed $v$ and swim with the speed $w$. On which way are you there first? Show that $\frac{\sin\alpha}v = \frac{\sin\beta}w$, where $\alpha$ and $\beta$ are the angles that your ways on the sand and in the water make with the direction straight across the shore. What does the multiplier mean?
+++ hint
Let $s$ and $t$ be the parts of $d$ that you cover on the sand and in the water. Then $s + t = d$.
+++
The time is $f(s, t) = \frac1v\sqrt{p^2 + s^2} + \frac1w\sqrt{q^2 + t^2}$, and the condition is $s + t = d$. The derivative of the condition is $(1, 1)$, which is never $0$. A shortest time exists: the function is continuous, and it grows without bound if $s$ or $t$ does, so only a bounded closed part of the line $s + t = d$ matters. At the best point
$$\frac{s}{v\sqrt{p^2 + s^2}} = \lambda = \frac{t}{w\sqrt{q^2 + t^2}} ,$$
and $\frac s{\sqrt{p^2 + s^2}} = \sin\alpha$, $\frac t{\sqrt{q^2 + t^2}} = \sin\beta$.

There is only one such point, since the left side rises with $s$, and the right side falls when $t = d - s$ falls. So it is the best one. The multiplier is the time that each further metre along the shore costs. Light that goes from air into water follows the same law.
:::

:::write means proof | Two means
Let $x_1, \dots, x_n$ be numbers that are at least $0$ and have the sum $n$. Show with multipliers that their product is at most $1$. Conclude that $\sqrt[n]{y_1 \cdots y_n} \le \frac{y_1 + \cdots + y_n}n$ for all numbers $y_i \ge 0$.
+++ hint
Where can a largest value be if one of the numbers is $0$?
+++
The points with $x_i \ge 0$ and the sum $n$ form a closed and bounded set, which is not empty. So the product $f$ has a largest value there. At $(1, \dots, 1)$ it is $1$, so the largest value is not taken where some $x_i$ is $0$. So it is taken at a point $a$ with all $a_i > 0$. On the open set of all points with positive coordinates let $g(x) = x_1 + \cdots + x_n - n$. Its derivative is $(1, \dots, 1) \ne 0$. The derivative of $f$ at $a$ has the entries $\frac{f(a)}{a_i}$. By Lagrange’s condition all these are equal to one $\lambda$. So all $a_i$ are equal, and since their sum is $n$, they are $1$. The largest value is $1$.

Let $y_i \ge 0$ with the sum $S$. If $S = 0$, both sides are $0$. Otherwise $x_i = \frac{n y_i}S$ have the sum $n$, so $\frac{n^n}{S^n}\,y_1 \cdots y_n \le 1$. Take the $n$th root.
:::

:::write shortest proof | The shortest way to a surface
Let $M$ be the set of points in $\mathbb R^n$ with $g = 0$, where $g$ has a continuous derivative that is $0$ at no point of $M$, and let $p$ be a point outside $M$. Suppose that $M$ is not empty and closed in $\mathbb R^n$. Show that $M$ has a point $a$ that is nearest to $p$, and that $a - p$ is at a right angle to each step $h$ with $Dg(a)h = 0$. Is the nearest point the only one with this property?
+++ hint
The square of the distance is easier than the distance.
+++
Let $b \in M$. Only the points of $M$ at a distance of at most $|b - p|$ matter. They form a closed bounded set, which is not empty, so the continuous function $f(x) = |x - p|^2$ has a least value on it, at some $a$, and this is its least value on $M$.

We have $Df(a)h = 2\langle a - p, h\rangle$. By Lagrange’s condition this is $\lambda\,Dg(a)h$. If $Dg(a)h = 0$, then $\langle a - p, h\rangle = 0$.

It is not the only one. For the circle $x^2 + y^2 = 1$ and $p = \left(\frac12, 0\right)$ both $(1, 0)$ and $(-1, 0)$ have the property, and $(-1, 0)$ is the farthest point.
:::
