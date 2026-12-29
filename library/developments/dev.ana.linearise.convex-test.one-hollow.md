---
id: dev.ana.linearise.convex-test.one-hollow
title: When is a lowest point nearby the lowest of all?
status: draft
commission: the reading "when-local-minimum-global" of the inquiry "second-order" in docs/proposals/levels
checks: dev.ana.linearise.convex-test.one-hollow/checks/
mathematics: dev.ana.linearise.convex-test.one-hollow/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A road runs up and down, without end in both directions. It is level at one place only, and there it has a hollow. You stand in this hollow. Then you are at the lowest place of the whole road.

:::pause
Why? The height of the road is a function of one variable that has a slope everywhere.
+++
To the right of the hollow the slope is never $0$. [A slope skips no value](/atom/ana.deriv.darboux), even if it is not continuous. So it has the same sign everywhere to the right. Just beside the hollow the road is higher than in it, so somewhere the slope is positive, and then it is positive all the way. In the same way the road falls all the way to the hollow from the left.
:::

Now leave the road, and go into the open land. The land has no edge. It is level at one place only, and there it has a hollow. You stand in it.

:::write guess line
Are you at the lowest place of the land?
:::

## The way out

Here is such a land. The height at the place $(x, y)$ is

$$f(x, y) = x^2 + y^2(1 - x)^3 .$$

:::pause
Find all level places. What does [the second derivative](/read/dev.ana.linearise.level-point.every-line-goes-up) say there? Then calculate $f(5, 1)$.
+++
The slope in the direction of $y$ is $2y(1 - x)^3$, and in the direction of $x$ it is $2x - 3y^2(1 - x)^2$. If the first is $0$, then $x = 1$ or $y = 0$. For $x = 1$ the second is $2$. For $y = 0$ it is $2x$, so $x = 0$. The only level place is $(0, 0)$.

There the second derivatives are $f_{xx} = 2$, $f_{yy} = 2$ and $f_{xy} = 0$. So it is a pit. But $f(5, 1) = 25 - 64 = -39$.
:::

So this land has one level place, a hollow, and elsewhere it goes down without end. [On the map][^map] one sees the region beyond, where the ground is lower than in the hollow.

[^map]: ![map]
  The dot is the hollow. In the shaded region on the right the ground is lower than in the hollow. The dashed line is $x = 1$, where the height is $1$ everywhere.

One feels that this cannot be. To leave a hollow one has to climb over its rim. Look for the lowest place of the rim. It is a pass, and at a pass the ground is level. So there should be a second level place.

:::write rim line
What is wrong with this thought?
:::

::live ana-second-order/escape

Each way out must cross the line $x = 1$, and there the height is $1$, whatever $y$ is. The ground still rises there in the direction of $x$, since $f_x = 2$. So each way out goes higher than $1$. But if one first walks far along this line and then turns, one has to climb only a little more. *Every way out can be beaten by one that goes farther away.* The rim has no lowest place. It lies at infinity.

On a road one can go only two ways, and nothing can hide. In a land one can go far away in infinitely many ways.

:::atom ana.linearise.false-one-hollow | A false conclusion
Let $f$ be a function on the plane with continuous partial derivatives of all orders and with exactly one critical point, which is a strict local minimum. *Then it is the lowest point of all.* This is false.
:::

::drills road-and-land

## A function that never lies above its chords

So we need a condition that looks at the whole land. Here is one that is simple to state. Take two places and the [straight line between the two points of the graph][^chord].

:::note
![chord]
*Below the chord.* The value between two places is never above the line that joins the two values.
:::

[^chord]: One calls it a chord. For $t$ from $0$ to $1$ the point $(1 - t)x + ty$ runs from $x$ to $y$, and $(1 - t)f(x) + tf(y)$ runs from the one value to the other at the same pace.

A function $f$ on $\mathbb R^n$ is **convex** if its graph is never above a chord:

$$f((1 - t)x + ty) \le (1 - t)f(x) + tf(y)$$

for all points $x$ and $y$ and all $t$ from $0$ to $1$.

The same makes sense on every [convex set](/read/dev.geo.between.hull.the-dog-is-home), that is, on a set that contains with two points the segment between them. Nothing is said about slopes.

:::pause
Let $f$ be convex, and let $a$ be a lowest point nearby: $f(a) \le f(x)$ for all $x$ near $a$. Suppose that somewhere, perhaps far away, there is a point $b$ with $f(b) < f(a)$. What does the chord say about points close to $a$?
+++
For $0 < t \le 1$
$$f((1 - t)a + tb) \le (1 - t)f(a) + tf(b) < f(a) .$$
For small $t$ this point is as near to $a$ as we like. So $a$ was not a lowest point nearby. Hence there is no such $b$.
:::

*For a convex function each lowest point nearby is the lowest of all.* The proof has two lines. If there is a lower point anywhere, then the ground goes down at once in its direction.

If two points are both lowest, the chord between them is level, and the graph is not above it. So all points between them are lowest too. The lowest points of a convex function form a convex set. It may be empty, as for $e^x$.

::drills chords

## How does one see it?

The condition speaks of all pairs of points. Who can check them all? For functions of one variable there is a test. If $f$ has two derivatives, it is convex exactly if [its slope never falls](/read/dev.ana.deriv.sign.under-your-feet), that is, if $f'' \ge 0$ everywhere.

In several variables everything happens on straight lines. The condition speaks of two points and what is between them. So $f$ is convex exactly if for each point $x$ and each direction $h$ the function $\varphi(t) = f(x + th)$ of one variable is convex.

:::pause
Calculate $\varphi''(t)$, and find the test for several variables.
+++
We have $\varphi'(t) = Df(x + th)h$, and $\varphi''(t) = D^2f(x + th)(h, h)$. So $f$ is convex exactly if $D^2f(z)(h, h) \ge 0$ for all $z$ and $h$.
:::

:::atom ana.linearise.convex-test | The test for convex functions
Let $U$ be an open convex set in $\mathbb R^n$, and let $f$ and $Df$ be differentiable at each point of $U$. Then $f$ is convex if and only if $D^2f(x)(h, h) \ge 0$ for all $x \in U$ and all $h$.
:::

Compare this with the test at one level point. There the form had to be positive at *one* place, and one learned something about a neighbourhood. Here it must be nowhere negative at *all* places, and one learns something about the whole. And on straight lines, which misled us [in the fog](/read/dev.ana.linearise.level-point.every-line-goes-up), we may now look with a good conscience, since convexity itself speaks of straight lines only. But they must be all lines, and not only those through one point.

A wrong turn is close by. *If $f$ is convex in $x$ and convex in $y$, then it is convex.* But $f(x, y) = xy$ is even a straight line in each of the two variables. On the line $y = -x$ it is $-x^2$.

One needs the test less often than one thinks, since convex functions can be built.

- A sum of convex functions is convex, and so is a convex function times a number that is at least $0$.
- The largest of several convex functions is convex.
- If $f$ is convex, then $x \mapsto f(Ax + b)$ is convex for each matrix $A$ and each vector $b$.
- The distance from a point $p$ is convex, since
$$\begin{aligned}|(1 - t)x + ty - p| &= |(1 - t)(x - p) + t(y - p)| \\ &\le (1 - t)|x - p| + t|y - p| .\end{aligned}$$

So the sum of the squares of the errors in [the method of least squares](/read/dev.lin.nearest.best.three-points) is convex, without any calculation. Whoever looks for the best line walks in a land without false hollows.

::drills which-are-convex

## Three villages and one well

Three villages want to dig a common well, as near as possible to all of them. Let the villages be $A$, $B$ and $C$, not on one line. Where is the sum of the three distances

$$f(x) = |x - A| + |x - B| + |x - C|$$

as small as possible?

::live ana-second-order/well

There is no simple formula for the best place. But $f$ is a sum of distances, so it is convex. We know then that any lowest point nearby is the best of all. We only have to recognise one.

:::pause
The distance $|x - A|$ has at $x \ne A$ the derivative $h \mapsto \langle u, h\rangle$, where $u$ is the vector of length $1$ that points from $A$ to $x$. What must hold at a best place that is none of the villages? Which angles does this give?
+++
The derivative of $f$ is $0$, so the three unit vectors that point away from the villages add up to $0$. Then they are the sides of [a triangle with three equal sides][^strings]. So any two of them make an angle of $120^\circ$. From the well, one sees each pair of villages under an angle of $120^\circ$.
:::

[^strings]: ![strings]
  Three strings pull with the same force. They balance only if the angles between them are equal.

And conversely, if there is a place from which one sees the villages under three angles of $120^\circ$, then the derivative is $0$ there. By the chord argument a convex function has its least value where its derivative is $0$: on the way to a lower point $b$ the chord gives it a rate of at most $f(b) - f(a) < 0$ at the start. So this place is the best.

There is not always such a place. If the angle of the triangle at $A$ is at least $120^\circ$, then the best place is the village $A$ itself. At $A$ the function has no derivative, but this does not matter.

:::pause
Let $v$ and $w$ be the vectors of length $1$ that point from $A$ to $B$ and to $C$, and let $\alpha$ be the angle between them. You leave $A$ in the direction $e$, with $|e| = 1$. At what rate does the sum of the distances begin to change? When is this rate nowhere negative?
+++
The distance from $A$ grows at the rate $1$. The distance from $B$ changes at the rate $-\langle v, e\rangle$ at the start, and that from $C$ at the rate $-\langle w, e\rangle$. Together this is $1 - \langle v + w, e\rangle$. It is at least $0$ for all $e$ exactly if $|v + w| \le 1$. Now $|v + w|^2 = 2 + 2\cos\alpha$, and this is at most $1$ exactly if $\cos\alpha \le -\frac12$, so for $\alpha \ge 120^\circ$.

If the function went down to a lower point $b$, then on the way from $A$ to $b$ the chord would give it a negative rate at the start. So if no rate is negative, $A$ is the best place.
:::

So two different answers come from one thought: *a convex function that does not go down at once in any direction does not go down at all.*

::drills well

:::recall guess
This was your guess about the land.
:::

:::write whole-proof proof | From nearby to everywhere, with nothing in front of you
Let $f$ be a function on $\mathbb R^n$ for which $f$ and $Df$ are differentiable everywhere, and let $D^2f(x)(h, h) \ge 0$ for all $x$ and $h$. Let $Df(a) = 0$. Show that $f(a) \le f(b)$ for all $b$. Is it enough that $D^2f(a)(h, h) \ge 0$ at the one point $a$?
+++ hint
Look at $f$ on the segment from $a$ to $b$.
+++
Let $\varphi(t) = f(a + t(b - a))$ for real $t$. Then $\varphi'(t) = Df(a + t(b - a))(b - a)$ and $\varphi''(t) = D^2f(a + t(b - a))(b - a, b - a) \ge 0$. So $\varphi'$ does not fall. Since $\varphi'(0) = Df(a)(b - a) = 0$, we have $\varphi'(t) \ge 0$ for $t \ge 0$. So $\varphi$ does not fall on $[0, 1]$, and $f(a) = \varphi(0) \le \varphi(1) = f(b)$.

It is not enough to know this at $a$. For $f(x) = x^3$ on the line and $a = 0$ we have $f'(0) = f''(0) = 0$, and $f(-1) < f(0)$. Even if the form at $a$ is positive for all $h \ne 0$, the land $x^2 + y^2(1 - x)^3$ shows that $f(b)$ can be smaller far away.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On the line, if the only level place is a hollow, it is the lowest place of all. In the plane this is false, since the way out may have its pass at infinity.
- A function is convex if its graph is never above a chord. Then each lowest point nearby is the lowest of all, since the ground goes down at once towards a lower point.
- With second derivatives one tests it like this: the form must be nowhere negative, at every point.
- Sums, largest values and distances give convex functions without calculation. So one can know that a problem has no false solutions before one can solve it.
:::

## Problems

:::write strictly proof | Only one best place
A function $f$ is *strictly* convex if $f((1 - t)x + ty) < (1 - t)f(x) + tf(y)$ for $x \ne y$ and $0 < t < 1$. Show that such a function has at most one lowest point. Then show that the sum of the distances from three villages that do not lie on one line has exactly one lowest point.
+++ hint
When is the triangle inequality $|u + v| \le |u| + |v|$ an equation?
+++
If $a \ne b$ were both lowest, with the value $m$, then $f\left(\frac{a + b}2\right) < m$, which is impossible.

For the villages: a lowest point exists. Outside a large ball $f$ is larger than at $A$, and on the closed ball the continuous function $f$ has a least value. For uniqueness let $x \ne y$ and $0 < t < 1$. The inequality for the distance from $p$ is an equation only if one of $(1 - t)(x - p)$ and $t(y - p)$ is a multiple of the other with a factor that is at least $0$. Then $p$ lies on the line through $x$ and $y$. The three villages do not all lie on this line. So for at least one of them the inequality is strict, and $f$ is strictly convex.
:::

:::write tangents proof | Above every tangent
Let $f$ be a differentiable function on $\mathbb R^n$. Show that $f$ is convex if and only if $f(y) \ge f(x) + Df(x)(y - x)$ for all $x$ and $y$. What does this say about the graph? Conclude that $e^x \ge 1 + x$ for all real $x$.
+++ hint
For one direction divide by $t$ and let $t \to 0$. For the other take the point $z = (1 - t)x + ty$ and look from there at $x$ and at $y$.
+++
Let $f$ be convex and $0 < t \le 1$. Then $f(x + t(y - x)) \le f(x) + t(f(y) - f(x))$, so
$$\frac{f(x + t(y - x)) - f(x)}t \le f(y) - f(x) .$$
For $t \to 0$ the left side tends to $Df(x)(y - x)$.

Now let the inequality hold for all pairs, and let $z = (1 - t)x + ty$ with $0 \le t \le 1$. Then $f(x) \ge f(z) + Df(z)(x - z)$ and $f(y) \ge f(z) + Df(z)(y - z)$. Multiply by $1 - t$ and by $t$, and add. Since $(1 - t)(x - z) + t(y - z) = 0$, we get $(1 - t)f(x) + tf(y) \ge f(z)$.

So a differentiable function is convex exactly if its graph is nowhere below one of its tangent planes. The second derivative of $e^x$ is $e^x > 0$, so $e^x$ is convex, and its tangent at $0$ is $1 + x$.
:::

:::write eigen proof | The largest eigenvalue
For a real symmetric $n \times n$ matrix $A$ let $\mu(A)$ be its largest eigenvalue. Show that $\mu$ is a convex function on the space of these matrices. Is the least eigenvalue convex too? Conclude that $\mu\!\left(\frac{A + B}2\right) \le \max(\mu(A), \mu(B))$.
+++ hint
$\mu(A)$ is the largest value of $\langle Ax, x\rangle$ for $|x| = 1$.
+++
For a fixed $x$ the function $A \mapsto \langle Ax, x\rangle$ is linear, so it is convex. And $\mu(A)$ is the largest of these numbers over all $x$ with $|x| = 1$. For such an $x$ and $0 \le t \le 1$
$$\langle((1 - t)A + tB)x, x\rangle = (1 - t)\langle Ax, x\rangle + t\langle Bx, x\rangle \le (1 - t)\mu(A) + t\mu(B) .$$
This holds for each $x$, so also for the one at which the left side is largest.

The least eigenvalue of $A$ is $-\mu(-A)$. So its negative is convex. For $n \ge 2$ it is not convex itself: for the diagonal matrices $A$ and $B$ with the entries $1, 0, 0, \dots$ and $0, 1, 1, \dots$ the least eigenvalue is $0$, and for $\frac{A + B}2$ it is $\frac12$.

For $t = \frac12$ we get $\mu\!\left(\frac{A + B}2\right) \le \frac{\mu(A) + \mu(B)}2 \le \max(\mu(A), \mu(B))$.
:::
