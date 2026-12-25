---
id: dev.ana.linearise.antiderivatives.two-altimeters
title: How far apart can two maps with the same derivative be?
status: draft
commission: the reading "what-same-derivative-means" of the inquiry "best-linear" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.linearise.antiderivatives.two-altimeters/checks/
mathematics: dev.ana.linearise.antiderivatives.two-altimeters/mathematics.yaml
assumes: []
---

Two friends walk in the mountains, each with an altimeter on the wrist. Such a watch knows nothing about the sea. It only feels how much it goes up or down, and adds this to the number that was set at the beginning. In the morning one friend set $800$ metres, the other one guessed $760$.

At noon the first watch shows $1950$. What does the second one show? $1910$, of course. The two disagree about every single place, and they agree about every climb.

In the afternoon they take a boat to an island. A boat has no hills, but let us suppose that the watches are switched off on the water, and that each friend sets a new number on the other side. Now the first shows $10$ metres and the second $25$.

:::write guess line
Two functions have the same slope at every place where they are defined. Do they differ by one constant? What does the island say?
:::

## A bound along the road

We know the reason on the line: [a bound for the speed bounds the way][^speed]. Now let $f$ be a map between normed spaces, defined on [an open part][^open] $U$ of $V$. At each point $x$ it has a [derivative][^derivative] $Df(x)$, a linear map with a norm. Suppose that $\|Df(x)\| \le M$ everywhere. How far can $f(a)$ and $f(b)$ be apart?

[^speed]: If $u$ takes a time to a vector, and $\|u'(t)\| \le M$ for $0 \le t \le 1$, then $\|u(1) - u(0)\| \le M$. [What does the sign of a slope say?](/read/dev.ana.deriv.sign.under-your-feet)

[^open]: Around each of its points a whole ball belongs to $U$.

[^derivative]: For small steps $h$ the value $f(x + h)$ is $f(x) + Df(x)h$, up to an error that is small in comparison with $h$. [What takes the place of the slope?](/read/dev.ana.linearise.derivative.step-that-vanished)

:::pause
Go from $a$ to $b$ on the straight way: at the time $t$ be at the point $a + t(b - a)$, for $0 \le t \le 1$. With which velocity does the value of $f$ move? Which bound follows? What must you know about the straight way?
+++
Let $u(t) = f(a + t(b - a))$. The traveller has the velocity $b - a$. By the chain rule $u'(t) = Df(a + t(b - a))(b - a)$, and its length is at most $M\,\|b - a\|$. So $\|f(b) - f(a)\| = \|u(1) - u(0)\| \le M\,\|b - a\|$.

For this the whole segment from $a$ to $b$ must lie in $U$.
:::

:::atom ana.linearise.growth | Along a segment, and over all of a piece
Let $f$ be differentiable at every point of an open part $U$ of a normed space.

- Let the segment from $a$ to $b$ lie in $U$, and let $\|Df(x)\| \le M$ for all $x$ on it. Then $\|f(b) - f(a)\| \le M\,\|b - a\|$.
- If $\|Df(x) - A\| \le M$ on this segment for one bounded linear map $A$, then $\|f(b) - f(a) - A(b - a)\| \le M\,\|b - a\|$.
- If $U$ is [connected][^connected] and $Df(x) = 0$ for all $x$ in $U$, then $f$ is constant.
:::

[^connected]: One piece: $U$ is not made of two non-empty open parts without a common point.

The second point is the first one, used for the map $f(x) - Ax$. It says: where the derivative hardly changes, $f$ hardly differs from a linear rule.

Is the segment really needed? Think of [the ramp of a car park][^ramp]. Two cars stand one above the other, three metres apart. By road it is a whole round.

[^ramp]: ![ramp]
  The plane without the points to the left of $0$ on the axis, and the angle as a function on it. The two points are close to each other, but no segment in $U$ joins them.

:::pause
Let $U$ be the plane without the points $(x, 0)$ with $x \le 0$. For a point of $U$ let $\theta$ be its angle, between $-\pi$ and $\pi$. At the distance $r$ from $0$ the derivative of $\theta$ has the norm $\frac1r$. Compare the values of $\theta$ at the points $(-2, 0.1)$ and $(-2, -0.1)$. Why is this no contradiction?
+++
The points have the distance $0.2$, and near them the derivative has a norm of at most $\frac12$. But the angles are nearly $\pi$ and nearly $-\pi$. They differ by more than $6$. The segment between the two points crosses the cut, so it does not lie in $U$. Whoever wants to go from one to the other in $U$ must walk round $0$.
:::

::drills road

## No change anywhere

Now let the derivative be $0$ everywhere. On a segment nothing changes. And on all of $U$?

:::atom ana.linearise.false-zero | Slope zero, so constant?
Let $U$ be an open set of real numbers, and let $f$ be a function on $U$ with $f'(x) = 0$ for all $x$ in $U$. Then $f$ is constant.
:::

This is false. The island shows why: let $U$ be all numbers except $0$, and let $f$ be $0$ to the left and $1$ to the right.

:::write piece proof | From ball to ball
Let $U$ be an open part of a normed space, and let $f$ have the derivative $0$ at every point of $U$.

1. Show that $f$ is constant on every ball that lies in $U$.
2. Let $a$ be a point of $U$. Let $U_1$ be the set of all points of $U$ where $f$ has the value $f(a)$, and $U_2$ the set of all other points of $U$. Show that both sets are open.
3. Conclude: if $U$ is connected, $f$ is constant.
4. In school one learns that all functions with the slope $\frac1x$ are $\ln|x| + c$. What is wrong with this?
+++ hint
In a ball the segment from the centre to any other point lies in the ball.
+++
1. From the centre to any point of the ball the bound along the segment gives $0 \cdot \|b - a\| = 0$. So the value is everywhere that of the centre.
2. Let $x$ be in $U_1$. Around $x$ there is a ball in $U$, and on it $f$ has the value $f(x) = f(a)$. So the ball lies in $U_1$. If $x$ is in $U_2$, $f$ has on the ball the value $f(x) \ne f(a)$. So the ball lies in $U_2$.
3. $U$ is made of $U_1$ and $U_2$, which are open and have no common point. $U_1$ contains $a$. As $U$ is connected, $U_2$ must be empty.
4. The numbers except $0$ are two pieces. On each piece one may choose a constant of its own: $\ln x + c$ for $x > 0$ and $\ln(-x) + d$ for $x < 0$.
:::

So two maps with the same derivative differ by a constant *on each piece*. For $f_1 - f_2$ has the derivative $0$.

::drills pieces

## One value is enough

Turn it round. Let a derivative be prescribed: for every $x$ in $U$ a linear map $g(x)$. We look for all maps $f$ with $Df = g$. One calls them [*antiderivatives*][^shifts] of $g$.

[^shifts]: ![shifts]
  On the left some functions with the same slope on one interval: one curve, shifted up and down. On the right the set has two pieces, and each piece may be shifted by itself.

:::atom ana.linearise.antiderivatives | A space without an origin
Let $U$ be an open and connected part of a normed space, not empty, and let $g$ give a bounded linear map from $V$ to $W$ for each $x$ in $U$. Suppose that $g$ has an antiderivative.

- Adding a vector $w$ of $W$ to an antiderivative gives an antiderivative. For any two $f_1$ and $f_2$ there is exactly one $w$ with $f_2 = f_1 + w$.
- For each $a$ in $U$ and each $w_0$ in $W$ there is exactly one antiderivative with $f(a) = w_0$.
- The difference $f(y) - f(x)$ is the same for all of them.
:::

We have met this form before. The [times of a day][^torsor] have differences, but no time is zero by nature. The antiderivatives of $g$ have differences, too, namely vectors of $W$, and none of them is the first. "$+\,c$" is not a carelessness. It is the choice of an origin.

[^torsor]: Points without an origin: [What is a set of points that knows only differences?](/read/dev.grp.actions.torsor.points-without-origin) The altimeters are such points, and a climb is a difference.

And what everybody agrees on, whichever origin they have chosen, are the climbs. For functions on an interval this is the integral:

$$\int_x^yg(t)\,dt = f(y) - f(x) .$$

The left side does not know about any choice. On the right each choice gives the same.

:::note
*The same form in linear algebra.* All solutions of a linear equation $Lx = b$ are one solution plus the solutions of $Lx = 0$. Here the equation is $Df = g$. It is linear in $f$, and on one piece the solutions of $Df = 0$ are the constants.
:::

The theorem says "suppose". On an interval every continuous $g$ [has an antiderivative][^area]. In the plane this is different.

[^area]: The area under $g$ up to $x$: [Why are area and slope inverse to each other?](/read/dev.ana.integral.fundamental-one.broken-milometer)

:::pause
Is there a function $f$ on the plane whose derivative at $(x, y)$ takes each step $(h, k)$ to $-yh + xk$? Go from $(0, 0)$ to $(1, 1)$ in two ways: first to the right and then up, or first up and then to the right.
+++
To the right along $y = 0$ the slope is $0$. Then up along $x = 1$ it is $1$. So $f(1, 1) - f(0, 0) = 0 + 1 = 1$.

Up along $x = 0$ the slope is $0$. Then to the right along $y = 1$ it is $-1$. So $f(1, 1) - f(0, 0) = 0 - 1 = -1$.

Both cannot be true. There is no such function. Its hills would be like [the stairs in a picture][^stairs] on which one climbs all the time and comes back to where one was.
:::

[^stairs]: M. C. Escher drew them, after an idea of L. S. and R. Penrose. When a prescribed derivative is one, we shall ask with second derivatives.


So before one looks for an antiderivative in the plane, one should ask whether different ways give the same.

::proofs road

::drills origin

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $\|Df\| \le M$ along the segment from $a$ to $b$, then $f(a)$ and $f(b)$ are at most $M\,\|b - a\|$ apart.
- If the derivative is $0$ on an open set, $f$ is constant on each connected piece. The constants of different pieces have nothing to do with each other.
- On a connected open set the maps with a given derivative, if there are any, differ by constants. One value picks out one of them.
- The differences $f(y) - f(x)$ do not depend on the choice.
- In the plane not every continuous rule is the derivative of a function.
:::

## Problems

:::write roads proof | As far as the road
Let $f$ be differentiable at every point of an open part $U$ of a normed space, with $\|Df(x)\| \le M$ for all $x$ in $U$.

1. A *road* in $U$ from $a$ to $b$ consists of finitely many segments in $U$, each beginning where the last one ended. Show that $\|f(b) - f(a)\|$ is at most $M$ times the length of any road from $a$ to $b$.
2. Let $U$ be the ring of all points of the plane with a distance between $1$ and $2$ from $0$, and let $f$ be a function on $U$ with numbers as values and $\|Df(x)\| \le M$. Show that any two values differ by at most $8M$.
3. Show that every two points of a connected open $U$ can be joined by a road.
+++ hint
For the second part go straight towards $0$ or away from it, and then along the sides of a polygon with many corners. For the third part look at all points that can be reached from $a$, and at all others.
+++
1. Add the bounds of the segments, and use the triangle inequality for the values at the corners.
2. Let the points have the distances $r \le s$ from $0$. Go from the farther one straight towards $0$ to the distance $r$. This is at most $1$. Then go round on the shorter side near the circle of radius $r$, on a polygon with many corners on this circle. All its sides are chords, so its length is at most $\pi r < 2\pi$. With enough corners it stays in the ring, for $r > 1$. Together this is less than $1 + 2\pi < 8$.
3. Let $U_1$ be the set of all points that can be reached from $a$, and $U_2$ the rest. Around a point $x$ of $U$ take a ball in $U$. All its points can be reached from $x$ on one segment, and $x$ from them. So with $x$ the whole ball lies in $U_1$, or the whole ball lies in $U_2$. Both sets are open, and $U_1$ is not empty. So $U_2$ is empty.
:::

:::write powers proof | Two ways to compare powers
Let $A$ and $B$ be square matrices of the same size, with $\|A\| \le r$ and $\|B\| \le r$ in a norm with $\|XY\| \le \|X\|\,\|Y\|$. Let $m \ge 1$. We want to show

$$\|A^m - B^m\| \le m\,r^{m - 1}\,\|A - B\| .$$

1. Prove it with the derivative of $X^m$, which is $H \mapsto \sum_{j = 0}^{m - 1}X^jHX^{m - 1 - j}$. Which segment do you use?
2. Prove it without any derivative, by exchanging one factor at a time.
3. Show that the factor $m\,r^{m - 1}$ cannot be made smaller, if it is to serve for all such $A$ and $B$.
+++ hint
For the second part add up the differences $A^{m - j}B^j - A^{m - j - 1}B^{j + 1}$.
+++
1. On the segment from $A$ to $B$ every matrix has a norm of at most $r$, by the triangle inequality. There the derivative takes $H$ to a sum of $m$ terms of at most the length $r^{m - 1}\|H\|$. So its norm is at most $m\,r^{m - 1}$. Use the bound along the segment.
2. $A^m - B^m = \sum_{j = 0}^{m - 1}A^{m - 1 - j}(A - B)B^j$, since neighbours cancel. Each of the $m$ terms has at most the length $r^{m - 1}\|A - B\|$.
3. Already for numbers: let $A = r$ and $B = r - s$ with a small $s > 0$. Then $\frac{A^m - B^m}{A - B}$ comes as close as we like to the slope $m\,r^{m - 1}$. For matrices take $r$ and $r - s$ times the matrix $1$.
:::
