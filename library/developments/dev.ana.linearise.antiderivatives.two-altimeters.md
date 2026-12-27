---
id: dev.ana.linearise.antiderivatives.two-altimeters
title: How far apart can two maps with the same derivative be?
status: draft
commission: the reading "what-same-derivative-means" of the inquiry "best-linear" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.linearise.antiderivatives.two-altimeters/checks/
mathematics: dev.ana.linearise.antiderivatives.two-altimeters/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Two friends walk in the mountains, each with an altimeter on the wrist. Such a watch knows nothing about the sea. It only feels how much it goes up or down, and adds this to the number that was set at the beginning. In the morning one friend set $800$ metres, the other one guessed $760$.

At noon the first watch shows $1950$. What does the second one show? $1910$, of course. The two disagree about every single place, and they agree about every climb.

In the afternoon they take a boat to an island. On the water the watches are switched off, and on the other side each friend sets a new number. Now the first shows $10$ metres and the second $25$.

:::write guess line
Two functions have the same slope at every place where they are defined. Do they differ by one constant? What does the island say?
:::

## A bound along the road

We know the reason on the line: [a bound for the speed bounds the way][^speed]. Now let $f$ be a map between normed spaces, defined on [an open part][^open] $U$ of $V$. At each point $x$ it has a [derivative][^derivative] $Df(x)$, a linear map with a norm. Suppose that $\|Df(x)\| \le M$ everywhere. How far can $f(a)$ and $f(b)$ be apart?

[^speed]: If $u$ takes a time to a vector of a normed space, with the velocity $u'(t)$, and $\|u'(t)\| \le M$ for $0 \le t \le 1$, then $\|u(1) - u(0)\| \le M$. [What does the sign of a slope say?](/read/dev.ana.deriv.sign.under-your-feet)

[^open]: Around each of its points a whole ball belongs to $U$.

[^derivative]: For small steps $h$ the value $f(x + h)$ is $f(x) + Df(x)h$, up to an error that is small in comparison with $h$. [What takes the place of the slope?](/read/dev.ana.linearise.derivative.step-that-vanished)

:::pause
Go from $a$ to $b$ on the straight way: at the time $t$ be at the point $a + t(b - a)$, for $0 \le t \le 1$. With which velocity does the value of $f$ move? Which bound follows? What must you know about the straight way?
+++
Let $u(t) = f(a + t(b - a))$. The traveller has the velocity $b - a$. By the chain rule $u'(t) = Df(a + t(b - a))(b - a)$, and its length is at most $M\,\|b - a\|$. So $\|f(b) - f(a)\| = \|u(1) - u(0)\| \le M\,\|b - a\|$.

For this the whole segment from $a$ to $b$ must lie in $U$.
:::

:::atom ana.linearise.growth | Along a segment, and over all of a piece
Let $U$ be an open part of a normed space $V$, and let $f$ be a map from $U$ to a normed space $W$ that is differentiable at every point.

- Let the segment from $a$ to $b$ lie in $U$, and let $\|Df(x)\| \le M$ for all $x$ on it. Then $\|f(b) - f(a)\| \le M\,\|b - a\|$.
- If $\|Df(x) - A\| \le M$ on this segment for one bounded linear map $A$, then $\|f(b) - f(a) - A(b - a)\| \le M\,\|b - a\|$.
- If $U$ is [connected][^connected] and $Df(x) = 0$ for all $x$ in $U$, then $f$ is constant.
:::

:::aloud
$\|Df(x) - A\| \le M$ | the norm of D f of x minus A is at most M
$\|f(b) - f(a)\|$ | the norm of f of b minus f of a
:::

[^connected]: One piece: $U$ is not made of two non-empty open parts without a common point.

The second point is the first one, used for the map $f(x) - Ax$. It says: where the derivative is close to $A$ all along the way, the change of $f$ is close to $A(b - a)$, in comparison with the length of the way.

Is the segment really needed? Think of [the ramp of a car park][^ramp]. Two cars stand one above the other, three metres apart. By road it is a whole round.

[^ramp]: ![ramp]
  In red what is taken away from the plane: the point $0$ and all points to the left of it on the axis. The angle is a function on the rest. In green a way from one of the two points to the other.

:::pause
Let $U$ be the plane without the points $(x, 0)$ with $x \le 0$. For a point of $U$ let $\theta$ be its angle, between $-\pi$ and $\pi$. At the distance $r$ from $0$ the derivative of $\theta$ has the norm $\frac1r$, for a step of the length $s$ along the circle changes the angle by $\frac sr$, and a step outwards does not change it. Compare the values of $\theta$ at the points $(-2, 0.1)$ and $(-2, -0.1)$ with the bound. Why is this no contradiction?
+++
The points have the distance $0.2$, and between them, outside the cut, the derivative has a norm of at most $\frac12$. So one might expect that the angles differ by at most $0.1$. But the angles are nearly $\pi$ and nearly $-\pi$. They differ by more than $6$. The segment between the two points crosses the cut, so it does not lie in $U$. Whoever wants to go from one to the other in $U$ must walk round $0$.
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
4. In school one learns: all functions on the numbers except $0$ with the slope $\frac1x$ are $\ln|x| + c$ with a number $c$. What is wrong with this?
+++ hint
In a ball the segment from the centre to any other point lies in the ball.
+++
1. The bound along the segment from the centre to any other point of the ball is $0$ times its length. So the value is everywhere that of the centre.
2. Let $x$ be in $U_1$. Around $x$ there is a ball in $U$, and on it $f$ has the value $f(x) = f(a)$. So the ball lies in $U_1$. If $x$ is in $U_2$, $f$ has on the ball the value $f(x) \ne f(a)$. So the ball lies in $U_2$.
3. $U$ is made of $U_1$ and $U_2$, which are open and have no common point. $U_1$ contains $a$. As $U$ is connected, $U_2$ must be empty.
4. The numbers except $0$ are two pieces. On each piece one may choose a constant of its own: $\ln x + c$ for $x > 0$ and $\ln(-x) + d$ for $x < 0$. The formula from school forgets all those with $c \ne d$.
:::

So two maps with the same derivative differ by a constant [*on each piece*][^pieces]. The derivative does not tell how large this constant is. But it is the same everywhere on the piece. For $f_1 - f_2$ has the derivative $0$.

[^pieces]: A *piece* of an open $U$ is an open and connected part of $U$, not empty, that is not contained in a larger one of this kind. Each point of $U$ lies in exactly one piece.

::live ana-linearise/two-pieces

::drills pieces

## One value is enough

Turn it round. Let a derivative be prescribed: for every $x$ in $U$ a bounded linear map $g(x)$ from $V$ to $W$. We look for all maps $f$ with $Df = g$. One calls them [*antiderivatives*][^shifts] of $g$.

[^shifts]: ![shifts]
  On the left four antiderivatives of the same $g$ on an interval: one curve, shifted up and down. On the right two antiderivatives of $\frac1x$, one of them in red. Each half may be shifted by itself.

:::atom ana.linearise.antiderivatives | A space without an origin
Let $U$ be an open and connected part of a normed space $V$, not empty, and let $g$ give a bounded linear map from $V$ to a normed space $W$ for each $x$ in $U$. Suppose that $g$ has an antiderivative.

- Adding a vector $w$ of $W$ to an antiderivative gives an antiderivative. For any two $f_1$ and $f_2$ there is exactly one $w$ with $f_2 = f_1 + w$.
- For each $a$ in $U$ and each $w_0$ in $W$ there is exactly one antiderivative with $f(a) = w_0$.
- The difference $f(y) - f(x)$ is the same for all of them.
:::

We have met this form before. [The points of a plane][^torsor] have differences, but none of them is zero by nature. The antiderivatives of $g$ have differences, too, namely vectors of $W$, and none of them is the first. The letter $c$ in $f + c$ is not a carelessness. It says that an origin is still to be chosen.

[^torsor]: Points without an origin: [What can one do with points when none of them is zero?](/read/dev.grp.actions.torsor.points-without-origin) The two altimeters are such points. In the mountains their difference is $40$ metres, the same at every place.

And what everybody agrees on, whichever origin they have chosen, are the climbs $f(y) - f(x)$. Let $g$ be continuous on an open interval, with numbers as values. Then for $x \le y$ the climb [is the integral][^number]:

$$\int_x^yg(t)\,dt = f(y) - f(x) .$$

:::aloud
$\int_x^yg(t)\,dt$ | the integral from x to y of g of t, d t
$\ln|x|$ | the natural logarithm of the absolute value of x
:::

[^number]: On the line the linear map $g(t)$ multiplies by a number, and this number is again called $g(t)$. If $g$ is not continuous, the integral need not exist.

The left side does not know about any choice. On the right each choice gives the same.

:::note
*The same form in linear algebra.* If a linear equation $Lx = b$ has a solution, [all its solutions](/read/dev.lin.spaces.solutions.one-and-all) are this one plus the solutions of $Lx = 0$. Here the equation is $Df = g$. It is linear in $f$, and on one piece the solutions of $Df = 0$ are the constants.
:::

The theorem says: suppose that there is one. On an open interval every continuous $g$ with numbers as values [has an antiderivative][^area]. In the plane this is different.

[^area]: The area under $g$ up to $x$: [Why are area and slope inverse to each other?](/read/dev.ana.integral.fundamental-one.broken-milometer)

:::pause
Is there a function $f$ on the plane whose derivative at $(x, y)$ takes each step $(h, k)$ to $-yh + xk$? Go from $(0, 0)$ to $(1, 1)$ by two routes: first to the right and then up, or first up and then to the right.
+++
To the right along $y = 0$ the slope is $0$. Then up along $x = 1$ it is $1$. So $f(1, 1) - f(0, 0) = 0 + 1 = 1$.

Up along $x = 0$ the slope is $0$. Then to the right along $y = 1$ it is $-1$. So $f(1, 1) - f(0, 0) = 0 - 1 = -1$.

Both cannot be true. There is no such function. Its hills would be like [the stairs in a picture][^stairs] on which one climbs all the time and comes back to where one was.
:::

[^stairs]: M. C. Escher drew them, after an idea of L. S. and R. Penrose. Second derivatives will give a first test for whether a prescribed rule can be a derivative.


::live ana-linearise/roads

So before one looks for an antiderivative in the plane, one should ask whether different routes give the same difference.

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
2. Take the usual length in the plane. Let $U$ be the ring of all points with a distance between $1$ and $2$ from $0$, and let $f$ be a function on $U$ with numbers as values and $\|Df(x)\| \le M$. Show that any two values differ by at most $8M$.
3. Show that every two points of a connected open $U$ can be joined by a road.
+++ hint
For the second part go straight towards $0$ or away from it, and then along the sides of a polygon with many corners. For the third part look at all points that can be reached from $a$, and at all others.
+++
1. Add the bounds of the segments, and use the triangle inequality for the values at the corners.
2. Let the points have the distances $r \le s$ from $0$. Go from the farther one straight towards $0$ to the distance $r$. This is at most $1$. Then go round on the shorter side near the circle of radius $r$, on a polygon with many corners on this circle. All its sides are chords, so its length is at most $\pi r < 2\pi$. With enough corners it stays in the ring, for $r > 1$. Together this is less than $1 + 2\pi < 8$.
3. Let $U_1$ be the set of all points that can be reached from $a$, and $U_2$ the rest. Around a point $x$ of $U$ take a ball in $U$. All its points can be reached from $x$ on one segment, and $x$ from them. So with $x$ the whole ball lies in $U_1$, or the whole ball lies in $U_2$. Both sets are open, and $U_1$ is not empty. As $U$ is connected, $U_2$ is empty.
:::

:::write powers proof | Two ways to compare powers
Let $A$ and $B$ be square matrices of the same size, with $\|A\| \le r$ and $\|B\| \le r$ in a norm with $\|XY\| \le \|X\|\,\|Y\|$. Let $m \ge 1$. We want to show

$$\|A^m - B^m\| \le m\,r^{m - 1}\,\|A - B\| .$$

1. Prove it with the derivative of $X^m$, which is $H \mapsto \sum_{j = 0}^{m - 1}X^jHX^{m - 1 - j}$. Which segment do you use?
2. Prove it without any derivative, by exchanging one factor at a time.
3. Let $r > 0$, and let the matrix $1$ have the norm $1$. Show that the factor $m\,r^{m - 1}$ cannot be made smaller, if it is to serve for all such $A$ and $B$.
+++ hint
For the second part add up the differences $A^{m - j}B^j - A^{m - j - 1}B^{j + 1}$.
+++
1. On the segment from $A$ to $B$ every matrix has a norm of at most $r$, by the triangle inequality. There the derivative takes $H$ to a sum of $m$ terms, each with a norm of at most $r^{m - 1}\|H\|$. So its norm is at most $m\,r^{m - 1}$. Use the bound along the segment.
2. $A^m - B^m = \sum_{j = 0}^{m - 1}A^{m - 1 - j}(A - B)B^j$, since neighbours cancel. Each of the $m$ terms has a norm of at most $r^{m - 1}\|A - B\|$.
3. Already for numbers: let $A = r$ and $B = r - s$ with $0 < s \le r$. Then $\frac{A^m - B^m}{A - B}$ comes as close as we like to the slope $m\,r^{m - 1}$, if $s$ is small. For matrices take $r$ and $r - s$ times the matrix $1$. They have the norms $r$ and $r - s$.
:::
