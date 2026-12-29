---
id: dev.ana.pieces.best.rope-with-one-corner
title: Why is the calculated answer nearly the best one?
status: draft
commission: the reading "best-up-to-factor" of the inquiry "finite-pieces" in docs/proposals/levels (issue 1645, lane numerical)
checks: dev.ana.pieces.best.rope-with-one-corner/checks/
mathematics: dev.ana.pieces.best.rope-with-one-corner/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A string is stretched between two hooks at the distance $1$ and carries an even load. Its height above the line of the hooks, pulled upwards by the load, is

$$u(x) = \tfrac12x(1 - x) ,$$

with $\frac18$ in the middle. Somebody does not know this. They want to calculate the shape, but they allow themselves only two straight pieces with one corner in the middle. This is a very poor picture of a curve. They set up [one equation for the one unknown height][^tent], solve it, and get $\frac18$. Exactly.

[^tent]: ![tent]
  The string and the best that one corner in the middle can do.

They try again with three corners, at the places $0.1$, $0.3$ and $0.7$. The three heights are exactly right again.

:::write guess line
A polygon is never the true shape. How can a calculation that only knows polygons hit the true shape exactly at its corners?
:::

## Questions to a string

Let the load at the place $x$ be $f(x)$, upwards. In the right units the shape satisfies $-u'' = f$ with $u(0) = u(1) = 0$. A polygon has no second derivative at its corners, so one cannot simply put it into this equation. One has to ask in another way.

Take any function $v$ that is $0$ at both ends, multiply the equation by it, and integrate. Integration by parts moves one derivative to $v$:

$$\int_0^1u'v'\,dx = \int_0^1fv\,dx .$$

Each $v$ asks the string a question, and the true shape answers all of them rightly. In this form only first derivatives occur, and polygons have those, except at the corners.

Now choose the corners, and let $V$ be the space of all functions that are $0$ at both ends and straight between neighbouring corners. If there is any load, no function in $V$ answers all questions rightly. But there are as many unknown heights as corners. So we can demand the right answer to as many questions, and it is natural to take [those that $V$ itself can ask][^galerkin]:

$$\int_0^1u_V'v'\,dx = \int_0^1fv\,dx \qquad\text{for all }v \in V .$$

[^galerkin]: In general the element $u_V$ of a subspace that answers all questions of this subspace rightly is called the [Galerkin solution](/atom/ana.pieces.galerkin).

:::pause
Let $f = 1$, with one corner in the middle. Then $V$ consists of the multiples $U\varphi$ of the tent $\varphi$ with the height $1$. Which equation does $U$ satisfy?
+++
The slopes of $\varphi$ are $2$ and $-2$. With $v = \varphi$ the left side is $U\int\varphi'^2 = 4U$. The right side is the area of the tent, $\frac12$. So $U = \frac18$.
:::

Why is this the true height? Do not calculate the polygon. Take the one whose corners lie on the true shape, call it $w$, and test it. For $v \in V$

$$\int_0^1(u - w)'v'\,dx$$

is a sum over the pieces. On each piece $v'$ is a constant, and the integral of $(u - w)'$ is the difference of $u - w$ between its two ends. There $u$ and $w$ agree. [So the integral is $0$.][^between] The polygon $w$ gives the same answers as $u$ to all questions from $V$, and so it is the calculated one.

[^between]: ![between]
  On this piece the string is steeper than the chord first, and then less steep. On every piece the mean of its slope is the slope of the chord.

:::atom ana.pieces.string-exact | A string that is right at the corners
Let $f$ be continuous and $-u'' = f$ on $[0, 1]$ with $u(0) = u(1) = 0$. For any choice of corners there is exactly one $u_V \in V$ that answers all questions from $V$ rightly, and

$$u_V = u\quad\text{at every corner.}$$

If the longest piece has the length $h$ and $|f| \le M$, then $|u - u_V| \le \frac{Mh^2}8$ everywhere.
:::

::drills tent

Now hang your own load on the string, and pull the corners where you like.

::live ana-pieces/own-rope

## The nearest one

That the heights at the corners are exact is a gift of this one equation. Already for $-u'' + u = f$ it is gone. But something remains, and it holds very generally.

Let us write $a(u, v) = \int u'v'\,dx$ and $f(v) = \int fv\,dx$. The true $u$ satisfies $a(u, v) = f(v)$ for all allowed $v$, and $u_V$ does so for all $v$ in $V$. Subtract:

$$a(u - u_V,\ v) = 0 \qquad\text{for all }v \in V .$$

The space cannot see the error. If $a$ is an inner product, this says that the error is perpendicular to $V$. Then $u_V$ is [the foot of the perpendicular][^foot] from $u$ to $V$, and by Pythagoras nothing in $V$ is nearer to $u$.

[^foot]: ![foot]
  As with [the shadow of a stick on a table](/read/dev.lin.nearest.shadow.stick-and-table), only that the table is a space of functions.

This is remarkable. We do not know $u$, and yet we have found the element of $V$ that is nearest to it. One must only see how nearness is measured here: $a(v, v) = \int v'^2$. It is [the energy][^energy] that one needs to stretch the string into the shape $v$, up to a factor. So nearest means that the *slopes* are as right as possible, in the mean of squares.

[^energy]: This is the energy for small slopes. The string itself does the same: among all shapes the true one makes the energy, less the work of the load, as small as possible.

:::pause
Somebody calculates with a space $V$, and then with a larger one that contains it. Can the error, measured in this way, become greater?
+++
No. The second calculation finds the nearest element of the larger space, and the first result is one of its elements.
:::

## When something flows

Many laws have a direction. A river carries warm water along, while the heat also spreads a little. For the temperature $u$ between two places where it is kept at $0$, with an even source, such a law is

$$-\varepsilon u'' + u' = 1, \qquad u(0) = u(1) = 0 ,$$

with a small number $\varepsilon > 0$ for the spreading. Now the questions are $a(u, v) = \int(\varepsilon u'v' + u'v)\,dx$. This form is not symmetric, and no angle belongs to it. The error is still unseen by $V$, but "perpendicular" has lost its meaning. Is there anything left?

What we need are two bounds. In a Hilbert space with the norm $\|\cdot\|$ let

$$|a(v, w)| \le C\,\|v\|\,\|w\|, \qquad a(v, v) \ge c\,\|v\|^2$$

with $0 < c \le C$. The second one says that no $v$ other than $0$ is invisible to itself.

:::pause
Let $e = u - u_V$ be the error and $v$ any element of $V$. Why is $a(e, e) = a(e, u - v)$?
+++
The difference is $a(e,\ e - (u - v)) = a(e,\ v - u_V)$. As $v - u_V$ lies in $V$, this is $0$.
:::

Therefore $c\|e\|^2 \le a(e, e) = a(e, u - v) \le C\|e\|\|u - v\|$. Divide by $c\|e\|$.

:::atom ana.pieces.cea | Céa's lemma
Under these two bounds there is exactly one calculated solution $u_V$ in each subspace $V$ of finite dimension, and

$$\|u - u_V\| \le \frac Cc\,\|u - v\|$$

for every $v \in V$.

If $a$ is symmetric, then $u_V$ is the element of $V$ that is nearest to $u$ in the norm $\sqrt{a(v, v)}$.
:::

This is a strange and strong statement. It turns a question about equations into one about pictures: *how well can functions from $V$ imitate $u$ at all?* If they can, the calculation finds a good one by itself.

::drills near

## What the factor hides

Up to a factor. For the string the factor is $1$. For the river with $\varepsilon = \frac1{100}$, measured by the slopes, one can take $c = \varepsilon$ and $C = 1 + \varepsilon$, so $\frac Cc = 101$. Is this only a weakness of the proof?

The true solution rises evenly, nearly like $u = x$, and close to the right end it [falls to $0$ in a thin layer][^layer]. Its thickness is about $\varepsilon$. Here is what one gets with ten equal pieces, near the right end:

| place | $0.6$ | $0.7$ | $0.8$ | $0.9$ | $1$ |
|---|---|---|---|---|---|
| calculated | $0.42$ | $1.02$ | $0.37$ | $1.60$ | $0$ |
| true | $0.60$ | $0.70$ | $0.80$ | $0.90$ | $0$ |

[^layer]: ![layer]
  The true solution for $\varepsilon = \frac1{100}$, and the calculated one with ten pieces.

The layer is much thinner than a piece. No polygon in $V$ can imitate it, and it would be no shame to miss it. But the calculation spoils the river far away from it too. The polygon with the true heights at all corners lies in $V$ as well, and its heights are much nearer to the truth. With two pieces it is much worse: the calculated height in the middle is $12.5$, in place of almost $\frac12$.

In the table the *slopes* are only about $1.3$ times as wrong as they have to be, since no polygon with these corners can follow the layer. But with two pieces this quotient grows beyond every bound as $\varepsilon \to 0$. So a large factor is [not only a weakness of the proof][^grows].

[^grows]: With two pieces the calculated height in the middle is $\frac1{8\varepsilon}$. For $\varepsilon \to 0$ the error of the slopes grows beyond every fixed multiple of the smallest possible one.

:::atom ana.pieces.layer | A current that is too strong for the pieces
Let $\varepsilon > 0$ and $h = \frac1m$ with $m \ge 2$, and calculate the solution of $-\varepsilon u'' + u' = 1$, $u(0) = u(1) = 0$, with $m$ equal pieces. If $h > 2\varepsilon$, the difference between $x$ and the calculated height grows and falls in turns from corner to corner. If $h \le 2\varepsilon$, it does not.
:::

The reason is an old acquaintance. On equal pieces the equation compares both neighbours in the same way, although the water comes only from the left. We know from [the river on a grid](/read/dev.ana.grid.reach.news-too-late) that this is dangerous. One can take short pieces where the layer is, or give more weight to the side from which the water comes.

::drills layer

::live ana-pieces/own-current

:::recall guess
What had you thought about the corners?
:::

:::write whole-proof proof | The nearest, up to a factor
Let $H$ be a real Hilbert space and $a$ bilinear with $|a(v, w)| \le C\|v\|\|w\|$ and $a(v, v) \ge c\|v\|^2$ for all $v, w$, where $0 < c \le C$. Let $V$ be a subspace, and let $u \in H$ and $u_V \in V$ satisfy $a(u - u_V, v) = 0$ for all $v \in V$. Prove that $\|u - u_V\| \le \frac Cc\|u - v\|$ for all $v \in V$. If $a$ is symmetric, show that $\frac Cc$ can be replaced by $\sqrt{\frac Cc}$.
+++ hint
For the second part, use $a(u - v, u - v) = a(e, e) + a(u_V - v, u_V - v)$ with $e = u - u_V$.
+++
Let $e = u - u_V$ and $v \in V$. Then $u - v = e + (u_V - v)$, and $u_V - v \in V$. So $a(e, u - v) = a(e, e)$, and
$$\begin{aligned} c\|e\|^2 \le a(e, e) &= a(e, u - v) \\ &\le C\|e\|\|u - v\| . \end{aligned}$$
If $e = 0$, there is nothing to show. Otherwise divide by $c\|e\|$.

Let $a$ be symmetric and $d = u_V - v$. Then $a(e, d) = 0$ and $a(d, e) = a(e, d) = 0$. So $a(u - v, u - v) = a(e, e) + a(d, d) \ge a(e, e)$, and
$$\begin{aligned} c\|e\|^2 \le a(e, e) &\le a(u - v, u - v) \\ &\le C\|u - v\|^2 . \end{aligned}$$
Divide by $c$ and take the root.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One replaces an equation by questions, and then allows only the questions and the answers of a small space.
- The error is unseen by the space. For a symmetric form this means that the calculated solution is the nearest one, measured by the energy.
- Without symmetry it is the nearest up to the factor $\frac Cc$. If this is moderate, one only has to ask how well the space can imitate the solution.
- If something is carried along much more than it spreads, the factor is large, and the calculation can zigzag.
:::

## Problems

:::write best-corner proof | Where should the corner be?
The string carries the even load $f = 1$. You may use one corner, at a place $p$ of your choice. For which $p$ is the error $\int_0^1(u' - u_V')^2dx$ smallest?
+++ hint
On each piece $u'$ is a straight line, and $u_V'$ is its mean.
+++
At the corner and at the ends $u_V$ agrees with $u$. So on each piece the slope of $u_V$ is the mean of $u'$. As $u' = \frac12 - x$ has the slope $-1$, on a piece of the length $L$ the difference $u' - u_V'$ is $-(x - \mu)$, where $\mu$ is the middle of the piece. Its square has the integral
$$2\int_0^{L/2}t^2\,dt = \frac{L^3}{12} .$$
So the error is $\frac1{12}\bigl(p^3 + (1 - p)^3\bigr) = \frac1{12}(1 - 3p + 3p^2)$. This is smallest for $p = \frac12$, with the value $\frac1{48}$.
:::

:::write spring proof | The gift is gone
A string lies in a soft bed that pulls it back: $-u'' + u = 1$ with $u(0) = u(1) = 0$. Calculate it with one corner in the middle. Compare with the true height $1 - \frac1{\cosh(1/2)} \approx 0.1132$. At which place does the proof for the corners break down?
+++ hint
The questions are now $\int(u'v' + uv) = \int v$. You need $\int\varphi^2$ for the tent $\varphi$ with the height $1$.
+++
For the tent, $\int\varphi'^2 = 4$ and $\int\varphi^2 = 2\int_0^{1/2}(2x)^2dx = \frac13$. So $U\bigl(4 + \frac13\bigr) = \frac12$ and $U = \frac3{26} \approx 0.1154$. This is near to the true height, but not equal to it.

Let $w$ be the polygon with the true heights at the corners. In the proof one now needs $\int(u - w)'v' + \int(u - w)v = 0$. The first integral is $0$ as before. The second one need not be. Here $u$ lies above $w$ between the corners, so for $v = \varphi$ it is positive.
:::
