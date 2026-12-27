---
id: dev.ana.linearise.critical.every-direction-up
title: What does the second derivative decide?
status: draft
commission: the reading "what-second-derivative-decide" of the inquiry "second-order" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.ana.linearise.critical.every-direction-up/checks/
mathematics: dev.ana.linearise.critical.every-direction-up/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody stands at a level place in a wide landscape and looks along a straight line. In front of them the ground goes up, and behind them, too. They turn a little and look along another line. Again it goes up on both sides. They turn round slowly and try every direction, and it is always the same.

So they stand at the lowest place of a hollow, and water would collect at their feet.

:::write guess line
Is this right? If you are sure, say why. If you are not, where could the water run off?
:::

## Two parabolas

Let the height of the ground be

$$f(x, y) = (y - x^2)(y - 2x^2) .$$

The person stands at $(0, 0)$, at the height $0$. The straight lines through this point are $y = mx$ for all numbers $m$, and the vertical line $x = 0$.

:::pause
Calculate $f$ along $y = mx$, first for $m \ne 0$, then for $m = 0$, and along $x = 0$. Is it positive on both sides?
+++
For $m \ne 0$ we get $f(x, mx) = (mx - x^2)(mx - 2x^2) = x^2(m - x)(m - 2x)$. For small $x \ne 0$ both brackets have the sign of $m$, so the product is positive. For $m = 0$ we get $f(x, 0) = 2x^4$, and on the vertical line $f(0, y) = y^2$. So the ground goes up along *every* straight line, on both sides.
:::

Now do not go straight on. Walk along the curve $y = \frac32x^2$, which runs [between the two parabolas][^parabolas]. There

$$f\!\left(x, \tfrac32x^2\right) = \left(\tfrac12x^2\right)\left(-\tfrac12x^2\right) = -\tfrac14x^4 .$$

[^parabolas]: ![parabolas]
  Above the upper parabola and below the lower one the height is positive. Between them it is negative.

This is lower than $0$, as close to the starting point as you like. The water runs off, along a valley that is bent. No straight line finds it.

How is this possible? Look again at the line $y = mx$ with $m > 0$. The height is positive as long as $x < \frac m2$. After that the line enters the region between the parabolas.

| $m$ | the ground goes up at least until |
|---:|---:|
| $1$ | $x = 0.5$ |
| $0.1$ | $x = 0.05$ |
| $0.01$ | $x = 0.005$ |

Each line has a stretch of its own on which all is well. But the stretches become shorter and shorter, the more the line turns towards the $x$-axis. There is no *common* stretch for all directions. This is the whole trouble, and this page is about how to get such a common stretch.

::live ana-linearise/turn-line

::drills lines

## A formula of second order

Near a point $a$ a differentiable function is $f(a) + Df(a)h$, with an error that is small in comparison with $h$. Where the ground is level, $Df(a) = 0$. Then this says only that $f(a + h) - f(a)$ is small in comparison with $h$. One must look more closely.

In one variable we know what comes next: $f(a) + f'(a)h + \frac12f''(a)h^2$, with [an error that is small even in comparison with $h^2$][^taylor]. In several variables the place of $f''(a)h^2$ is taken by the *second derivative*. The derivative $Df(x)$ is a linear map, and it changes with $x$. How it changes at $a$, for a small step $h$, is again a linear map, and we may apply it to a second step $k$. The number that comes out is $D^2f(a)(h, k)$. It is linear in $h$ and in $k$, and [the order of the two steps does not matter][^symmetric].

[^taylor]: [How well does a polynomial follow a function?](/read/dev.ana.deriv.taylor.wandering-centre)

[^symmetric]: That is, $D^2f(a)(h, k) = D^2f(a)(k, h)$. [Does it matter in which direction one differentiates first?](/read/dev.ana.linearise.symmetric.four-corners)

In coordinates $D^2f(a)$ is a table, the matrix of the second partial derivatives. For $h = (s, t)$ we have

$$D^2f(a)(h, h) = f_{xx}\,s^2 + 2f_{xy}\,st + f_{yy}\,t^2 .$$

:::atom ana.linearise.second-order | The formula of second order
Let $f$ be a real function on an open set $U$ of $\mathbb R^n$ that is differentiable at every point of $U$, and let $Df$ be differentiable at the point $a$. Then

$$\begin{aligned}f(a + h) = f(a) &+ Df(a)h \\ &+ \tfrac12D^2f(a)(h, h) + r(h) ,\end{aligned}$$

where $\frac{r(h)}{|h|^2} \to 0$ for $h \to 0$.
:::

Where does it come from? Everything that we want to know about the error $r(h)$ is hidden in its derivative.

:::write error proof | The error is small
Let $r(h)$ be defined by the formula. Show that $Dr(h) = Df(a + h) - Df(a) - D^2f(a)(h, \cdot\,)$, where the last term is the linear map $k \mapsto D^2f(a)(h, k)$. Deduce that for every $\varepsilon > 0$ we have $|r(h)| \le \varepsilon\,|h|^2$ if $h$ is small enough.
+++ hint
For the first part: what is the derivative of $h \mapsto D^2f(a)(h, h)$? For the second: what does it mean that $Df$ is differentiable at $a$? Then use that [a bound for the derivative bounds the change][^segment].
+++
We have $r(h) = f(a + h) - f(a) - Df(a)h - \frac12D^2f(a)(h, h)$. If $h$ is changed by $k$, the last term changes by $\frac12\bigl(D^2f(a)(h, k) + D^2f(a)(k, h)\bigr)$ and something of second order in $k$. By symmetry this is $D^2f(a)(h, k)$. This gives the formula for $Dr(h)$.

That $Df$ is differentiable at $a$ means that $Df(a + h) - Df(a) - D^2f(a)(h, \cdot\,)$ is small in comparison with $h$. So there is $\delta > 0$ with $\|Dr(h)\| \le \varepsilon\,|h|$ for all $h$ with $|h| < \delta$. On the segment from $0$ to such an $h$ the norm of $Dr$ is at most $\varepsilon\,|h|$ everywhere. So $|r(h) - r(0)| \le \varepsilon\,|h| \cdot |h|$. And $r(0) = 0$.
:::

[^segment]: If the norm of the derivative is at most $M$ on a segment, the function changes on it by at most $M$ times the length. [How far apart can two maps with the same derivative be?](/read/dev.ana.linearise.antiderivatives.two-altimeters)

## A common stretch

Now let the ground be level at $a$, so $Df(a) = 0$. Write $Q(h) = D^2f(a)(h, h)$. Then

$$f(a + h) - f(a) = \tfrac12Q(h) + r(h) .$$

Suppose that $Q(h) > 0$ for all $h \ne 0$. It is tempting to say: the error is small in comparison with $Q(h)$, so the difference is positive, and we are done. But the error is small in comparison with $|h|^2$. Perhaps $Q(h)$ is itself much smaller than $|h|^2$ in some directions, and smaller and smaller as the direction turns. This was just what happened between the parabolas.

:::pause
We have $Q(ch) = c^2Q(h)$ for every number $c$. So it is enough to know $Q$ on the vectors of length $1$. Why is there a number $m > 0$ with $Q(u) \ge m$ for *all* vectors $u$ of length $1$?
+++
The vectors of length $1$ form a closed and bounded set in $\mathbb R^n$, and $Q$ is continuous. So $Q$ [has a least value on it][^compact], and it takes this value at some vector $u_0$ of length $1$. Since $u_0 \ne 0$, the least value $m = Q(u_0)$ is positive. Consequently $Q(h) \ge m\,|h|^2$ for all $h$.
:::

[^compact]: On a closed and bounded set of $\mathbb R^n$ that is not empty, a continuous function has a least value. For an interval: [What does a closed interval give?](/read/dev.ana.cont.extreme.fastest-kilometre)

This is the common stretch. Now take $\varepsilon = \frac m4$. For all small $h$, *in whatever direction*, $|r(h)| \le \frac m4|h|^2$. So

$$f(a + h) - f(a) \ge \tfrac m2|h|^2 - \tfrac m4|h|^2 = \tfrac m4|h|^2 ,$$

and this is positive for $h \ne 0$. Near $a$ the ground lies above a round bowl.

:::atom ana.linearise.critical | The test at a level place
Let $f$ be a differentiable real function on an open set of $\mathbb R^n$, let $Df(a) = 0$, let $Df$ be differentiable at $a$, and let $Q(h) = D^2f(a)(h, h)$.

(a) If $Q(h) > 0$ for all $h \ne 0$, then $f$ has a strict local minimum at $a$.

(b) If $Q(h) < 0$ for all $h \ne 0$, then $f$ has a strict local maximum at $a$.

(c) If $Q$ takes both signs, then $f$ has neither at $a$.

(d) If $f$ has a local minimum at $a$, then $Q(h) \ge 0$ for all $h$. If it has a local maximum, then $Q(h) \le 0$ for all $h$.
:::

:::pause
Prove part (c). Here straight lines are enough. Why?
+++
Let $Q(h) > 0$. Along the line $a + th$ we have $f(a + th) - f(a) = \frac12t^2Q(h) + r(th)$, and the error is small in comparison with $t^2$. So the difference is positive for small $t \ne 0$. In the same way it is negative along a line with $Q(h) < 0$. To show that a point is *not* a minimum, one line on which the ground goes down is enough. To show that it *is* one, all lines together are not. The same argument shows part (d): if $Q(h) < 0$ for some $h$, then $f$ takes smaller values as close to $a$ as one likes.
:::

We call the three cases of the test a *pit*, a *peak* and a *pass*. [On a map][^three] one can tell them apart: around a pit or a peak the contour lines are closed, and at a pass two of them cross.

[^three]: ![three]
  A pit, a pass, and a level valley. In the valley $Q$ is $0$ in one direction.

And if $Q$ is never negative, but $0$ in some direction? Then the test says nothing.

:::pause
Compare $x^2 + y^4$, $x^2 - y^4$ and $x^2 + y^3$ at $(0, 0)$. What is $Q$? Which of them have a minimum there?
+++
In all three cases $Q(s, t) = 2s^2$, since the terms with $y$ do not appear at second order. But $x^2 + y^4$ has a strict minimum, and the other two have none, as one sees on the line $x = 0$. The second derivative cannot tell them apart. The two parabolas are such a case as well: $f = y^2 - 3x^2y + 2x^4$, so $Q(s, t) = 2t^2$, and this is $0$ in the direction of the $x$-axis.
:::

::drills test

## How to see the signs

It remains to see whether a form $Q(s, t) = As^2 + 2Bst + Ct^2$ is positive. A glance at the pure terms is not enough.

:::pause
Is $x^2 + 4xy + y^2$ a pit at $(0, 0)$? Both pure second derivatives are $2$. Try the line $y = -x$, and then complete the square.
+++
On $y = -x$ we get $x^2 - 4x^2 + x^2 = -2x^2$, which is negative. Completing the square gives $(x + 2y)^2 - 3y^2$, a square with a plus and one with a minus. It is a pass. Along both axes one goes up, but in between one goes down.
:::

The same calculation settles all cases with two variables. For $A \ne 0$

$$\begin{aligned}&As^2 + 2Bst + Ct^2 \\ &\quad= A\left(s + \tfrac BAt\right)^2 + \frac{AC - B^2}A\,t^2 .\end{aligned}$$

So the form is positive for all $(s, t) \ne (0, 0)$ exactly if $A > 0$ and $AC - B^2 > 0$. It is negative for all of them exactly if $A < 0$ and $AC - B^2 > 0$. And if $AC - B^2 < 0$, it takes both signs. (This is true for $A = 0$ as well. Then $B \ne 0$, and one sees it at $2Bst + Ct^2 = t\,(2Bs + Ct)$.) In more variables one goes on [completing squares][^forms], or uses the determinants of [the corners of the matrix](/atom/lin.forms.definite-minors).

::live ana-linearise/own-form

[^forms]: How many squares with a plus and how many with a minus appear does not depend on the way one has chosen. [What does a form say without lengths?](/read/dev.lin.nearest.form.perpendicular-to-itself)

Take [a landscape that we have seen on a map][^crossing], $f(x, y) = x^3 + y^3 - 3xy$. Its level places are $(0, 0)$ and $(1, 1)$. The matrix of the second derivatives is

$$\begin{pmatrix}6x & -3\\ -3 & 6y\end{pmatrix} .$$

[^crossing]: [When does an equation make one unknown a function of the others?](/read/dev.ana.contract.implicit-function.lines-that-cross)

At $(0, 0)$ we have $AC - B^2 = -9$. This is a pass, and the contour lines cross there. At $(1, 1)$ we have $A = 6$ and $AC - B^2 = 27$. This is a pit, and there is a loop around it.

:::note
*Even more is true.* Suppose that all partial derivatives of all orders exist and are continuous, and that $\det D^2f(a) \ne 0$. Then one can bend the coordinates near $a$ so that $f$ becomes *exactly* $f(a) \pm y_1^2 \pm \dots \pm y_n^2$. No error is left. [Morse's lemma](/atom/top.morse.lemma) says this. We do not prove it here.
:::

## What the sphere has done

The heart of the proof was the least value of $Q$ on the unit sphere. For this we needed that every sequence of unit vectors has a convergent subsequence, and this is true because there are only finitely many coordinates.

With infinitely many it goes wrong. Take all sequences $x = (x_1, x_2, \dots)$ for which $\sum x_n^2$ is finite, and

$$f(x) = \sum_{n \ge 1}\left(\frac{x_n^2}n - x_n^3\right) .$$

At $0$ the ground is level, and $Q(h) = \sum\frac{2h_n^2}n$ is positive for every $h \ne 0$. But the $n$th unit vector gives $\frac2n$, and these numbers come as close to $0$ as one likes. There is no common $m$. And in fact go only the distance $\frac2n$ in the $n$th direction: the height there is $\frac4{n^3} - \frac8{n^3} = -\frac4{n^3}$. So close to $0$ there are lower places, for each $n$ one that is nearer.

In endless dimension, therefore, one must *demand* that $Q(h) \ge m\,|h|^2$. In finite dimension one gets it for nothing. This is why a first course may write "positive" and be done.

::drills signs

## From memory

:::recall guess
If the ground goes up along every straight line through a point, then this point need not be a local minimum. If the second derivative at a level place is positive in every direction, it is one.
:::

:::note
*What is the difference?* In both sentences every direction is good. What does the second one have that the first does not? Where does the proof use it?
:::

:::write whole-proof proof | A pit
Let $f(a + h) = f(a) + \frac12Q(h) + r(h)$ for all small $h$ in $\mathbb R^n$, with $\frac{r(h)}{|h|^2} \to 0$, where $Q$ is a continuous function with $Q(ch) = c^2Q(h)$ for all numbers $c$. Let $Q(h) > 0$ for all $h \ne 0$. Show that there is $\delta > 0$ such that $f(a + h) > f(a)$ for all $h$ with $0 < |h| < \delta$.
+++ hint
Which set of directions is closed and bounded?
+++
The set of all $u$ in $\mathbb R^n$ with $|u| = 1$ is closed and bounded. So $Q$ has a least value $m$ on it, and it takes this value. So $m > 0$. For $h \ne 0$ let $h = |h|\,u$. Then $Q(h) = |h|^2Q(u) \ge m\,|h|^2$.

Choose $\delta > 0$ so that $|r(h)| \le \frac m4|h|^2$ for all $h$ with $0 < |h| < \delta$. For these $h$ we get $f(a + h) - f(a) \ge \frac m2|h|^2 - \frac m4|h|^2 = \frac m4|h|^2 > 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To look along all lines, one by one, is not enough. One needs a stretch that is common to all directions.
- Near a point $f$ is a polynomial of second degree, with an error that is small in comparison with the square of the distance.
- At a level place the second derivative decides, if it is positive in every direction, or negative in every direction, or takes both signs. If it is $0$ in some direction and does not take both signs, it does not decide.
- Two positive pure second derivatives do not make a pit. Complete the square.
- The unit sphere of $\mathbb R^n$ is closed and bounded. This gives the common margin.
:::

## Problems

:::write three-places proof | Three level places
Find all level places of $f(x, y) = x^4 + y^4 - 4xy$, and say for each what it is. Then show that the lowest of them is the lowest place of the whole landscape. For this, write $f(x, y) + 2$ as a sum of squares.
+++ hint
Begin with $(x^2 - y^2)^2$. What is missing?
+++
$f_x = 4x^3 - 4y$ and $f_y = 4y^3 - 4x$. Both are $0$ if $y = x^3$ and $x = y^3$, so $x = x^9$. This gives $(0, 0)$, $(1, 1)$ and $(-1, -1)$. The second derivatives are $f_{xx} = 12x^2$, $f_{xy} = -4$ and $f_{yy} = 12y^2$. At $(0, 0)$ we have $AC - B^2 = -16$, a pass. At the other two $A = 12$ and $AC - B^2 = 128$, two pits, both at the height $-2$.

The test says only that they are lowest nearby. But
$$(x^2 - y^2)^2 + 2(xy - 1)^2 = f(x, y) + 2 .$$
So $f(x, y) \ge -2$ everywhere, with equality only if $x^2 = y^2$ and $xy = 1$, that is, at the two pits.
:::

:::write other-side proof | A common stretch is enough
Let $f$ be a function on the plane. Suppose there is *one* number $\delta > 0$ such that for every vector $u$ of length $1$ we have $f(tu) > f(0)$ for all $t$ with $0 < t < \delta$. Show that $f$ has a strict local minimum at $0$. Then find, for $f = (y - x^2)(y - 2x^2)$ and $u = (\cos\varphi, \sin\varphi)$ with a small $\varphi > 0$, how far one may go.
+++ hint
In the second part solve $\sin\varphi \cdot t = 2t^2\cos^2\varphi$.
+++
Every point $x$ with $0 < |x| < \delta$ is $tu$ with $t = |x|$ and $u = \frac x{|x|}$. So $f(x) > f(0)$.

For the two parabolas $f(tu) = t^2\,(\sin\varphi - t\cos^2\varphi)(\sin\varphi - 2t\cos^2\varphi)$. This is positive until $t = \frac{\sin\varphi}{2\cos^2\varphi}$, and then it is negative for a while. For $\varphi \to 0$ this distance goes to $0$. So no $\delta > 0$ serves for all directions.
:::

A pit is the lowest place nearby. [When is it the lowest of all?](/read/dev.ana.optimisation.convex.road-and-land)
