---
id: dev.top.hyperbolic-dynamics.stable.who-comes-in
title: Which points still come in when one direction pulls and another pushes?
status: draft
commission: the reading "which-points-come-in" of the inquiry "fixed" in docs/proposals/levels
checks: dev.top.hyperbolic-dynamics.stable.who-comes-in/checks/
mathematics: dev.top.hyperbolic-dynamics.stable.who-comes-in/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Repeat the step
$$F(x, y) = \bigl(\tfrac x2,\ 2y + x^2\bigr) .$$
Its linear part halves $x$ and doubles $y$. So one expects that the points with $y = 0$ come in to $(0, 0)$ and that all others are thrown out.

Try it with $(1, 0)$. You get $\bigl(\frac12, 1\bigr)$, then $\bigl(\frac14, \frac94\bigr)$, then $\bigl(\frac18, \frac{73}{16}\bigr)$. You are thrown out, upwards.

:::write guess line
Is there any point with $x = 1$ that comes in? If yes, where would you look for it?
:::

## Between up and down

Start lower, at $(1, -1)$: $\bigl(\frac12, -1\bigr)$, $\bigl(\frac14, -\frac74\bigr)$, $\bigl(\frac18, -\frac{55}{16}\bigr)$. Now you are thrown out downwards. So look in between.

::live top-fixed/saddle

| start | after two steps | after four | after eight |
|---|---|---|---|
| $(1, -0.5)$ | $0.25$ | $1.14$ | $18.29$ |
| $(1, -0.6)$ | $-0.15$ | $-0.46$ | $-7.31$ |
| $(1, -0.57)$ | $-0.03$ | $0.02$ | $0.37$ |

The table shows the second coordinate. From $-0.5$ and from $-0.57$ one goes up in the end, from $-0.6$ down. The nearer one comes to a certain number, the longer it takes until the decision falls.

:::pause between
Explain why there must be a point in between that is thrown neither up nor down.
+++
Those starts $(1, y)$ from which one gets above some height at some time form an open set, and so do those from which one gets low enough: once $y > 0$, the second coordinate grows without end, and once $y < -x^2$, it falls without end. Both sets are open, they do not meet, and neither is empty. [An interval cannot consist of two such sets](/read/dev.top.connected.intervals.nobody-at-a-border). So there is a start that belongs to neither.
:::

And this point comes in. For it always $-x^2 \le y \le 0$, and $x$ tends to $0$.

The same can be said for each other $x$. So above each $x$ there is a point that comes in, and together they form a curve through $(0, 0)$. It is not the line $y = 0$ of the eigenvector. It only touches it.

:::pause guess-curve
Which kind of curve would you try? You have the points $(1, y_1)$ and $\bigl(\frac12, 2y_1 + 1\bigr)$ on it, with $y_1 \approx -0.571$.
+++
The second coordinate at $\frac12$ is about $-0.143$, a quarter of that at $1$. So try a parabola $y = c\,x^2$. Which $c$ is right, the closing problem asks.
:::

:::recall guess
This was your guess about points with $x = 1$. Compare:
:::

There is exactly one, and it lies a little below the axis, near $(1, -0.571)$.

## Look for the whole orbit

For the general case there will be no formula. Let $F$ have a [hyperbolic matrix](/read/dev.top.hyperbolic-dynamics.hartman.four-is-two-squared) $A$ at the fixed point $0$. Write each point as $x = x^s + x^u$, with a part that $A$ shrinks and a part that $A$ enlarges. We give the first part, $x^s = \xi$, and look for the second one such that the orbit comes in.

The difficulty is that the right $x^u$ is visible only at the end of all time. A small mistake shows itself much later. So we should not look for a point and then calculate its future. *We look for the whole orbit at once*, with its future as the unknown. This is an idea of Oskar Perron.

Near $0$ let $F(x) = Ax + \varphi(x)$, where $\varphi$ changes slowly: $|\varphi(x) - \varphi(y)| \le \varepsilon\,|x - y|$. An orbit is a sequence $x_0, x_1, x_2, \dots$ with $x_{k+1} = Ax_k + \varphi(x_k)$. We want one that stays bounded.

:::pause two-directions
Split this equation into its two parts. Which one would you solve for $x_{k+1}$, and which one for $x_k$?
+++
The part that shrinks forwards: $x_{k+1}^s = Ax_k^s + \varphi^s(x_k)$, beginning with $x_0^s = \xi$. The part that grows backwards:
$$x_k^u = A^{-1}\bigl(x_{k+1}^u - \varphi^u(x_k)\bigr) .$$
In both an unknown is multiplied by a map that shrinks.
:::

The first part is computed from the past, beginning with $\xi$. The second part is computed *from the future*. It has no beginning. It needs none, since [every mistake about the far future shrinks on its way back to the present][^perron].

[^perron]: ![perron]
  The arrows show from which value a value is computed. Below the shrinking part, from left to right. Above the growing part, from right to left.

:::write perron proof | One orbit for each beginning
Let $|\cdot|$ be a norm that fits $A$ with the factor $\lambda$, and let $\lambda + \varepsilon = \mu < 1$ and $\varphi(0) = 0$. Show that for each $\xi$ there is exactly one bounded sequence $(x_k)$ with $x_{k+1} = Ax_k + \varphi(x_k)$ for all $k$ and $x_0^s = \xi$. Show also that $|x_k| \le |\xi|$ for all $k$.
+++ hint
The two equations send a bounded sequence to a new one. How far apart are the images of two sequences? The space of bounded sequences is complete.
+++
Let $T$ send a bounded sequence $x = (x_k)$ to the sequence with
$$\begin{aligned} (Tx)_0^s &= \xi , \\ (Tx)_{k+1}^s &= Ax_k^s + \varphi^s(x_k) , \\ (Tx)_k^u &= A^{-1}\bigl(x_{k+1}^u - \varphi^u(x_k)\bigr) . \end{aligned}$$
A bounded sequence solves our problem exactly if $Tx = x$. Let $D$ be the largest distance between the terms of two sequences, more exactly the supremum. The parts in $E^s$ of the images differ by at most $\lambda D + \varepsilon D$, and those in $E^u$ by at most $\lambda(D + \varepsilon D)$, which is not more. So $T$ is a contraction with the factor $\mu$, and [it has exactly one fixed point](/read/dev.ana.contract.banach.repeating-a-step).

For this fixed point let $M = \sup_k|x_k|$. As $\varphi(0) = 0$, we have $|\varphi(x_k)| \le \varepsilon M$. So each part of each term is at most $\max(|\xi|, \mu M)$, and $M \le \max(|\xi|, \mu M)$. As $\mu < 1$, this gives $M \le |\xi|$.
:::

So $\xi$ determines the orbit, and the orbit determines its first point $\xi + g(\xi)$, where $g(\xi) = x_0^u$. *The points that stay near form the graph of a function $g$ over the space $E^s$.*

And they do not only stay near. They come in. For each point of the orbit is again the beginning of such an orbit, so $|x_k| \le |x_k^s|$: the growing part is never larger than the shrinking one. So
$$|x_{k+1}| \le |x_{k+1}^s| \le \lambda\,|x_k^s| + \varepsilon\,|x_k| \le \mu\,|x_k| .$$

:::atom top.hyperbolic-dynamics.stable | The stable manifold
Let $F$ be continuously differentiable near $0 \in \mathbb R^n$ with $F(0) = 0$ and a hyperbolic matrix $A = DF(0)$. Take a fitting norm with the factor $\lambda$, and let $\lambda < \mu < 1$. For all small enough $r > 0$ let $W$ be the set of all points of the ball $|x| < r$ whose whole orbit is defined and stays in this ball. Then

- $W$ is the graph of a map $g$ from the ball in $E^s$ to the ball in $E^u$,
- $|F^k(x)| \le \mu^k|x|$ for all $x \in W$ and all $k$, so the points of $W$ tend to $0$,
- $g$ is continuously differentiable, with $g(0) = 0$ and $Dg(0) = 0$.
:::

The last part says that $W$ is smooth and touches $E^s$. We quote it. One gets it from [the implicit function theorem](/atom/ana.contract.implicit-function), used for whole sequences in place of points.

One calls $W$ the *local stable manifold*. The curve in our example is one. What goes *out* of the point belongs to the inverse map in the same way, and forms the *unstable manifold*.

::drills manifold

## Near, and only near

"Whose whole orbit stays in the ball": this condition is not a detail. All other points of the ball have to leave it at some time. But what do they do afterwards?

:::pause return
Can a point leave the ball, travel about and come back, and in the end tend to $0$ all the same? Would it be in $W$?
+++
Nothing forbids it. The theorem knows only the ball. Such a point is not in $W$, because its orbit leaves the ball. But from some time on its orbit is in $W$: if it tends to $0$, it is at last in the ball for ever.
:::

So the set of *all* points that tend to $0$ consists of $W$ and all points that get into $W$ at some time. It can be long and wound. If it comes back to the saddle and crosses the curve of the points that go out, [very complicated motions](/atom/top.hyperbolic-dynamics.horseshoe) can arise. Poincaré found this in the problem of three bodies, and he wrote that he did not even try to draw the figure.

The [theorem of Hartman and Grobman](/read/dev.top.hyperbolic-dynamics.hartman.four-is-two-squared) gives such a set as well: carry $E^s$ back by the change of names. But the names are only continuous. That the points that come in form a *smooth* surface is new.

::drills near

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- At a saddle there are points that come in, though the smallest mistake throws one out. They form a smooth surface that touches the directions in which the matrix shrinks.
- In the example it is between those that go up and those that go down.
- To find such an orbit, take the whole orbit as the unknown. Compute the shrinking part from the past and the growing part from the future.
- The theorem speaks about orbits that stay in a small ball. Others may leave it, come back and still arrive.
:::

## Problems

:::write series proof | The place as a sum over the future
Let $F(x, y) = \bigl(\frac x2,\ 2y + q(x)\bigr)$ with a bounded continuous function $q$ on the line, $q(0) = 0$. Show that for each $x$ exactly one $y$ belongs to a bounded orbit, and write it as a series. Test the formula on $q(x) = x^2$, for which it is true as well.
+++ hint
Solve $y_{k+1} = 2y_k + q(x_k)$ for $y_k$ and insert it into itself.
+++
$y_k = \frac12y_{k+1} - \frac12q(x_k)$. So
$$y_0 = -\tfrac12q(x_0) - \tfrac14q(x_1) - \dots - \tfrac1{2^n}q(x_{n-1}) + \tfrac1{2^n}y_n .$$
If the orbit is bounded, the last term tends to $0$, and
$$y = -\sum_{k \ge 0}\frac{q(2^{-k}x)}{2^{k+1}} .$$
Conversely the series converges, because $q$ is bounded, and with this $y$ all $y_k$ are given by the same formula with $2^{-k}x$ in place of $x$. So they are at most $\sup|q|$.

For $q(x) = x^2$ the orbit has bounded $x_k$, and the same calculation holds. It gives $y = -\frac{x^2}2\sum_k\bigl(\frac18\bigr)^k = -\frac{x^2}2\cdot\frac87 = -\frac47x^2$.
:::

:::write away proof | How fast one is thrown out
In the opening example let $(1, y)$ and $(1, y + \eta)$ be two starts. How far apart are their second coordinates after $n$ steps? What does this say about finding the point that comes in by trying with a calculator that shows ten digits?
+++ hint
The term $x^2$ is the same for both.
+++
The first coordinates are equal at each time. So the difference of the second ones is doubled in each step, and after $n$ steps it is $2^n\eta$. An error of $10^{-10}$ becomes $1$ after about $33$ steps. So with ten digits one can follow the orbit for some thirty steps and no longer, however carefully one tries. On the other hand one can use this to find the point: whoever sees after $33$ steps whether the point goes up or down knows ten digits of the start.
:::

:::write both-ways proof | In and out
Let $F(x, y) = \bigl(\frac x2 + y^2,\ 2y\bigr)$. Which points stay near $(0, 0)$ for ever? And which points have a past that tends to $(0, 0)$?
+++ hint
Look at the second coordinate first. For the past look for a curve $x = c\,y^2$.
+++
The second coordinate is doubled. So only the points with $y = 0$ can stay near, and they do: $(x, 0)$ goes to $\bigl(\frac x2, 0\bigr)$. The set that comes in is exactly the line $y = 0$.

The curve $x = c\,y^2$ goes to the points $\bigl((\frac c2 + 1)y^2,\ 2y\bigr)$. They lie on the curve if $\frac c2 + 1 = 4c$, so $c = \frac27$. On this curve the inverse step halves $y$, so the past of each point tends to $(0, 0)$. With $w = x - \frac27y^2$ the step becomes $(w, y) \mapsto \bigl(\frac w2, 2y\bigr)$, since $\frac x2 + y^2 - \frac87y^2 = \frac x2 - \frac17y^2 = \frac w2$. Backwards $w$ is doubled in each step, so no other point has a past that tends to $(0, 0)$.
:::

::problem x.top.fixed.find-the-curve
