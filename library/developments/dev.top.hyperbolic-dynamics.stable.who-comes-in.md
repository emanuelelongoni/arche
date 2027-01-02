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

The table shows the second coordinate.

| start | after two steps | after four | after eight |
|---|---|---|---|
| $(1, -0.5)$ | $0.25$ | $1.14$ | $18.29$ |
| $(1, -0.6)$ | $-0.15$ | $-0.46$ | $-7.31$ |
| $(1, -0.57)$ | $-0.03$ | $0.02$ | $0.37$ |

From $-0.5$ and from $-0.57$ one goes up in the end, from $-0.6$ down. If one comes nearer and nearer to a certain number, from above or from below, it takes longer and longer until the decision falls.

:::pause between
Explain why there must be a point in between that is thrown neither up nor down.
+++
Once $y > 0$, the second coordinate is at least doubled in each step and grows without end. Once $y < -x^2$, let $e = -x^2 - y > 0$ be the depth below the border. The next depth is $2e + \frac34x^2$, so it is at least doubled too, and $y$ falls without end.

Now look at the starts $(1, y)$ with $-1 \le y \le 0$. Let $U$ be the set of those with $y > 0$ after some step, and $D$ the set of those with $y < -x^2$ after some step. Both are open in the interval, since the place after a fixed number of steps depends continuously on the start. They do not meet. And neither is empty: $(1, 0)$ goes up and $(1, -1)$ goes down. [An interval cannot consist of two such sets](/read/dev.top.connected.intervals.nobody-at-a-border). So there is a start that belongs to neither.
:::

This point comes in. As it is thrown neither up nor down, its second coordinate satisfies $-x^2 \le y \le 0$ at every time, and $x$ tends to $0$.

There is only one such point with $x = 1$. For two starts with the same $x$ the terms $x^2$ are equal at each time, so the difference of the second coordinates is doubled in each step. Both cannot stay between $-x^2$ and $0$ for ever.

The same can be said for each other $x$. So on each vertical line there is exactly one point that comes in. Together these points form [a curve through $(0, 0)$][^curve]. For just above and just below such a point one is thrown up and down after finitely many steps. This stays so if one moves $x$ a little, so the point between them moves only a little too. It is not the line $y = 0$ of the eigenvector. But since $-x^2 \le y \le 0$ on it, it touches this line at $(0, 0)$.

[^curve]: ![incoming]
  The strong curve holds the points that come in. One start above it is thrown up, one below it down. On the curve one goes to $(0, 0)$.

:::pause guess-curve
Which kind of curve would you try? You have the points $(1, y_1)$ and $\bigl(\frac12, 2y_1 + 1\bigr)$ on it. With the tool above one finds that $(1, -0.5714)$ goes up and $(1, -0.5715)$ goes down, so $y_1 \approx -0.571$.
+++
The second coordinate at $\frac12$ is about $-0.143$, a quarter of that at $1$. So try a parabola $y = c\,x^2$. It must be one: if one replaces $(x, y)$ by $(tx, t^2y)$, the next point is changed in the same way. So with $(1, y_1)$ all points $(t, t^2y_1)$ come in. Which $c$ is right, the closing problem asks.
:::

:::recall guess
This was your guess about points with $x = 1$. Compare:
:::

With $x = 1$ exactly one point comes in, and it lies a little below the axis, near $(1, -0.571)$.

## Look for the whole orbit

For the general case there will be no formula. Let $F$ be continuously differentiable near its fixed point $0$, and let its matrix $A$ there be [hyperbolic](/read/dev.top.hyperbolic-dynamics.hartman.four-is-two-squared). From now on $x$ is a point of $\mathbb R^n$. *Hyperbolic* means that no eigenvalue has the absolute value $0$ or $1$. Then the space splits: $E^s$ holds the vectors that $A$ carries to $0$ when it is repeated, $E^u$ those that $A^{-1}$ carries to $0$, and each point is a sum $x = x^s + x^u$ of its two parts. (The letters $s$ and $u$ stand for *stable* and *unstable*. They are not powers.) We give the first part, $x^s = \xi$, and look for the second one such that the orbit comes in.

The difficulty is that the right $x^u$ is visible only at the end of all time. A small mistake shows itself much later. So we should not look for a point and then calculate its future. *We look for the whole orbit at once*, with its future as the unknown. This is an idea of Oskar Perron, today called the *Lyapunov-Perron method*.

Write $F(x) = Ax + \varphi(x)$. The derivative of the rest $\varphi$ is $0$ at $0$ and continuous, so near $0$ the rest changes slowly. As in [the proof of Hartman and Grobman](/read/dev.top.hyperbolic-dynamics.hartman.four-is-two-squared) we change $F$ outside a small ball, so that this holds everywhere: $|\varphi(x) - \varphi(z)| \le \varepsilon\,|x - z|$ for all points $x$ and $z$. If the orbit that we find stays in the ball, nothing was changed for it.

An orbit is a sequence $x_0, x_1, x_2, \dots$ with $x_{k+1} = Ax_k + \varphi(x_k)$. We ask only that it stays bounded. It will turn out that it then comes in.

:::pause two-directions
Split this equation into its two parts. Which one would you solve for $x_{k+1}$, and which one for $x_k$?
+++
The part that shrinks forwards: $x_{k+1}^s = Ax_k^s + \varphi^s(x_k)$, beginning with $x_0^s = \xi$. For the part that grows, go backwards:
$$x_k^u = A^{-1}\bigl(x_{k+1}^u - \varphi^u(x_k)\bigr) .$$
In both an unknown is multiplied by a map that shrinks.
:::

The first part is computed from the past, beginning with $\xi$. The second part is computed *from the future*. It has no beginning. It needs none, since [every mistake about the far future shrinks on its way back to the present][^perron].

[^perron]: ![perron]
  The arrows show from which value a value is mainly computed. Below the shrinking part, from left to right. Above the growing part, from right to left. Through the small $\varphi$ each row can also need a little of the other. So one starts with a guess for the whole sequence and improves it again and again.

:::write perron proof | One orbit for each beginning
Let the norm [fit the matrix](/atom/top.hyperbolic-dynamics.splitting) with a factor $\lambda < 1$: we have $|x| = \max(|x^s|, |x^u|)$, $|Ax^s| \le \lambda\,|x^s|$ and $|A^{-1}x^u| \le \lambda\,|x^u|$. Let $|\varphi(x) - \varphi(z)| \le \varepsilon\,|x - z|$ for *all* $x$ and $z$, let $\varphi(0) = 0$, and let $\mu = \lambda + \varepsilon < 1$. Show that for each $\xi$ there is exactly one bounded sequence $(x_k)$ with $x_{k+1} = Ax_k + \varphi(x_k)$ for all $k$ and $x_0^s = \xi$. Show also that $|x_k| \le |\xi|$ for all $k$.
+++ hint
The two equations send a bounded sequence to a new one. How far apart are the images of two sequences? The space of bounded sequences is complete.
+++
Let $T$ send a bounded sequence $x = (x_k)$ to the sequence with
$$\begin{aligned} (Tx)_0^s &= \xi , \\ (Tx)_{k+1}^s &= Ax_k^s + \varphi^s(x_k) , \\ (Tx)_k^u &= A^{-1}\bigl(x_{k+1}^u - \varphi^u(x_k)\bigr) . \end{aligned}$$
A bounded sequence solves our problem exactly if $Tx = x$. Let $D$ be the largest distance between the terms of two sequences, more exactly the supremum. The parts in $E^s$ of the images differ by at most $\lambda D + \varepsilon D$, and those in $E^u$ by at most $\lambda(D + \varepsilon D)$, which is not more. So $T$ is a contraction with the factor $\mu$, and [it has exactly one fixed point](/read/dev.ana.contract.banach.repeating-a-step).

For this fixed point let $M = \sup_k|x_k|$. As $\varphi(0) = 0$, we have $|\varphi(x_k)| \le \varepsilon M$. So each part of each term is at most $\max(|\xi|, \mu M)$, and $M \le \max(|\xi|, \mu M)$. As $\mu < 1$, this gives $M \le |\xi|$.
:::

So $\xi$ determines the orbit, and the orbit determines its first point $\xi + g(\xi)$, where $g(\xi) = x_0^u$. *For the changed map the points with a bounded orbit form the graph of a function $g$ over the whole space $E^s$.* And for the map $F$ itself? Let $r$ be the radius of a ball in which nothing was changed. If $|\xi| < r$, the orbit stays in this ball, since $|x_k| \le |\xi|$, so it is an orbit of $F$. And each orbit of $F$ that stays in the ball is a bounded orbit of the changed map. So the points whose orbits stay in the ball form the graph over the part of $E^s$ with $|\xi| < r$.

And they do not only stay near. They come in. For each point of the orbit is again the beginning of such an orbit, so $|x_k| \le |x_k^s|$: the growing part is never larger than the shrinking one. So
$$|x_{k+1}| \le |x_{k+1}^s| \le \lambda\,|x_k^s| + \varepsilon\,|x_k| \le \mu\,|x_k| .$$

:::atom top.hyperbolic-dynamics.stable | The stable manifold
Let $F$ be continuously differentiable near $0 \in \mathbb R^n$ with $F(0) = 0$ and a hyperbolic matrix $A = DF(0)$. Take a fitting norm with the factor $\lambda$, and let $\lambda < \mu < 1$. For all small enough $r > 0$ let $W$ be the set of all points of the ball $|x| < r$ whose whole orbit is defined and stays in this ball. Then

- $W$ is the graph of a map $g$ from the ball in $E^s$ to the ball in $E^u$,
- $|F^k(x)| \le \mu^k|x|$ for all $x \in W$ and all $k$, so the points of $W$ tend to $0$,
- $g$ is continuously differentiable, with $g(0) = 0$ and $Dg(0) = 0$.
:::

The last part says that $W$ has a continuous derivative and touches $E^s$ at $0$. We quote it. One gets it from an implicit function theorem for spaces of sequences. This is more than [the theorem for $\mathbb R^n$](/atom/ana.contract.implicit-function), and [the proof of this theorem](/atom/top.hyperbolic-dynamics.stable) says how it is used.

One calls $W$ the *local stable manifold*. (A *manifold* is a curve, a surface or the like in any number of dimensions.) In our example it is the piece of the curve inside the ball. A fixed point with directions of both kinds is called a *saddle*. As no eigenvalue is $0$, $F$ has an inverse near $0$. The points of the ball whose whole backward orbit under this inverse stays in the ball form the *local unstable manifold*. Backwards they tend to $0$. It is not enough that a point goes out: at a saddle most points near $0$ go away forwards and backwards.

::drills manifold

## Near, and only near

"Whose whole orbit stays in the ball": this condition is not a detail. All other points of the ball have to leave it at some time. But what do they do afterwards?

:::pause return
Can a point leave the ball, travel about and come back, and in the end tend to $0$ all the same? Would it be in $W$?
+++
Yes, this can happen. In the plane let $F(x, y) = \bigl(\frac x2,\ 2y\,\chi(y)\bigr)$, where $\chi$ is a smooth function with $\chi(y) = 1$ for $|y| \le r$ and $\chi(y) = 0$ for $|y| \ge \frac32r$. For the norm take the larger one of $|x|$ and $|y|$. The point $\bigl(0, \frac34r\bigr)$ lies in the ball of the radius $r$. It goes to $\bigl(0, \frac32r\bigr)$, outside the ball, and then to $(0, 0)$. Such a point is not in $W$, because its orbit leaves the ball. But from some time on its orbit is in $W$: if it tends to $0$, it is at last in the ball for ever.
:::

So the set of *all* points that tend to $0$ consists of $W$ and all points that get into $W$ at some time. It is called the *global* stable set. Now let $F$ map $\mathbb R^n$ one to one onto the whole of $\mathbb R^n$, and let $F$ and $F^{-1}$ be continuously differentiable. Then this set is called the global stable *manifold*, and it can be long and wound. The points whose backward orbits tend to $0$ form the global unstable one. A point other than $0$ in both is called *homoclinic*. If the two cross there without touching, [very complicated motions](/atom/top.hyperbolic-dynamics.homoclinic) arise, as in [this example](/atom/top.hyperbolic-dynamics.horseshoe). Poincaré found this in the problem of three bodies, and he wrote that he did not even try to draw the figure.

The [theorem of Hartman and Grobman](/read/dev.top.hyperbolic-dynamics.hartman.four-is-two-squared) gives a set like the local $W$ as well: carry a small ball of $E^s$ back by the change of names, the *conjugacy*. But the names are only continuous. That the points of $W$ form a surface with a *continuous derivative* is new. And as the names are given only near $0$, that theorem too says nothing about points that leave and come back.

::drills near

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- At a saddle there are points near $0$ that stay near and come in. They form a set $W$ with a continuous derivative and with the dimension of $E^s$, which touches $E^s$ at $0$. Every other point near $0$ is thrown out at some time, however near to $W$ it is.
- In the example it is between those that go up and those that go down.
- To find such an orbit, take the whole orbit as the unknown. Compute the shrinking part from the past and the growing part from the future.
- The theorem speaks about orbits that stay in a small ball. Others may leave it, come back and still arrive.
:::

## Problems

:::write series proof | The place as a sum over the future
Let $F(x, y) = \bigl(\frac x2,\ 2y + q(x)\bigr)$ with a bounded continuous function $q$ on the line, $q(0) = 0$. Show that for each $x$ exactly one $y$ belongs to a bounded orbit, and write it as a series. Test the formula on $q(x) = x^2$. This is not bounded, but along an orbit $x$ only comes nearer to $0$, so the same calculation holds.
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
In the opening example let $(1, y)$ and $(1, y + \eta)$ be two starts. How far apart are their second coordinates after $n$ steps? Suppose that the start is off the right one by $10^{-10}$ and that all steps are exact. After how many steps does the point leave the strip $-x^2 \le y \le 0$, so that one sees the side? How does one find the right start by trying, without knowing it?
+++ hint
The term $x^2$ is the same for both.
+++
The first coordinates are equal at each time. So the difference of the second ones is doubled in each step, and after $n$ steps they are $2^n|\eta|$ apart. An error of $10^{-10}$ becomes about $1$ after $33$ steps.

But the decision falls earlier. After $n$ steps the strip $-x^2 \le y \le 0$ has only the height $4^{-n}$. Let the start differ from the right one, which is $-\frac47$ by the last problem, by $\eta$. Then after $n$ steps the point is at the height $-\frac47 4^{-n} + 2^n\eta$. It is still in the strip exactly if $-\frac37 \le 8^n\eta \le \frac47$. For $\eta = \pm10^{-10}$ this holds for $n \le 10$ and no longer. So after $11$ steps the point is outside the strip, above it or below it.

This helps to find the right start: each step without a decision makes the interval of the possible starts eight times as short. So begin with the interval from $-1$, which goes down, to $0$, which goes up. Follow its middle until it leaves the strip, and let it replace the end that goes to the same side. Do this again and again. Each middle is a fraction whose denominator is a power of $2$, so it is never $-\frac47$ and leaves the strip at some time. The intervals shrink to the right start.
:::

:::write both-ways proof | In and out
Let $F(x, y) = \bigl(\frac x2 + y^2,\ 2y\bigr)$. Which points of a small ball around $(0, 0)$ have an orbit that stays in it for ever? Which points of the plane have a bounded orbit? And for which points does the backward orbit under $F^{-1}, F^{-2}, \dots$ tend to $(0, 0)$?
+++ hint
Look at the second coordinate first. For the past look for a curve $x = c\,y^2$.
+++
The second coordinate is doubled. So only the points with $y = 0$ can have a bounded orbit, and they do: $(x, 0)$ goes to $\bigl(\frac x2, 0\bigr)$. The points with a bounded orbit are exactly those of the line $y = 0$, and all of them tend to $(0, 0)$. The points whose orbits stay in the ball are those of this line that lie in the ball.

The curve $x = c\,y^2$ goes to the points $\bigl((\frac c2 + 1)y^2,\ 2y\bigr)$. They lie on the curve if $\frac c2 + 1 = 4c$, so $c = \frac27$. On this curve the inverse step halves $y$, so the past of each point tends to $(0, 0)$. With $w = x - \frac27y^2$ the step becomes $(w, y) \mapsto \bigl(\frac w2, 2y\bigr)$, since $\frac x2 + y^2 - \frac87y^2 = \frac x2 - \frac17y^2 = \frac w2$. Backwards $w$ is doubled in each step, so no other point has a past that tends to $(0, 0)$.
:::

::problem x.top.fixed.find-the-curve
