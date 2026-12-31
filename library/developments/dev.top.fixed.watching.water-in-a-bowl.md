---
id: dev.top.fixed.watching.water-in-a-bowl
title: How does one see that a motion dies out without solving it?
status: draft
commission: the reading "height-that-cannot-rise" of the inquiry "fixed" in docs/proposals/levels
checks: dev.top.fixed.watching.water-in-a-bowl/checks/
mathematics: dev.top.fixed.watching.water-in-a-bowl/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Write $s = x^2 + y^2$ and repeat the step
$$(x, y) \mapsto (-y + ys,\ x - xs) .$$
Then do the same with the two signs before $s$ exchanged: $(x, y) \mapsto (-y - ys,\ x + xs)$. Start both at $(0.1, 0)$.

:::write guess line
Does the point tend to the origin, for the first step and for the second one? What would you watch in order to be sure, without calculating every step?
:::

## The eigenvalues are silent

:::pause same
Compute the derivatives of both steps at the origin and their eigenvalues. What do they tell you?
+++
The terms with $s$ are of the third order, so for both steps the derivative is $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, a quarter turn. Its eigenvalues are $i$ and $-i$, both of the absolute value $1$. [In this case they need not decide](/read/dev.top.fixed.eigenvalues.beyond-a-million). And as they are the same for both steps, they cannot tell the two apart.
:::

So look at the steps themselves. The first one is $(1 - s)\,(-y, x)$: a quarter turn, and the distance from the origin is multiplied by $|1 - s|$. Our point starts inside the unit disc and stays there, so for it this is $1 - s$. The second one multiplies the distance by $1 + s$. So we do not need the place of the point. We only need its distance.

- For the first step the distance falls, as long as the point is not the origin and $s < 1$. Slowly: after a thousand steps from $(0.1, 0)$ it is still $0.022$. But [it falls to $0$][^limits].
- For the second step it grows, from $0.1$ to $0.47$ after fifty steps, and five steps later the point is far away. It leaves every disc.

[^last]: Let $L$ be a Lipschitz constant and $R \ge 1$. If a solution is no further than $R$ from $(0, 0)$ at some time, the speed is at most $2LR$ in the ball of the radius $R$ round this place. So the theorem gives a further piece of the length $\frac1{2L}$, which does not depend on $R$.

[^future]: Let $T$ be continuous, let $K$ be a compact set that contains a ball around the fixed point $p$, and let the distance of $T^n(x)$ from $p$ tend to $0$ uniformly for $x \in K$. Let $a_j(x)$ be the greatest distance from $p$ among the points $T^n(x)$ with $n \ge j$. By the uniform convergence $a_j$ is a uniform limit of greatest values of finitely many continuous functions, so it is continuous. Then $V = \sum_{j \ge 0}2^{-j-1}a_j$ converges uniformly, since $a_j \le a_0$ and $a_0$ is bounded on $K$. It is $0$ only at $p$. If $x \ne p$ and $T(x) \in K$, then $a_j(T(x)) = a_{j+1}(x) \le a_j(x)$. Equality for all $j$ is impossible, because the $a_j(x)$ tend to $0$ and $a_0(x) > 0$. So $V(T(x)) < V(x)$.

[^limits]: Let $r_n$ be the distance after $n$ steps. For the first step the $r_n$ fall, so they tend to some $L \ge 0$. From $r_{n+1} = r_n(1 - r_n^2)$ we get $L = L(1 - L^2)$, so $L = 0$. For the second step $r_n \ge 0.1$ always, so each step multiplies by at least $1.01$, and $r_n \ge 0.1 \cdot 1.01^n$.

:::recall guess
This was your guess about the two steps. Compare:
:::

The first one tends to the origin, the second one leaves every disc. And the thing to watch is $x^2 + y^2$. The place jumps from side to side, but along these two orbits this one number only falls or only grows.

::live top-fixed/turning

## A bowl with water

The square of the distance was given to us by luck. What must a quantity $V$ have so that the same argument works? Think of $V$ as a *height*, and of the resting point $p$ as [the bottom of a bowl][^bowl]: $V$ is continuous, $V(p) = 0$, and $V(x) > 0$ for all other points $x$ of a neighbourhood. Suppose that no step raises the height.

[^bowl]: ![bowl]
  The rim is at the distance $\varepsilon$. Its lowest point is higher than the water line. Whoever starts under water stays under water.

We want to show that $p$ is stable. So somebody gives us a small distance $\varepsilon$, and we have to say where one may start.

:::pause rim
In the plane take the circle of the radius $\varepsilon$ around $p$ as the rim. Why is there a height $m > 0$ such that all points of the rim are at least at the height $m$? Who then starts "under water"?
+++
The circle is [compact](/read/dev.top.compact.three-forms.one-more-axis) and not empty, and $V$ is continuous and positive on it. So $-V$ has [a greatest value there](/atom/top.trace.extrema), and this means that $V$ has a least value $m$, and $m > 0$. As $V(p) = 0$ and $V$ is continuous, all points close enough to $p$ have a height less than $m$. They start under water.
:::

For a motion without steps this is almost the end. Whoever starts under water cannot get out: to leave the disc one would have to cross the rim, and there one would have to be at least at the height $m$. But the height never rises.

For a step there is a trap. *A step does not cross the rim. It can jump over it.* The point may land outside the disc at a low height, for we have said nothing about $V$ out there.

:::write trap proof | Nobody jumps over the rim
Let $T$ be a continuous step in the plane with $T(p) = p$, and let $V(T(x)) \le V(x)$ for all $x$ in the closed disc of the radius $\varepsilon$ around $p$ for which $T(x)$ is in this disc too. Find a place for the rim such that whoever is inside and under water is so after the step as well.
+++ hint
$T$ is continuous at $p$. So there is $\varepsilon' \le \varepsilon$ such that points closer than $\varepsilon'$ are not carried further than $\varepsilon$. Let the rim be broad: all points with a distance from $\varepsilon'$ to $\varepsilon$.
+++
Take $\varepsilon'$ as in the hint, with $0 < \varepsilon' < \varepsilon$. The broad rim $S$ of all points whose distance from $p$ is at least $\varepsilon'$ and at most $\varepsilon$ is compact. Let $m > 0$ be the least height on it.

Let $x$ be closer than $\varepsilon'$ to $p$ with $V(x) < m$. Then $T(x)$ is closer than $\varepsilon$, so it has not jumped over the broad rim. Its height is at most $V(x) < m$, so it is not in $S$ either. So $T(x)$ is again closer than $\varepsilon'$ and under water. This goes on for ever. And all points near enough to $p$ satisfy both conditions.
:::

So the point holds what is near, and we have not calculated a single orbit. In another space the broad rim can be empty. Then nobody can be on it, and every $m > 0$ will do. If moreover each step from another point really *lowers* the height, then $p$ even attracts. For let $c$ be the limit of the heights along an orbit that stays in the bowl. If the orbit does not tend to $p$, then by compactness it comes near to some other point $y$ again and again. By continuity $y$ has the height $c$, and the point $T(y)$ too. But a step from $y$ should have lowered the height.

:::atom top.fixed.watching | Watch a height
(Lyapunov, for maps) Let $T$ be a continuous map of a metric space to itself with the fixed point $p$. Let $K$ be a compact set that contains a ball around $p$, and let $V : K \to \mathbb R$ be continuous with $V(p) = 0$ and $V(x) > 0$ for all other $x \in K$.

If $V(T(x)) \le V(x)$ for all $x \in K$ with $T(x) \in K$, then $p$ is stable.

If $V(T(x)) < V(x)$ for all these $x$ except $p$, then $p$ is asymptotically stable.
:::

::drills watch

## Without steps

For a law $x' = f(x)$ and a height $V$ that is continuously differentiable one does not even need the solutions in order to know whether the height falls. Along a solution the chain rule gives
$$\frac d{dt}V(x(t)) = \langle\nabla V(x(t)), f(x(t))\rangle ,$$
and the right side can be calculated at each point from $V$ and $f$.

:::atom ana.plane-flows.lyapunov | The height along a flow
(Lyapunov, 1892) Let $f$ be continuously differentiable on an open set $U \subseteq \mathbb R^n$ with $f(p) = 0$, and let $V : U \to \mathbb R$ be continuously differentiable with $V(p) = 0$ and $V(x) > 0$ for all other $x$. Put $\dot V(x) = \langle\nabla V(x), f(x)\rangle$.

If $\dot V \le 0$ on $U$, then $p$ is stable. If $\dot V(x) < 0$ for all $x \ne p$, then $p$ is asymptotically stable.
:::

Take [the hanging pendulum](/read/dev.top.fixed.equilibrium.standing-pendulum) with the friction $k \ge 0$: $x' = y$, $y' = -\sin x - ky$. A height is given by physics, the energy
$$V(x, y) = \tfrac12y^2 + 1 - \cos x .$$

:::pause energy
Is $V$ a bowl near $(0, 0)$? Calculate $\dot V$. What follows for $k = 0$, and what for $k = \frac12$?
+++
Near $(0, 0)$ we have $1 - \cos x > 0$ for $x \ne 0$, so $V$ is a bowl. And
$$\dot V = \sin x\cdot y + y\,(-\sin x - ky) = -ky^2 .$$
Without friction the energy is constant. The eigenvalues $\pm i$ were silent, but the height says that the hanging pendulum is stable. It does not attract: a start near $(0, 0)$ other than this point has a positive energy and keeps it, while the energy near $(0, 0)$ is nearly $0$. With the friction $k = \frac12$ we have $\dot V \le 0$, so it is stable too. That it attracts does not follow from the theorem: $\dot V = 0$ whenever $y = 0$, at each turning point of the swing.
:::

At a turning point the energy stands still for a moment, although the pendulum is not at rest. One feels that a moment should not matter. Here is a way to make this a proof.

:::write second proof | Look once a second
Let $k > 0$, and let $\varphi_1$ be the map that carries the pendulum one second further. Show that $V(\varphi_1(z)) < V(z)$ for each point $z \ne (0, 0)$ near $(0, 0)$. Conclude that the hanging pendulum is asymptotically stable.
+++ hint
$V(\varphi_1(z)) - V(z) = -k\int_0^1y(t)^2\,dt$. When can this be $0$?
+++
The integral is $0$ only if $y(t) = 0$ during the whole second. Then $x$ is constant, and $0 = y' = -\sin x$. For $|x| < \pi$ this means $x = 0$. So the height really falls from each look to the next, for each start near $(0, 0)$ other than this point itself.

The right side of the law satisfies a Lipschitz condition in the whole plane, since $|\sin a - \sin b| \le |a - b|$. So by [the theorem of Picard and Lindelöf](/atom/ana.contract.picard) the solutions exist, and [they last for all times][^last]. They [depend continuously on the start](/atom/ana.contract.dependence). Hence $\varphi_1$ is a continuous map of the plane to itself that fixes $(0, 0)$. Now use the theorem for $\varphi_1$, with a small closed disc as $K$. The point $(0, 0)$ is asymptotically stable for $\varphi_1$, and so [for the flow as well](/read/dev.top.fixed.equilibrium.standing-pendulum).
:::

*The map sees what the law at a single moment does not show.*

::drills flow

## When the height stands still

If a height never rises, must the motion come to rest at the bottom? No. The step $(x, y) \mapsto (-y, x)$ keeps all distances, and each point except the origin runs round for ever, on a cycle with four points. So part one of the theorem gives stability and no more.

What can one still say? Take an orbit that stays in the compact bowl $K$. Its heights never rise, so they tend to some limit $c$. By continuity [all points of the limit set have the same height $c$](/read/dev.top.orbits.watched-quantity.kept-and-falling), and the step keeps the limit set. So the orbit comes nearer and nearer to a part of $K$ where the height stands still *for ever*, not only for a moment. This is often a small set, and then one knows the end. The closing problem is of this kind.

And how does one find a height? If all orbits near $p$ tend to $p$ uniformly, [one can build a height from the whole future of each point][^future]. But this is of little use as long as one does not know the orbits. So one tries what has a meaning: a distance, an energy, a total amount. If the eigenvalues lie inside the unit circle, [the ruler that fits the matrix](/read/dev.top.fixed.eigenvalues.beyond-a-million) is a height near the point. It pays to look for one just where the eigenvalues are silent.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One number that never rises can replace the knowledge of all orbits.
- The bowl: if the compact rim is not empty, its lowest point is above the bottom. Whoever starts lower and inside the rim cannot get out. If the rim is empty, nobody can be on it, and every height above the bottom will do.
- A step could jump over the rim. Continuity at the resting point forbids it, if one makes the rim broad enough.
- If each step from another point really lowers the height, the point even attracts. If the height may stand still for a moment or for one step, look at a longer step.
:::

## Problems

:::write cubic proof | Two that slow each other down
Let $x' = -y - x^3$ and $y' = x - y^3$. What do the eigenvalues say about $(0, 0)$? Find a height and decide.
+++ hint
Try the simplest one.
+++
The derivative at $(0, 0)$ is the matrix of a quarter turn, with the eigenvalues $\pm i$ and the real parts $0$. So it does not decide. With $V = x^2 + y^2$ we get $\dot V = 2x(-y - x^3) + 2y(x - y^3) = -2(x^4 + y^4)$. This is negative except at $(0, 0)$. So $(0, 0)$ is asymptotically stable.
:::

:::write other-weights proof | The circle is the wrong bowl
Let $T(x, y) = \bigl(\frac x2 + y,\ \frac y2\bigr)$. Show that $x^2 + y^2$ sometimes rises. Find a number $b$ such that $x^2 + b\,y^2$ falls at each point other than $(0, 0)$.
+++ hint
$V(T(x, y)) = \frac{x^2}4 + xy + y^2 + \frac b4y^2$. Use $xy \le \frac{x^2}4 + y^2$.
+++
$(0, 1)$ goes to $(1, \frac12)$, and $1 < 1 + \frac14$. So the square of the distance rises here.

By the hint, which is $\bigl(\frac x2 - y\bigr)^2 \ge 0$, we have $V(T(x, y)) \le \frac{x^2}2 + \bigl(2 + \frac b4\bigr)y^2$. This is less than $x^2 + by^2$ for $(x, y) \ne (0, 0)$ if $2 + \frac b4 < b$, that is, $b > \frac83$. For example $b = 4$ will do.
:::

:::write unstable proof | A height for going away
Let $p$ be a fixed point of a continuous map $T$ of $\mathbb R^n$ and $K$ a closed ball around $p$. Let $V$ be a continuous function on $\mathbb R^n$ with $V(p) = 0$, and let $V(T(x)) > V(x)$ for all $x \ne p$ in $K$. Suppose that arbitrarily near to $p$ there are points with $V > 0$. Show that $p$ is not stable.
+++ hint
Follow such a point and suppose that it stays in $K$. Where does its limit set lie?
+++
Let $V(x) > 0$ and suppose that the whole orbit of $x$ stays in $K$. The heights rise, and they are bounded, since $V$ is bounded on $K$. So they tend to some $c > 0$. A subsequence of the orbit converges to a point $y \in K$, with $V(y) = c > 0$, so $y \ne p$. One step later the points tend to $T(y)$, which has the height $c$ as well. But $V(T(y)) > V(y)$. This is a contradiction. So every such orbit leaves $K$, however near to $p$ it starts.
:::

::problem x.top.fixed.two-that-swap
