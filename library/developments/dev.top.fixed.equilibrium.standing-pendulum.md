---
id: dev.top.fixed.equilibrium.standing-pendulum
title: How does a differential equation show at a resting point whether the motion dies out?
status: draft
commission: the reading "what-law-says-at-rest" of the inquiry "fixed" in docs/proposals/levels
checks: dev.top.fixed.equilibrium.standing-pendulum/checks/
mathematics: dev.top.fixed.equilibrium.standing-pendulum/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A pendulum with a little friction obeys the law
$$\theta'' = -\sin\theta - \tfrac12\theta' ,$$
where $\theta$ is the angle from the lowest position. Let it hang and push it a little: the swings die out. Stand it upright, exactly on its head, and push it a little: [it falls][^falls].

[^falls]: Let $z = \theta - \pi$ be the angle from the upright position. Then $z'' = \sin z - \frac12z'$, that is, $(e^{t/2}z')' = e^{t/2}\sin z$. The solutions exist for all times, because the right side of the law has bounded derivatives. Let $z(0) = 0$ and $z'(0) > 0$. (The other direction is symmetric.) As long as $0 \le z \le \frac\pi2$, the product $e^{t/2}z'$ does not fall, so $z' > 0$ and $z$ increases. Suppose that $z$ never reaches $\frac\pi2$. Then from the time $1$ on $\sin z \ge c$ with $c = \sin z(1) > 0$, and so $e^{t/2}z' \ge 2c\,(e^{t/2} - e^{1/2})$. Hence $z'$ is larger than $c$ from some time on, and $z$ cannot stay below $\frac\pi2$.

The same law holds in both places. Where does it contain that the motions are so different?

:::write guess line
Where in the law could one read off the difference, without solving the equation?
:::

## Two places at rest

Write the law with two quantities, the angle $x = \theta$ and the angular velocity $y = \theta'$, which has a sign:
$$x' = y , \qquad y' = -\sin x - \tfrac12y .$$
The pendulum rests where both right sides are $0$. That means $y = 0$ and $\sin x = 0$. So it can hang, at $(0, 0)$, or stand, at $(\pi, 0)$. (Angles that differ by $2\pi$ are the same position.) Such a point is called an *equilibrium*.

:::pause matrices
Near an equilibrium $p$ look at the deviation $u = (x, y) - p$. In a first approximation it obeys the linear law $u' = Au$, where $A$ is the derivative of the right side at $p$. Which matrices do you get at $(0, 0)$ and at $(\pi, 0)$? What are the signs of the real parts of their eigenvalues?
+++
$$\text{hanging: } \begin{pmatrix} 0 & 1 \\ -1 & -\frac12 \end{pmatrix} , \qquad \text{standing: } \begin{pmatrix} 0 & 1 \\ 1 & -\frac12 \end{pmatrix} .$$
Both have the trace $-\frac12$. The first has the determinant $1$. Its eigenvalues are $-\frac14 \pm i\,\frac{\sqrt{15}}4$, both with the real part $-\frac14$. The second has the determinant $-1$. So its eigenvalues are real and have different signs. One of them is positive.
:::

So there is a difference, and it is a single sign in the matrix. What does it say about the motion?

For maps we know what to look at: [the absolute values of the eigenvalues, compared with $1$](/read/dev.top.fixed.eigenvalues.beyond-a-million). Here this would be wrong. The law $x' = \frac x2$ has the number $\frac12$, and each solution $e^{t/2}x_0$ with $x_0 \ne 0$ moves away from $0$ beyond every bound. There is no step here that multiplies. There is a speed.

## Look once a second

Is there no step? Let $\varphi_t(x)$ be the place at the time $t$ of the motion that starts at $x$. Look at the pendulum only once a second. [You see the orbit of the map $\varphi_1$](/read/dev.top.orbits.flow.three-photographs), and this is a step.

But between two looks a lot could happen. Could a motion be near the resting point each time you look, and far away in between?

:::write between proof | Nothing happens between two looks
Let $\varphi$ be a flow with $\varphi_t(p) = p$ for all $t$. Show that for each $\varepsilon > 0$ there is $\eta > 0$ such that every motion that starts closer than $\eta$ to $p$ stays closer than $\varepsilon$ for one second. Conclude that $p$ is stable for the flow if it is stable for the map $\varphi_1$.
+++ hint
Suppose not. Then there are starts $y_k \to p$ and times $s_k$ between $0$ and $1$ at which these motions are at least $\varepsilon$ away. Choose times that converge.
+++
Suppose that no $\eta$ will do for some $\varepsilon$. Then for each $k$ there are a start $y_k$ closer than $\frac1k$ to $p$ and a time $s_k$ from $0$ to $1$ such that $\varphi_{s_k}(y_k)$ is at least $\varepsilon$ away from $p$. A subsequence of the times converges to some $s$. As the flow is continuous in time and place together, $\varphi_{s_k}(y_k) \to \varphi_s(p) = p$ along it. This is a contradiction.

Now let $p$ be stable for $\varphi_1$, and let $\varepsilon > 0$. Take $\eta$ as above. There is $\delta > 0$ such that whoever starts closer than $\delta$ is closer than $\eta$ at each look. And between two looks the motion then stays closer than $\varepsilon$.
:::

The same thought works for *attracting*. So both properties of a known resting point, stable and attracting, can be decided by a map. This does not hold for every question. How far a motion goes away between two looks, the map does not tell. A motion can run once round a long thin ellipse in each second, and then it is seen at the same place each time.

:::atom top.fixed.flow-by-steps | A flow, seen in steps
Let $p$ be a resting point of a flow $\varphi$ on a metric space, and let $a > 0$. The point $p$ is stable for the flow exactly if it is stable for the map $\varphi_a$. It is attracting for the flow exactly if it is attracting for $\varphi_a$.

For a linear flow $\varphi_t(x) = e^{tA}x$ the eigenvalues of $\varphi_a$ are the numbers $e^{a\mu}$, where $\mu$ runs through the eigenvalues of $A$. And $|e^{a\mu}| < 1$ holds exactly if the real part of $\mu$ is negative.
:::

The last line is the dictionary. *What for maps is "inside the unit circle" is for flows "left of the imaginary axis".* For with $\mu = \alpha + i\beta$ we have $|e^{a\mu}| = e^{a\alpha}$. The imaginary part only turns.

::drills steps

## The answer

Now let the law be $x' = f(x)$, where $f$ is continuously differentiable near $p \in \mathbb R^n$, with $f(p) = 0$ and $A = Df(p)$. The motion that starts at $p$ stays there. So the motions that start near enough to $p$ last at least one second, and for these starts we have the map $\varphi_1$. If we knew its derivative at $p$, we could apply what we know about maps.

Here we need [one fact from elsewhere](/atom/geo.mechanics.flow-derivative): the place $\varphi_t(x)$ depends on the start $x$ in a differentiable way, and at $p$ its derivative $M(t)$ satisfies $M' = AM$ with $M(0) = 1$. This is what one gets if one differentiates the law with respect to the start.

:::pause exponential
Which matrix is $M(1)$? Which eigenvalues does it have? What follows if $A$ has an eigenvalue with a positive real part?
+++
The [solution of this linear law](/read/dev.ana.ode.exponential.ball-on-the-ice) is $M(t) = e^{tA}$, so $M(1) = e^A$, with the eigenvalues $e^\mu$. If the real part of $\mu$ is positive, then $|e^\mu| > 1$. So $p$ is not stable for $\varphi_1$, and hence not for the law. ([Some motions may not last for all times][^local], but this does no harm.)
:::

[^local]: Near $p$ the map $\varphi_1$ is defined in a small ball. Outside this ball continue it by $x \mapsto x$. The result is a map of the whole space, differentiable at $p$ with the derivative $e^A$, so $p$ is not stable for it. If $p$ were stable for the law, all motions that start near enough to $p$ would stay in the ball for ever. Their places at the times $0, 1, 2, \dots$ would be orbits of the continued map, and $p$ would be stable for it.

:::atom top.fixed.equilibrium | One positive real part spoils it
Let $f$ be continuously differentiable near $p \in \mathbb R^n$, with $f(p) = 0$. If $Df(p)$ has an eigenvalue with a positive real part, then $p$ is not a stable equilibrium of $x' = f(x)$.
:::

In the same way the other half follows: if all real parts are negative, all $e^\mu$ lie inside the unit circle. Then the orbits of the continued map that start near enough to $p$ stay in the small ball and tend to $p$. They are the looks at motions that last for ever, and [between two looks these stay near too][^between]. There is also a proof without the look once a second, which gives the rate directly.

[^between]: In a small ball round $p$ the right side satisfies $|f(x)| \le L\,|x - p|$ with some $L$. So within one second the distance from $p$ grows at most by the factor $e^L$, as long as the motion is in this ball.

:::atom ana.ode.linearise | All real parts negative
Let $f$ be continuously differentiable near $0 \in \mathbb R^n$ with $f(0) = 0$, and let all eigenvalues of $Df(0)$ have negative real parts. There are $\delta, C, \beta > 0$ such that each solution with $|x(0)| \le \delta$ exists for all $t \ge 0$ and satisfies $|x(t)| \le Ce^{-\beta t}|x(0)|$.
:::

:::recall guess
This was your guess about where to look. Compare:
:::

In the derivative of the right side at the resting point, in the signs of the real parts of its eigenvalues. Hanging: both are $-\frac14$. In the linear law the angle is $e^{-t/4}$ times a sum of a cosine and a sine of $\frac{\sqrt{15}}4t$. For the pendulum itself the last theorem says that small swings die out at least as fast as some $Ce^{-\beta t}$. Standing: one eigenvalue is positive, $-\frac14 + \frac{\sqrt{17}}4 \approx 0.78$, and the other one is negative. In the linear law a deviation has two parts, and the part that belongs to the positive one is multiplied by $e^{\lambda t}$ with $\lambda = \frac{\sqrt{17} - 1}4$. If it is not $0$ at the start, it grows beyond every bound. The friction has not disappeared, it only cannot win.

If the largest real part is $0$, the matrix need not decide. For a pendulum *without* friction the eigenvalues at the bottom are $\pm i$. Does it attract, hold, or let go? This has to be found out [in another way](/read/dev.top.fixed.watching.water-in-a-bowl).

::drills decide

## Four faces of the plane

For a linear law $x' = Ax$ in the plane with $\det A \ne 0$ one does not even need the eigenvalues to tell what kind of motion it is. The trace $T$ is their sum, and the determinant $\Delta$ is their product. For $\Delta < 0$ they are real with different signs. For $\Delta > 0$ their real parts have the sign of $T$. [So the two numbers $T$ and $\Delta$ draw a map of all these cases][^map]. For a law that is not linear the map shows only its derivative at the resting point, and for $T = 0 < \Delta$ this [does not decide](/read/dev.top.fixed.watching.water-in-a-bowl).

[^map]: ![portraits]
  To the right the trace, upwards the determinant. Below the axis are the saddles. Above it the motion comes in on the left and goes out on the right. Inside the parabola $T^2 = 4\Delta$ it turns.

::live top-fixed/portrait

:::atom ana.plane-flows.linear | Saddle, node, focus, centre
Let $A$ be a real $2 \times 2$ matrix with the trace $T$ and the determinant $\Delta \ne 0$, and look at the solutions of $x' = Ax$ other than $0$.

- *Saddle*, $\Delta < 0$. Some solutions come in along one line. All those that do not start on this line go away.
- *Node*, $\Delta > 0$ and $T^2 \ge 4\Delta$. The solutions come in for $T < 0$ and go out for $T > 0$, in the end along the direction of an eigenvector.
- *Focus*, $\Delta > 0$ and $0 < T^2 < 4\Delta$. They turn round $0$ infinitely often while they come in for $T < 0$ or go out for $T > 0$.
- *Centre*, $\Delta > 0$ and $T = 0$. They run on ellipses.
:::

(For a node with $T > 0$ "in the end" means: looked at backwards in time.) The linear law of the hanging pendulum is a focus, and that of the standing one is a saddle. In the linear law of the saddle one line comes in. So one expects that there are even motions of the pendulum that come to rest *standing*, and [this is true](/read/dev.top.hyperbolic-dynamics.stable.who-comes-in). They are very rare, and whoever has tried to balance a stick knows it.

::drills plane

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Near an equilibrium look at the derivative of the law, and there at the signs of the real parts of the eigenvalues.
- The reason is a look once a second: the derivative of the map after one second has at the equilibrium the eigenvalues $e^\mu$, and $|e^\mu| < 1$ means that the real part of $\mu$ is negative.
- One positive real part: not stable. All negative: asymptotically stable. If the largest is $0$, the derivative need not decide.
- Whoever is near enough at a look stays near until the next one, because a flow is continuous and a second is a compact piece of time.
- For a linear law in the plane with $\Delta \ne 0$ the trace and the determinant tell the kind of motion. A negative determinant is a saddle.
:::

## Problems

:::write stick proof | How long does it stand?
A pendulum stands on its head and is off by the angle $\varepsilon > 0$. Let it start in the growing direction of the linear law, with the angular velocity $\lambda\varepsilon$, where $\lambda = \frac{\sqrt{17} - 1}4$ is the positive eigenvalue. Round $\lambda$ to $0.78$ and reckon with the deviation $\varepsilon\,e^{0.78\,t}$ as long as it is small. After what time is it off by $\frac1{10}$ in this model, if $\varepsilon = 10^{-3}$, $10^{-6}$ or $10^{-12}$? What do you learn about balancing by careful placing?
+++ hint
Solve $\varepsilon\,e^{0.78\,t} = \frac1{10}$.
+++
$t = \frac{\ln\frac1{10\varepsilon}}{0.78}$. This is about $5.9$, $14.8$ and $32.5$ units of time. Placing it a thousand million times as carefully gives only five and a half times the time. The time grows like the logarithm of the accuracy. Each further unit of time asks for a start that is about $2.2$ times as accurate. So in this model, where nothing disturbs the pendulum later, careful placing alone is enough for any time that is given in advance. But it is no guarantee for ever: a later push, however small, can put a part into the growing direction again.
:::

:::write rabbits proof | Two that live on the same grass
Two kinds of animals follow the law $x' = x(3 - x - 2y)$, $y' = y(2 - x - y)$. Find all equilibria with $x, y \ge 0$, and decide each one by its eigenvalues. Can both kinds live together for ever? If they start near such a state, is it certain that neither of the two numbers tends to $0$?
+++ hint
There are four. The derivative is $\begin{pmatrix} 3 - 2x - 2y & -2x \\ -y & 2 - x - 2y \end{pmatrix}$. For the last question start at $(1 + h, 1 - h)$ and look at $\ln\frac xy$.
+++
A product is $0$ if a factor is. This gives $(0, 0)$, $(3, 0)$, $(0, 2)$, and with $x + 2y = 3$, $x + y = 2$ the point $(1, 1)$.

At $(0, 0)$ the matrix has $3$ and $2$ on the diagonal and $0$ beside it: not stable. Every start near it other than $(0, 0)$ itself leaves the square $0 \le x, y \le \frac12$: there both factors $3 - x - 2y$ and $2 - x - y$ are at least $1$, so $(x + y)' \ge x + y$, and $x + y$ would exceed $1$ after some time. At $(3, 0)$ it is $\begin{pmatrix} -3 & -6 \\ 0 & -1 \end{pmatrix}$, with $-3$ and $-1$: asymptotically stable. At $(0, 2)$ it is $\begin{pmatrix} -1 & 0 \\ -2 & -2 \end{pmatrix}$, with $-1$ and $-2$: asymptotically stable. At $(1, 1)$ it is $\begin{pmatrix} -1 & -2 \\ -1 & -1 \end{pmatrix}$, with the determinant $1 - 2 = -1$: a saddle, so not stable.

Both kinds can live together for ever, in the state $(1, 1)$. Whoever starts near enough to it stays near it for any time that is given in advance. But nothing is certain for ever, however near one starts. Let $0 < h < 1$ and start at $(1 + h, 1 - h)$. Both numbers stay positive, and they stay bounded, since $x$ falls where $x > 3$ and $y$ falls where $y > 2$. The motion cannot leave the region $x \ge 1 + h$, $0 < y \le 1 - h$: on the edge $x = 1 + h$ we have $3 - x - 2y \ge h$, and on the edge $y = 1 - h$ we have $2 - x - y \le 0$. In this region $\bigl(\ln\frac xy\bigr)' = (3 - x - 2y) - (2 - x - y) = 1 - y \ge h$. So $\frac xy$ grows beyond every bound, and as $x$ is bounded, $y \to 0$. From $(1 - h, 1 + h)$ all these inequalities are reversed, and $x \to 0$. So arbitrarily near to $(1, 1)$ there are starts after which the one kind dies out, and starts after which the other one does.
:::

:::write unit proof | Which second?
Somebody measures time in minutes instead of seconds. The matrix $A$ becomes $60A$. Show with the dictionary that what the eigenvalues say about stability does not change. And let $F$ be a map that is differentiable at its fixed point $p$. Do the eigenvalues say something else if one looks only at every sixtieth step?
+++ hint
What happens to $\operatorname{Re}\mu$ and to $|\mu|$?
+++
The eigenvalues $\mu$ become $60\mu$, and the signs of the real parts stay. The derivative of the map after one minute has at the equilibrium the eigenvalues $e^{60\mu} = (e^\mu)^{60}$. For the map $F$ let $A = DF(p)$. The chain rule gives $D(F^{60})(p) = A^{60}$, with the eigenvalues $\mu^{60}$, and $|\mu|^{60}$ is less than $1$, equal to $1$ or greater than $1$ exactly if $|\mu|$ is. So the eigenvalues say the same in either case, also where they do not decide.

The stability itself does not change either. Since $F$ is continuous at $p$, so are $F, F^2, \dots, F^{59}$, and whoever is near enough to $p$ stays near during the next $59$ steps. Without this it can go wrong: let $F(x) = 1$ for $0 < |x| < 1$ and $F(x) = 0$ for all other $x$. Then $F^{60} = 0$, but $0$ is not stable for $F$.
:::

::problem x.top.fixed.more-friction
