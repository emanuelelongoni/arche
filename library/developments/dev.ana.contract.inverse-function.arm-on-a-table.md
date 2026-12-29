---
id: dev.ana.contract.inverse-function.arm-on-a-table
title: What does an invertible derivative give?
status: draft
commission: the reading "what-invertible-derivative-give" of the inquiry "implicit" in docs/proposals/levels
checks: dev.ana.contract.inverse-function.arm-on-a-table/checks/
mathematics: dev.ana.contract.inverse-function.arm-on-a-table/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Put your arm on a table, and bend it at the elbow. Somebody slowly draws a line, and your hand follows the pencil. Two angles decide where the hand is, the one at the shoulder and the one at the elbow. So at each moment you solve two equations with two unknowns. You do not notice it. You see how far the hand is off, and you correct.

Now stretch the arm out on the table. Pull the hand back by one millimetre, straight towards the shoulder. The forearm and the upper arm are each $25$ centimetres long.

:::write guess line
By how many degrees must the elbow bend? One tenth of a degree, one degree, or more?
:::

We measure lengths in forearms. If the angle at the shoulder is $\alpha$ and the elbow is bent by $\beta$, [the hand is at][^arm]

$$f(\alpha, \beta) = \bigl(\cos\alpha + \cos(\alpha + \beta),\ \sin\alpha + \sin(\alpha + \beta)\bigr).$$

[^arm]: ![arm]
  For $\beta = 0$ the arm is straight. For $\beta = \frac\pi2$ the elbow makes a right angle.

To follow the pencil is to solve $f(\alpha, \beta) = y$ for a given point $y$. Nobody wants to do this by a formula. For more complicated machines there is often none.

## Correct, and correct again

Start with a position that is known: $\alpha = 0$ and $\beta = \frac\pi2$. The hand is at $(1, 1)$. What do small turns do to it? This is what [the derivative](/read/dev.ana.linearise.derivative.step-that-vanished) says. It is the linear map with the matrix

$$A = \begin{pmatrix} -1 & -1 \\ 1 & 0 \end{pmatrix}.$$

:::pause
The first column says what a small turn of the shoulder does, and the second what the elbow does. Check both without calculating.
+++
If only the shoulder turns by a small angle $s$, the whole arm turns about the shoulder. The hand at $(1, 1)$ moves at a right angle to its direction, by $s \cdot (-1, 1)$. If only the elbow turns, the forearm turns about the elbow at $(1, 0)$, and the hand moves by $s \cdot (-1, 0)$.
:::

So if we want to move the hand by a small amount $e$, we solve $Ah = e$ and turn the joints by $h = A^{-1}e$. Here

$$A^{-1} = \begin{pmatrix} 0 & 1 \\ -1 & -1 \end{pmatrix}.$$

The pencil goes from $(1, 1)$ to $(1.1, 1)$. The hand is off by $e = (0.1, 0)$. We turn the shoulder by $0$ and the elbow by $-0.1$. The hand is now nearly there, but not quite, since the derivative only says what *very small* turns do. So we look at the new error, and correct again. One could take the derivative at the new position. We are lazy and use the old matrix every time.

| Corrections | Shoulder | Elbow | The hand is off by |
| --- | --- | --- | --- |
| $0$ | $0$ | $1.570796$ | $0.1$ |
| $1$ | $0$ | $1.470796$ | $0.005$ |
| $2$ | $0.004996$ | $1.465634$ | $0.00002$ |
| $3$ | $0.005012$ | $1.465604$ | $0.0000013$ |

::live ana-implicit/arm

Three corrections with one fixed matrix, and the hand is there. Will this always work? And why?

::drills arm

## Why it comes to rest

Let $f$ be any map from an open set of $\mathbb R^n$ to $\mathbb R^n$ with a continuous derivative, and let $A = Df(a)$ be invertible. For a target $y$, one correction takes the position $x$ to

$$\varphi_y(x) = x + A^{-1}\bigl(y - f(x)\bigr).$$

If a position is not changed by the correction, then $A^{-1}(y - f(x)) = 0$, so $f(x) = y$. So we look for a fixed point. We know [when repeating a step leads to one](/read/dev.ana.contract.banach.repeating-a-step): when the step brings any two points closer by one factor below $1$.

:::pause
Calculate the derivative of $\varphi_y$. Why is it small near $a$?
+++
It is $1 - A^{-1}Df(x) = A^{-1}\bigl(A - Df(x)\bigr)$. At $x = a$ it is $0$. Since $Df$ is continuous, $Df(x)$ is near $A$ if $x$ is near $a$. So there is a ball $B$ around $a$ on which the norm of this derivative is at most $\frac12$. And the target $y$ does not occur in it at all.
:::

So for any two points $x$ and $x'$ of this ball

$$|\varphi_y(x) - \varphi_y(x')| \le \tfrac12\,|x - x'| ,$$

since [a bound for the derivative bounds the change](/read/dev.ana.linearise.antiderivatives.two-altimeters). The laziness did no harm. The one matrix need not be right for the other positions. It is enough that it is not too wrong.

One thing is still missing. A correction might lead out of the ball $B$, and outside we know nothing.

:::pause
Let $B$ have the radius $r$, and let $y$ be near $f(a)$. How near must it be, so that no correction leads out of $B$?
+++
The first correction, from $a$, has the length $|A^{-1}(y - f(a))|$. Suppose that this is less than $\frac r2$. For any $x$ in $B$ the point $\varphi_y(x)$ is at most $\frac12|x - a|\le \frac r2$ from $\varphi_y(a)$, and this is less than $\frac r2$ from $a$. Together this is less than $r$. So it is enough that $\|A^{-1}\| \cdot |y - f(a)| < \frac r2$.
:::

For each such $y$ the correction is a contraction of the closed ball $B$ into itself. So there is exactly one $x$ in $B$ with $f(x) = y$, and all the corrections lead there. Call it $g(y)$.

And $g$ is again differentiable. The factor $\frac12$ gives more than the solution. Write $x - x' = \varphi_y(x) - \varphi_y(x') + A^{-1}\bigl(f(x) - f(x')\bigr)$. The first difference is at most $\frac12|x - x'|$, so

$$|x - x'| \le 2\,\|A^{-1}\| \cdot |f(x) - f(x')| .$$

If the targets are near each other, so are the positions, and in proportion. Now let $y = f(x)$ and $C = Df(x)$. For a target $y'$ near $y$ with the position $x'$ we have

$$\begin{aligned} y' - y &= C(x' - x) + \text{error}, \\ x' - x &= C^{-1}(y' - y) - C^{-1}(\text{error}) . \end{aligned}$$

The error is small in comparison with $x' - x$, so also in comparison with $y' - y$. This is what it means that $g$ has the derivative $C^{-1}$ at $y$. (That $C$ can be inverted follows from [the bound for maps near an invertible one](/atom/ana.contract.perturbation).)

:::atom ana.contract.inverse-function | The inverse function theorem
Let $f$ be a map from an open set $U$ of $\mathbb R^n$ to $\mathbb R^n$ with a continuous derivative, and let $Df(a)$ be invertible at a point $a$ of $U$. Then there are open sets $W$ in $U$ around $a$ and $V$ around $f(a)$ such that $f$ maps $W$ one to one onto $V$. The inverse $g : V \to W$ has a continuous derivative, and
$$Dg(f(x)) = Df(x)^{-1} \quad \text{for all } x \in W.$$
:::

The formula for the derivative of $g$ asks for no formula for $g$. For $f(x) = x^3 + x$ nobody likes to write down the inverse. But $f(1) = 2$, and $f'(1) = 4$. So the inverse has the slope $\frac14$ at $2$.

::drills rest

## Only nearby

*The derivative of the arm can be inverted at this position, so the position can be read off from the place of the hand.* Is that right?

:::pause
Leave your hand where it is, and move the elbow.
+++
On the table there are two positions for the same place of the hand, with the elbow on the one side or on the other. And if you add a full turn to the shoulder, the hand is again where it was. So the position cannot be read off.
:::

The theorem speaks of a set $W$ around $a$, and it does not say how large this is. [Near your position][^two] there is no other one with the same place of the hand. Farther away there is.

[^two]: ![two]
  One place of the hand, two positions of the arm. Near each of them the theorem holds, with two different inverses.

Perhaps the trouble comes from the positions between, where the arm is straight? Then one could hope: if the derivative can be inverted *everywhere*, there is one inverse for all.

In one variable this is true. A continuous slope that is nowhere $0$ is positive everywhere or negative everywhere, and then the function [takes no value twice](/read/dev.ana.deriv.sign.under-your-feet). In the plane there is no *positive everywhere*, and the hope fails.

:::atom ana.contract.false-global-inverse | Not true
If a map $f : \mathbb R^2 \to \mathbb R^2$ has a continuous derivative that is invertible at each point, then $f$ takes no value twice.
:::

Take $f(x, y) = (e^x \cos y,\ e^x \sin y)$. The point $(x, y)$ is sent to the point with the distance $e^x$ from $0$, in the direction $y$. The determinant of the derivative is $e^{2x}$, which is never $0$. But the direction $y + 2\pi$ is the direction $y$.

::drills nearby

## The stretched arm

At which positions can the derivative of the arm not be inverted?

:::pause
Calculate the determinant of $Df(\alpha, \beta)$. Which angle does not occur, and why was this to be expected?
+++
The matrix is
$$\begin{pmatrix} -\sin\alpha - \sin(\alpha + \beta) & -\sin(\alpha + \beta) \\ \cos\alpha + \cos(\alpha + \beta) & \cos(\alpha + \beta) \end{pmatrix}.$$
Its determinant is $\cos\alpha\sin(\alpha + \beta) - \sin\alpha\cos(\alpha + \beta) = \sin\beta$. The angle at the shoulder does not occur, since turning the whole table changes nothing.
:::

It is $0$ when the arm is stretched, $\beta = 0$, or completely folded. If it is stretched, both turns move the hand to the side, at a right angle to the arm. No small turn pulls it towards the shoulder. So what happens if it must go there?

The hand is at the distance $2\cos\frac\beta2$ from the shoulder. To pull it back by a small amount $\varepsilon$ one needs $2 - 2\cos\frac\beta2 = \varepsilon$. For small $\beta$ the left side is nearly $\frac{\beta^2}4$. So

$$\beta \approx 2\sqrt\varepsilon .$$

One millimetre is $\varepsilon = \frac1{250}$ of a forearm. Then $\beta$ is about $0.1265$, which is more than $7$ degrees. With the elbow at a right angle, the same millimetre costs a third of a degree.

::live ana-implicit/stretch

The square root is what one sees near such positions. [A tiny change of the target needs a large turn][^squares], and in the other direction nothing helps at all: nobody pulls the hand farther out than the arm is long.

[^squares]: ![squares]
  A small square of positions and the places of the hand. Above the arm is bent, and the square becomes a parallelogram. Below it is nearly stretched, and the square is pressed almost flat.

Where the derivative cannot be inverted, are there always targets nearby that cannot be reached? No. The function $x^3$ has the slope $0$ at $0$, and it has an inverse on the whole line. But this inverse, the cube root, has no slope at $0$. A small change of the target still needs a much larger one of $x$.

:::pause
Show in general: if $f$ has an inverse $g$ near $a$, and both are differentiable, then $Df(a)$ can be inverted.
+++
From $g(f(x)) = x$ and $f(g(y)) = y$ we get by the chain rule $Dg(f(a))\,Df(a) = 1$ and $Df(a)\,Dg(f(a)) = 1$.
:::

So for maps with a continuous derivative the condition is exact: near $a$ there is a *differentiable* inverse if and only if $Df(a)$ can be inverted. The determinant is a number one can calculate, at a single point. It decides a question about infinitely many equations.

:::recall guess
This was your guess about the elbow.
:::

:::write whole-proof proof | The theorem, with nothing in front of you
Let $f$ have a continuous derivative on an open set of $\mathbb R^n$, and let $A = Df(a)$ be invertible. Show that there is a closed ball $B$ around $a$ such that for each $y$ near enough to $f(a)$ there is exactly one $x$ in $B$ with $f(x) = y$.
+++ hint
What does somebody do who sees that $f(x)$ is not yet $y$?
+++
For $y \in \mathbb R^n$ let $\varphi_y(x) = x + A^{-1}(y - f(x))$. Then $\varphi_y(x) = x$ if and only if $f(x) = y$.

The derivative of $\varphi_y$ at $x$ is $A^{-1}(A - Df(x))$. Since $Df$ is continuous, there is a closed ball $B$ around $a$ with a radius $r > 0$, inside the open set, on which its norm is at most $\frac12$. A ball contains the segment between any two of its points. So $|\varphi_y(x) - \varphi_y(x')| \le \frac12|x - x'|$ for $x, x' \in B$.

Let $\|A^{-1}\| \cdot |y - f(a)| < \frac r2$. For $x \in B$ we get
$$|\varphi_y(x) - a| \le |\varphi_y(x) - \varphi_y(a)| + |\varphi_y(a) - a| < \tfrac r2 + \tfrac r2 = r .$$
So $\varphi_y$ maps $B$ into itself. The ball $B$ is closed in $\mathbb R^n$, so it is complete, and it is not empty. Hence $\varphi_y$ has exactly one fixed point in $B$, and this is the only $x$ in $B$ with $f(x) = y$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To solve $f(x) = y$ near a known solution, look at the error and correct it with the inverse of the derivative at *one* point. The correction is a contraction.
- An invertible derivative at $a$ gives a differentiable inverse *near* $a$, with the inverse derivative. It says nothing about points farther away.
- Where the derivative cannot be inverted, a small change of the target can need a much larger change of the position, like $\sqrt\varepsilon$ instead of $\varepsilon$.
- The continuity of the derivative was used: one matrix must serve on a whole ball.
:::

## Problems

:::write wobble proof | One slope is not enough
Let $f(x) = x + 2x^2 \sin\frac1x$ for $x \ne 0$ and $f(0) = 0$. Show that $f$ is differentiable everywhere, with $f'(0) = 1$, and that in every interval around $0$ it takes some value twice. Which hypothesis of the theorem fails?
+++ hint
Calculate $f'(x)$ at the points $\frac1{\pi k}$.
+++
For $x \ne 0$ we have $\frac{f(x)}x = 1 + 2x\sin\frac1x$, and this tends to $1$. So $f'(0) = 1$. For $x \ne 0$ the rules give
$$f'(x) = 1 + 4x\sin\tfrac1x - 2\cos\tfrac1x .$$
At $x = \frac1{\pi k}$ the sine is $0$. The cosine is $1$ for even $k$ and $-1$ for odd $k$. So $f'(x)$ is $-1$ or $3$. Both happen in every interval around $0$. If $f$ took no value twice in such an interval, then, being continuous, it would rise on the whole of it or fall on the whole of it, and $f'$ would not take both signs.

The derivative is not continuous at $0$.
:::

:::write roots-of-matrices proof | Square roots of matrices
Let $1$ be the unit matrix with $n$ rows. Show that every real $n \times n$ matrix that is near enough to $1$ is the square of a matrix near $1$, and of only one such matrix. For $n = 2$, find infinitely many matrices whose square is $1$. Why does this not contradict the theorem?
+++ hint
What is the derivative of $X \mapsto X^2$ at $1$?
+++
The matrices form a space of dimension $n^2$. For $f(X) = X^2$ we have $f(X + H) = X^2 + XH + HX + H^2$. So $Df(X)H = XH + HX$, which depends continuously on $X$. At $X = 1$ this is $2H$. The map $H \mapsto 2H$ can be inverted. By the theorem $f$ maps an open set around $1$ one to one onto an open set around $1$.

For each number $t$ the matrix $\begin{pmatrix} 1 & t \\ 0 & -1 \end{pmatrix}$ has the square $1$. These matrices are not near $1$: one diagonal entry is $-1$. The theorem speaks only of the roots near $1$. At $X = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ the derivative $H \mapsto XH + HX$ sends $H = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ to $0$, so it cannot be inverted there.
:::

:::write everywhere proof | When nearby is everywhere
Let $u : \mathbb R^n \to \mathbb R^n$ have a continuous derivative with $\|Du(x)\| \le q$ for all $x$, where $q < 1$. Show that $f(x) = x + u(x)$ maps $\mathbb R^n$ one to one onto $\mathbb R^n$, and that the inverse has a continuous derivative.
+++ hint
Write $f(x) = y$ as $x = y - u(x)$.
+++
For fixed $y$ let $\psi(x) = y - u(x)$. Since $\|Du\| \le q$ everywhere, $|\psi(x) - \psi(x')| \le q|x - x'|$ for all $x, x'$. So $\psi$ is a contraction of the complete space $\mathbb R^n$, and exactly one $x$ satisfies $x = y - u(x)$, that is, $f(x) = y$.

Let $g$ be the inverse. The derivative $Df(x) = 1 + Du(x)$ is invertible: if $(1 + Du(x))h = 0$, then $|h| = |Du(x)h| \le q|h|$, so $h = 0$. By the theorem $f$ has near each point $x$ an inverse with a continuous derivative, on an open set around $f(x)$. Since $f$ takes no value twice, it is the same as $g$ there. So $g$ has a continuous derivative.
:::
