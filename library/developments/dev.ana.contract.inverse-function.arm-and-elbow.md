---
id: dev.ana.contract.inverse-function.arm-and-elbow
title: What does an invertible derivative give?
status: draft
commission: the reading "what-invertible-derivative-give" of the inquiry "implicit" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.ana.contract.inverse-function.arm-and-elbow/checks/
mathematics: dev.ana.contract.inverse-function.arm-and-elbow/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Lay one arm flat on a table and bend it at the elbow. The shoulder stays where it is. Then two angles, one at the shoulder and one at the elbow, decide where the hand is.

Now somebody draws a line on the table, and the hand is to follow it. You can do this at once, and you solve no equations. You see how far the hand is off, and you correct. You look again, and correct again.

But stretch the arm out completely, and try to pull the hand back by one millimetre, straight towards the shoulder. The elbow must leave the line by a surprising amount. And no pair of angles brings the hand one millimetre farther out.

:::write guess line
The two angles may change only a little. In which positions of the arm can the hand then go a little way in every direction that somebody asks for? What is different about the others?
:::

## Two angles and a place

Let the upper arm and the forearm both have the length $1$. (Think of $25$ centimetres.) The shoulder is at $(0, 0)$. Let $\alpha$ be the direction of the upper arm, and let $\beta$ be the angle by which the elbow is bent, so that $\beta = 0$ is the stretched arm. [The hand is at][^arm]

$$f(\alpha, \beta) = \begin{pmatrix}\cos\alpha + \cos(\alpha + \beta)\\ \sin\alpha + \sin(\alpha + \beta)\end{pmatrix} .$$

[^arm]: ![arm]
  The arm with its two angles. In pale lines the other position that brings the hand to the same place.

We begin with $\alpha = 0$ and $\beta = \frac\pi2$. The upper arm points to the right, the forearm points up, and the hand is at $(1, 1)$. Somebody asks for the place $(1.2,\ 1.1)$. This is $5$ centimetres to the right and $2\frac12$ up. Which angles?

:::pause
Start in this position, and turn only the shoulder, by a very small angle $t$. In which direction does the hand set out, and how far does it go? Then turn only the elbow.
+++
If only the shoulder turns, the hand moves on a circle around $(0, 0)$. It is at $(1, 1)$, so it sets out in the direction $(-1, 1)$, and goes to about $(1, 1) + t\,(-1, 1)$. If only the elbow turns, the hand moves around the elbow, which is at $(1, 0)$. It sets out to the left, to about $(1, 1) + t\,(-1, 0)$.
:::

These two answers are the columns of the [derivative][^derivative]:

$$A = Df\!\left(0, \tfrac\pi2\right) = \begin{pmatrix}-1 & -1\\ 1 & 0\end{pmatrix} .$$

[^derivative]: The linear map with $f(a + h) = f(a) + Df(a)h + r(h)$, where the error $r(h)$ is small in comparison with $h$. [What takes the place of the slope?](/read/dev.ana.linearise.derivative.step-that-vanished) Angles are measured by the arc on a circle of radius $1$, so that $\frac\pi2$ is a right angle.

It takes a small change of the angles to a change of the place. We want to go the other way. The place should change by $(0.2,\ 0.1)$, so we ask for the angles $h$ with $Ah = (0.2,\ 0.1)$:

$$h = \begin{pmatrix}0 & 1\\ -1 & -1\end{pmatrix}\begin{pmatrix}0.2\\ 0.1\end{pmatrix} = \begin{pmatrix}0.1\\ -0.3\end{pmatrix} .$$

Here the first matrix is $A^{-1}$.

So turn the shoulder by $0.1$, and take $0.3$ off the bend of the elbow. The hand arrives at about $(1.194,\ 1.080)$. It is about $5$ millimetres off.

Now we should correct again. But the arm is in a new position, and there the derivative is another one. Let us be lazy, and use *the same matrix* $A^{-1}$ once more, for the new error. And again, [and again][^target].

| corrections | $\alpha$ | $\beta$ | error of the hand |
|---:|---:|---:|---:|
| $0$ | $0.0°$ | $90.0°$ | $55.9$ mm |
| $1$ | $5.7°$ | $72.8°$ | $5.3$ mm |
| $2$ | $6.9°$ | $71.3°$ | $0.68$ mm |
| $3$ | $7.0°$ | $71.1°$ | $0.13$ mm |
| $4$ | $7.0°$ | $71.0°$ | $0.02$ mm |

[^target]: ![target]
  The places of the hand, seen from above, and around the target ten times as large. After two corrections one hardly sees a difference.

It works, with a matrix that is right only for a position that we have long left. Why?

::live ana-contract/arm show=correct

::drills correct

## Why the corrections come to rest

Let $U$ be an open part of $\mathbb R^n$ with $n \ge 1$, let $f$ be a map from $U$ to $\mathbb R^n$, and let $a$ be a point of $U$. We suppose that $f$ is *continuously differentiable*: there is a derivative $Df(x)$ at every point $x$ of $U$, and it depends continuously on $x$. Let $A = Df(a)$ have an inverse. Write $b = f(a)$. Somebody asks for a value $y$ near $b$, and we look for an $x$ with $f(x) = y$.

The correction takes a guess $x$ to

$$S(x) = x + A^{-1}\bigl(y - f(x)\bigr) .$$

If the error $y - f(x)$ is $0$, nothing is changed, and if nothing is changed, the error is $0$. So the solutions are exactly the points that $S$ leaves alone. And we know [when repeating a step leads to such a point][^banach]: it does if any two walkers come closer by a fixed factor.

[^banach]: If $S$ maps a complete space that is not empty to itself, and $d(Sx, Sx') \le q\,d(x, x')$ for all $x$ and $x'$, with one number $q < 1$, then $S$ leaves exactly one point alone, and repeating $S$ leads to it from everywhere. [When does repeating a step lead to a solution?](/read/dev.ana.contract.banach.repeating-a-step)

:::pause
Suppose for a moment that $f$ is as simple as possible: $f(x) = b + A(x - a)$ for all $x$ in $\mathbb R^n$. What does $S$ do to two guesses $x$ and $x'$?
+++
It takes both to the same point: $S(x) = x + A^{-1}(y - b) - (x - a) = a + A^{-1}(y - b)$, and the guess $x$ has disappeared. One correction is enough, from everywhere.
:::

The derivative of $S$ at $x$ is

$$\begin{aligned}DS(x) &= 1 - A^{-1}Df(x) \\ &= A^{-1}\bigl(A - Df(x)\bigr) ,\end{aligned}$$

where $1$ is the map that changes nothing. At $a$ this is $0$. As $Df$ is continuous, it is still small near $a$. So there is a radius $r > 0$ such that the closed ball $B$ around $a$ with this radius lies in $U$, and $\|DS(x)\| \le \frac12$ for all $x$ in $B$. A bound for the derivative [bounds the change][^segment], so

$$|S(x) - S(x')| \le \tfrac12\,|x - x'|$$

for all $x$ and $x'$ in $B$.

[^segment]: Along a straight segment on which the norm of the derivative is at most $M$, a map moves at most $M$ times as far as its argument. [How far apart can two maps with the same derivative be?](/read/dev.ana.linearise.antiderivatives.two-altimeters) In a ball the segment between two points stays in the ball.

This is the answer to our question. The lazy matrix is not the right one at other points. But it is nearly right, and "nearly" is enough for a factor of $\frac12$. Notice also that $y$ does not appear in this estimate. The same ball serves for all values that somebody may ask for.

Are we done? Two walkers in $B$ come closer. But nobody has said that they stay in $B$.

:::pause
How far may $y$ be from $b$, so that $S$ takes every point of $B$ to a point of $B$? Look first at what $S$ does to $a$.
+++
$S(a) - a = A^{-1}(y - b)$ has at most the length $\|A^{-1}\|\,|y - b|$. Let this be less than $\frac r2$. Then for every $x$ in $B$
$$\begin{aligned}|S(x) - a| &\le |S(x) - S(a)| + |S(a) - a| \\ &< \tfrac12\,r + \tfrac12\,r = r .\end{aligned}$$
So it is enough that $|y - b| < \frac r{2\,\|A^{-1}\|}$. We even see that $S(x)$ is never on the rim of $B$.
:::

Now all is in place. The ball $B$ is closed, so it is complete, and it contains $a$. For every $y$ with $|y - b| < \frac r{2\|A^{-1}\|}$ there is *exactly one* $x$ in $B$ with $f(x) = y$, it lies inside $B$ and not on the rim, and the corrections lead to it from every guess in $B$.

The bound is careful. For the arm in our example it only permits places that are nearer than the one that was asked for. That the corrections in the table come to rest needs [a closer look at the arm][^closer].

[^closer]: Describe the arm by the directions $\alpha$ and $\gamma = \alpha + \beta$ of its two parts. The corrections stay the same. Then $S$ has the derivative $\begin{pmatrix}1 - \cos\alpha & -\cos\gamma\\ -\sin\alpha & 1 - \sin\gamma\end{pmatrix}$. Its columns are at most as long as $|\alpha|$ and $|\gamma - \frac\pi2|$. So its norm is at most the distance from the beginning $(0, \frac\pi2)$. In the ball with the radius $0.4$ the factor is $0.4$. The first correction has the length $\sqrt{0.05}$, and $\sqrt{0.05} + 0.4 \cdot 0.4 < 0.4$. So no guess leaves this ball.

## The way back

So near $a$ and $b$ the map $f$ can be undone. Call the inverse $g$: it takes $y$ to the one solution $x$ in $B$. What sort of map is $g$? If the value that is asked for moves a little, does the solution move only a little?

Look again at two points $x$ and $x'$ in $B$. From the formula for $S$ we get $x - x' = S(x) - S(x') + A^{-1}\bigl(f(x) - f(x')\bigr)$. The first difference is at most half as long as $x - x'$. So the second must be at least the other half:

$$|x - x'| \le 2\,\|A^{-1}\|\,|f(x) - f(x')| .$$

So $g$ stretches distances at most by the factor $2\|A^{-1}\|$. In particular it is continuous. And it has a derivative. We can guess it: if $f$ is nearly the linear map $C = Df(x)$ near $x$, then $g$ should be nearly $C^{-1}$. [There is such an inverse][^near] at every point $x$ of $B$.

[^near]: On $B$ the map $A^{-1}C$ differs from $1$ by a map $E$ of norm at most $\frac12$. So $1 - E$ can be inverted by the series $1 + E + E^2 + \cdots$ [What can one do in a space whose points are maps?](/read/dev.ana.operators.exponential.carousel)

:::write slope proof | The derivative of the inverse
Let $x$ be a point inside $B$ whose value $y = f(x)$ satisfies the bound above, and let $C = Df(x)$. For $y'$ near $y$ let $x' = g(y')$. Then $y' - y = C(x' - x) + \rho$ with an error $\rho$ that is small in comparison with $x' - x$. Show that $g$ is differentiable at $y$ with the derivative $C^{-1}$.
+++ hint
Apply $C^{-1}$ to the equation. In comparison with what must the new error be small?
+++
We get $x' - x = C^{-1}(y' - y) - C^{-1}\rho$, that is, $g(y') = g(y) + C^{-1}(y' - y) - C^{-1}\rho$. It remains to show that $C^{-1}\rho$ is small in comparison with $y' - y$.

Its length is at most $\|C^{-1}\|\,|\rho|$. Let $\varepsilon > 0$. For $x'$ close enough to $x$ we have $|\rho| \le \varepsilon\,|x' - x| \le 2\varepsilon\,\|A^{-1}\|\,|y' - y|$. And $x'$ is close to $x$ if $y'$ is close to $y$, by the same inequality. So the error is at most $2\varepsilon\,\|C^{-1}\|\,\|A^{-1}\|$ times as long as $y' - y$, for all $y'$ close enough to $y$. As $\varepsilon$ may be as small as we like, this is the claim.
:::

:::atom ana.contract.inverse-function | The inverse function theorem
Let $U$ be open in $\mathbb R^n$, with $n \ge 1$, and let $f$ be a continuously differentiable map from $U$ to $\mathbb R^n$. Let $a$ be a point of $U$ at which $Df(a)$ has an inverse. Then there are open sets $W$ around $a$ and $V$ around $f(a)$ such that $f$ takes $W$ to $V$, each point of $V$ from exactly one point of $W$. The inverse $g$ from $V$ to $W$ is continuously differentiable, and

$$Dg(f(x)) = Df(x)^{-1} \qquad\text{for all } x \text{ in } W .$$
:::

(For $V$ take the ball of all $y$ with $|y - b| < \frac r{2\|A^{-1}\|}$, and for $W$ the points inside $B$ with a value in $V$. That $Dg$ is continuous follows from the formula, for if [an invertible map changes a little][^perturb], so does its inverse.)

[^perturb]: Exactly: if $q = \|C^{-1}\|\,\|C' - C\| < 1$, then $C'$ has an inverse too, and $\|C'^{-1} - C^{-1}\| \le \frac{\|C^{-1}\|\,q}{1 - q}$. [Operators near an invertible one](/atom/ana.contract.perturbation)

We know the derivative of $g$, and we have no formula for $g$. This is the usual case. One can say how the angles of the arm change when the hand moves, without having solved the equations for the angles.

:::pause
Must the derivative have an inverse? The function $x^3$ on the line has the slope $0$ at $0$, and yet it can be undone.
+++
Yes, it can, by the cube root. But the cube root [has no slope at $0$][^cube]. This is no accident. Suppose that $g$ undoes $f$ and is differentiable at $f(a)$. Then $g(f(x)) = x$ near $a$, and the chain rule gives $Dg(f(a)) \circ Df(a) = 1$. So $Df(a)$ has an inverse. Without it there may be an inverse of $f$, but none that is differentiable at $f(a)$.
:::

[^cube]: $\frac{\sqrt[3]t}t = \frac1{\sqrt[3]{t^2}}$ grows beyond every bound for $t \to 0$.

::drills invert

## Near the point, and no farther

Now it is tempting to go on. Suppose that the derivative has an inverse not only at one point, but everywhere. Then $f$ can be undone near every point. So can it be undone?

:::atom ana.contract.false-global-inverse | Everywhere locally, so altogether?
Let $f$ be a continuously differentiable map from the plane to itself, and let $Df(x)$ have an inverse at every point $x$. Then $f$ takes no value twice.
:::

:::pause
Test this with $f(x, y) = (e^x\cos y,\ e^x\sin y)$. What does $f$ do to a vertical line?
+++
The determinant of the derivative is $e^{2x}(\cos^2y + \sin^2y) = e^{2x}$, and this is never $0$. But a vertical line is wound around a circle with the radius $e^x$, again and again: $f(x, y + 2\pi) = f(x, y)$. The claim is false.
:::

On the line it is true: a continuous slope that is never $0$ [keeps its sign][^sign], so the function goes strictly up or strictly down. In the plane there are other ways to come back to a value than to turn round. One can go around something.

[^sign]: It skips no value. [Why is no value skipped?](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran) That a positive slope makes a function go strictly up is shown in [What does the sign of the slope say?](/read/dev.ana.deriv.sign.under-your-feet)

The arm shows it, too. A full turn of the shoulder changes nothing. And even without full turns there are two positions for every place whose distance from the shoulder is more than $0$ and less than $2$: the elbow can be on the one side or on the other. The theorem does not say *the* solution. It says that there is one solution near the position in which the arm is now.

## The stretched arm

Where does the arm have no inverse derivative? In general

$$Df = \begin{pmatrix}-\sin\alpha - \sin\gamma & -\sin\gamma\\ \cos\alpha + \cos\gamma & \cos\gamma\end{pmatrix} ,$$

where $\gamma$ stands for $\alpha + \beta$.

:::pause
Calculate the determinant. It becomes very short. Could one have known beforehand that $\alpha$ does not appear in it?
+++
It is $-\sin\alpha\cos\gamma + \cos\alpha\sin\gamma = \sin(\gamma - \alpha) = \sin\beta$. The other terms cancel.

If the whole arm is turned at the shoulder, the picture on the table is turned, and a turn changes neither areas nor left and right. The determinant says [by which factor small areas are multiplied][^volume]. So it cannot depend on $\alpha$.
:::

[^volume]: And its sign says whether left and right are exchanged. [What does a map do to volume?](/read/dev.lin.det.maps.same-factor)

So there is an inverse as long as the arm is neither stretched ($\beta = 0$) nor folded ($\beta = \pi$). [A small square of angles][^squares] gives the hand a small field in which it can move. To first order its area is $|\sin\beta|$ times the area of the square. If the elbow is bent at a right angle, this factor is $1$. If the arm is nearly stretched, the field is a thin strip.

[^squares]: ![squares]
  The places that the hand can reach if both angles change by at most a little. On the left with a right angle at the elbow, on the right with $\beta = \frac\pi9$.

In the stretched arm both columns of the derivative are at right angles to the arm. At first order, neither angle moves the hand outwards or inwards. How far must the elbow turn, to pull the hand back by $\varepsilon$? For $0 \le \beta \le \pi$ the hand is at the distance $2\cos\frac\beta2$ from the shoulder. This should be $2 - \varepsilon$, so $\varepsilon = 2 - 2\cos\frac\beta2 = 4\sin^2\frac\beta4$. For a small $\varepsilon$ this gives

$$\beta \approx 2\sqrt\varepsilon .$$

One millimetre is $\varepsilon = \frac1{250}$ of a forearm of $25$ centimetres, and then $\beta$ is about $7$ degrees. The root is the trouble. If $\varepsilon$ is a hundred times smaller, $\beta$ is only about ten times smaller. Here the solution changes *much* faster than what is asked for, and no factor bounds it. In the other direction, outwards, there is no solution at all.

In the folded arm the hand is at the shoulder. If one may first turn the whole arm, the hand can then set out in every direction. But small changes of the angles do not permit this. For $\beta$ near $\pi$ the hand lies on the line through the shoulder with the direction $\alpha + \frac\beta2$, and this line is nearly perpendicular to the upper arm. So with small changes the hand does not get to the places in the direction of the arm, however near they are.

::live ana-contract/arm show=field

::drills limits

:::note
*The same trouble elsewhere.* The double solution of $x^2 = 0$ becomes $\pm\sqrt\varepsilon$ for $x^2 = \varepsilon$, and nothing for $x^2 = -\varepsilon$. Wherever a derivative loses its inverse, look for solutions that meet, and for roots of small numbers.
:::

## From memory

:::recall guess
In every position in which the arm is neither stretched nor folded, small changes of the angles bring the hand a little way in every direction, and the angles follow smoothly. The stretched arm cannot go outwards. The folded arm must first be turned.
:::

:::note
*Three things in the right order.* Do not look back. Two guesses come closer. No guess leaves the ball. The ball has no holes. Which of them limits the values that one may ask for?
:::

:::write whole-proof proof | Solve it by corrections
Let $f$ be a continuously differentiable map from an open set $U$ of $\mathbb R^n$ to $\mathbb R^n$, with $n \ge 1$, let $a$ be a point of $U$, and let $A = Df(a)$ have an inverse. Show that there are a closed ball $B$ around $a$ and a number $s > 0$ such that for every $y$ with $|y - f(a)| < s$ there is exactly one $x$ in $B$ with $f(x) = y$.
+++ hint
Which points does $S(x) = x + A^{-1}(y - f(x))$ leave alone?
+++
Let $S(x) = x + A^{-1}(y - f(x))$. Then $S(x) = x$ exactly if $f(x) = y$. The derivative $DS(x) = A^{-1}(A - Df(x))$ does not depend on $y$. It is $0$ at $a$ and depends continuously on $x$. So there is a closed ball $B$ around $a$ in $U$, with a radius $r > 0$, on which its norm is at most $\frac12$. Hence $|S(x) - S(x')| \le \frac12|x - x'|$ for all $x$ and $x'$ in $B$.

Let $s = \frac r{2\|A^{-1}\|}$ and $|y - f(a)| < s$. Then $|S(a) - a| = |A^{-1}(y - f(a))| < \frac r2$, and for $x$ in $B$ we get $|S(x) - a| \le |S(x) - S(a)| + |S(a) - a| < r$. So $S$ takes $B$ to itself. Since $B$ is closed in $\mathbb R^n$, it is complete, and it contains $a$. A map of a complete space that is not empty to itself that brings any two points closer by the factor $\frac12$ leaves exactly one point alone.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To solve an equation near a known solution, correct the guess by the inverse of the derivative, applied to the error. One derivative may serve for all corrections.
- A rough inverse is good enough, if the step brings any two guesses closer by a fixed factor. Then ask whether the step stays in the region where this holds.
- The inverse has the inverse derivative, also when nobody has a formula for the inverse.
- The theorem speaks about a neighbourhood. That it holds near every point does not make it hold altogether.
- Where the derivative has no inverse, small demands can need large changes, and some cannot be met.
:::

## Problems

:::write wiggle proof | One good slope is not enough
Let $f(0) = 0$ and $f(x) = x + 2x^2\sin\frac1x$ for $x \ne 0$. Show that $f$ is differentiable everywhere and has the slope $1$ at $0$. Show that there is no interval around $0$ on which $f$ takes no value twice. Which line of the proof fails?
+++ hint
Calculate the slope at the points $\frac1{2\pi n}$ and $\frac1{(2n + 1)\pi}$.
+++
At $0$ we have $\frac{f(x) - f(0)}x = 1 + 2x\sin\frac1x \to 1$. For $x \ne 0$ the slope is $f'(x) = 1 + 4x\sin\frac1x - 2\cos\frac1x$. At $\frac1{2\pi n}$ this is $1 - 2 = -1$, and at $\frac1{(2n + 1)\pi}$ it is $1 + 2 = 3$.

Every interval around $0$ contains points of both kinds. A continuous function on an interval that takes no value twice goes [strictly up or strictly down][^up], and then its slope is nowhere negative, or nowhere positive. So $f$ takes some value twice on each such interval.

The proof needs an interval around $0$ on which $S'(x) = 1 - f'(x)$ has at most the size $\frac12$. At the points above $S'$ is $2$ and $-2$, and they come as close to $0$ as one likes. So there is no such interval. This is possible only because the slope is not continuous at $0$.
:::

[^up]: [When can a function be undone?](/read/dev.ana.cont.injective-monotone.first-arrivals)

:::write roots proof | Square roots of matrices
For a real matrix $X$ with two rows and two columns let $f(X) = X^2$. The matrices form a space with four dimensions. Let $1$ be the unit matrix.

1. Find $Df(X)H$. Show that every matrix $Y$ close enough to $1$ has exactly one square root near $1$.
2. Write down the corrections for this square root, beginning with $X = 1$.
3. How many square roots does $1$ itself have? What is $Df$ at the root $J = \begin{pmatrix}1 & 0\\ 0 & -1\end{pmatrix}$?
+++ hint
For the first part multiply out $(X + H)^2$, and do not exchange factors. For the third part try $\begin{pmatrix}c & s\\ s & -c\end{pmatrix}$.
+++
1. $(X + H)^2 = X^2 + XH + HX + H^2$, and $H^2$ is small in comparison with $H$. So $Df(X)H = XH + HX$, which depends continuously on $X$. At $1$ it is $2H$, and this map has an inverse. So the theorem applies: there are open sets around $1$ and around $f(1) = 1$ between which $f$ can be undone.
2. $A^{-1}$ halves every matrix. So $S(X) = X + \frac12(Y - X^2)$. The first correction gives $1 + \frac12(Y - 1)$.
3. Infinitely many. For all numbers $c$ and $s$ with $c^2 + s^2 = 1$ the matrix in the hint has the square $1$. (It is a reflection.) At $J$ we get $JH + HJ = \begin{pmatrix}2h_{11} & 0\\ 0 & -2h_{22}\end{pmatrix}$ for $H = \begin{pmatrix}h_{11} & h_{12}\\ h_{21} & h_{22}\end{pmatrix}$. This is $0$ for some $H \ne 0$, so there is no inverse. It could not be otherwise, because there are other roots of $1$ as close to $J$ as one likes.
:::

The next page asks about [one equation with several unknowns](/read/dev.ana.contract.implicit-function.lines-that-cross). There one can solve only for some of them, and the others stay free.
