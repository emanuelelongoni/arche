---
id: dev.ana.contract.implicit-function.where-the-line-crosses
title: When does an equation make one unknown a function of the others?
status: draft
commission: the reading "when-equation-solvable" of the inquiry "implicit" in docs/proposals/levels
checks: dev.ana.contract.implicit-function.where-the-line-crosses/checks/
mathematics: dev.ana.contract.implicit-function.where-the-line-crosses/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

On a hiking map a contour line joins points of one height. You follow the line for $1200$ metres with your finger. It winds along a slope, smoothly, without a corner. Then, at one place, [it crosses itself][^map].

[^map]: ![map]
  Contour lines around two summits. One of them crosses itself.

:::write guess line
What is there on the ground? And why does this not happen at most places?
:::

A contour line is given by an equation. If $F(x, y)$ is the height above $1200$ metres at the point $(x, y)$, the line consists of all solutions of

$$F(x, y) = 0 .$$

One equation with two unknowns. Choose $x$, and there should be one $y$ that belongs to it. Then the line would be the graph of a function. But a line that crosses itself is not the graph of one function.

## Solved for what?

Begin with a round hollow and the equation $x^2 + y^2 = 1$. Its contour line is a circle. Is $y$ a function of $x$?

On the whole circle, no: to $x = 0$ belong $y = 1$ and $y = -1$. But near the point $(0, 1)$ it is, namely $y = \sqrt{1 - x^2}$. And near $(1, 0)$? There every vertical line a little to the left meets the circle twice, close to the point, and a line a little to the right does not meet it at all. So near this point $y$ is no function of $x$. But $x$ is a function of $y$.

So the question has two parts that one forgets easily: *near which point*, and *solved for which unknown*.

:::pause
What is different at the two points? Stand in the hollow at $(0, 1)$ and at $(1, 0)$, and take a small step in the direction of $y$.
+++
At $(0, 1)$ the step in the direction of $y$ changes the height: the slope in this direction, $2y$, is $2$. At $(1, 0)$ it goes along the contour line, and the slope in this direction is $0$.
:::

This is the whole idea. If the height changes when only $y$ changes, one can use $y$ to repair it: whatever a small step in $x$ has done to the height, a small step in $y$ undoes it. And in only one way.

Let us prove it. Write $F_x$ and $F_y$ for the slopes in the direction of $x$ and of $y$. Let $F(a, b) = 0$ and $F_y(a, b) > 0$, and let both slopes be continuous. Then $F_y$ is positive in [a small rectangle][^box] around $(a, b)$. So on each vertical line in it the height rises all the way up.

[^box]: ![box]
  Positive along the upper side, negative along the lower side, and rising from the lower to the upper. So each vertical line has one zero.

:::pause
Finish the proof. What is the sign of $F$ above $(a, b)$, and below? And a little to the side?
+++
On the vertical line through $(a, b)$ the height is $0$ at $b$, so it is positive at the upper end $(a, b + h)$ and negative at the lower end $(a, b - h)$. Since $F$ is continuous, this remains so for all $x$ near $a$. For each such $x$ the height goes from a negative to a positive value. [It skips no value](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran), so it is $0$ somewhere between, and since it rises, only once.
:::

:::atom ana.contract.implicit-plane | One equation, two unknowns
Let $F$ have continuous slopes $F_x$ and $F_y$ on an open part of the plane, and let $F(a, b) = 0$ and $F_y(a, b) \ne 0$. Then there are $k > 0$ and $h > 0$ such that for each $x$ with $|x - a| < k$ there is exactly one $y = g(x)$ with $|y - b| < h$ and $F(x, y) = 0$. The function $g$ is differentiable, and
$$g'(x) = -\frac{F_x(x, g(x))}{F_y(x, g(x))} .$$
:::

The two numbers $k$ and $h$ belong to the theorem. Without them *the* solution $y$ of the equation makes no sense, for elsewhere there may be others.

That $g$ is differentiable takes [a few lines more](/atom/ana.contract.implicit-plane#proof). Once this is known, the slope of the contour line comes for nothing. Along the line the height does not change. By [the chain rule](/read/dev.ana.linearise.derivative.step-that-vanished) $F_x + F_y \cdot g' = 0$. On the circle this is $2x + 2y\,g' = 0$, so $g' = -\frac xy$, and no root had to be differentiated.

::live ana-implicit/contour

::drills solved-for

## The crossing

When both slopes $F_x$ and $F_y$ are $0$ at a point, the theorem gives nothing, neither for $y$ nor for $x$. The ground is level there. It may be a summit, a hollow, or a pass.

Take the equation $x^3 + y^3 - 3xy = 0$. Its solutions form [a curve with a loop][^folium].

[^folium]: ![folium]
  All solutions of $x^3 + y^3 = 3xy$.

:::pause
At which points of this curve do both slopes vanish?
+++
We have $F_x = 3x^2 - 3y$ and $F_y = 3y^2 - 3x$. If both are $0$, then $y = x^2$ and $x = y^2 = x^4$. So $x = 0$ or $x = 1$. This gives the points $(0, 0)$ and $(1, 1)$. At $(0, 0)$ the function is $0$, at $(1, 1)$ it is $-1$. So on the curve only $(0, 0)$ is such a point.
:::

At every other point the curve is smooth, as a graph over $x$ or over $y$. And at $(0, 0)$ it crosses itself. There is a pass at this place: near it $F$ is almost $-3xy$, which is negative between the positive axes and between the negative ones, and positive in the two other corners. From a pass the ground rises on two sides and falls on two sides, and the lines of its own height lie between.

So where a contour line crosses itself the ground is level, and usually there is a pass. *At any point where the ground is not level, the line is smooth.* A surveyor needs no more than this to see that something is wrong with a map.

One thing the theorem does *not* say. *If $F_y = 0$, then $y$ is no function of $x$.* That would be false. For $y^3 - x = 0$ the slope $F_y$ is $0$ at $(0, 0)$, and yet $y = \sqrt[3]x$ is the only solution for each $x$. It has no slope at $0$. For $y^3 - x^3 = 0$ the solution is even $y = x$. The condition is enough, and it is not necessary.

::drills crossing

## Several unknowns at once

Now let there be more equations, and as many unknowns $y = (y_1, \dots, y_n)$ that one looks for. Besides there are parameters $x = (x_1, \dots, x_m)$ that somebody else may turn. The equations are $F(x, y) = 0$, where $F$ has $n$ components.

The proof with the rectangle does not help any more. For a point with several components there is no *above* and no *below*. So we change the method.

:::pause
We know how to solve $f(z) = w$ near a known solution, if [the derivative can be inverted](/read/dev.ana.contract.inverse-function.arm-on-a-table). But then there must be as many equations as unknowns. Here there are $n$ equations and $m + n$ numbers. Which $m$ equations could one add?
+++
The trivial ones: $x = x$. Let $\Phi(x, y) = (x, F(x, y))$. This map *remembers* the parameters. To solve $F(x, y) = 0$ for given $x$ is to solve $\Phi(x, y) = (x, 0)$.
:::

Let $D_yF$ be the derivative of $F$ if only $y$ changes. It is a map from $\mathbb R^n$ to $\mathbb R^n$. If $D_yF(a, b)$ can be inverted, so can the derivative of $\Phi$: from $(u, v)$ it makes $(u, D_xF\,u + D_yF\,v)$, and if this is $0$, then first $u = 0$ and then $v = 0$. So near $(a, b)$ the map $\Phi$ has a differentiable inverse. The second part of $\Phi^{-1}(x, 0)$ is the solution $y$, and it depends differentiably on $x$.

:::atom ana.contract.implicit-function | The implicit function theorem
Let $F$ be a map from an open set of $\mathbb R^m \times \mathbb R^n$ to $\mathbb R^n$ with a continuous derivative. Let $F(a, b) = 0$, and let $D_yF(a, b)$ be invertible. Then there are open balls $P$ around $a$ and $Q$ around $b$ such that for each $x$ in $P$ there is exactly one $y = g(x)$ in $Q$ with $F(x, y) = 0$. The map $g$ has a continuous derivative, and
$$Dg(x) = -D_yF(x, g(x))^{-1}\,D_xF(x, g(x)) .$$
:::

Two proofs of nearly the same thing. What does each of them know?

| | the rectangle | remembering the parameters |
| --- | --- | --- |
| unknowns | one | any finite number |
| what it uses | a continuous function skips no value | a contraction has a fixed point |
| what one can see | above and below | nothing, but one can calculate the solution by corrections |

::proofs two-methods

## How a root moves

A polynomial has a root $r$. Its coefficients come from a measurement, and they are a little wrong. How wrong is the root?

Here the coefficients are the parameters, and the root is the unknown. Let $P(t) = t^n + c_{n-1}t^{n-1} + \cdots + c_1t + c_0$. The equation is $P(t) = 0$, and its slope in the unknown is $P'(r)$. It is different from $0$ exactly if $r$ is a simple root. So *a simple root is a differentiable function of the coefficients*, near the given ones.

:::pause
Only the coefficient $c_k$ changes. How fast does the root move?
+++
The slope of $P(t)$ in the direction of $c_k$ is $t^k$. So the root moves at the speed $-\dfrac{r^k}{P'(r)}$.
:::

The roots of $t^2 - 5t + 6$ are $2$ and $3$, and $P'(2) = -1$. If the $6$ becomes $6.01$, then the root $2$ moves by about $0.01$. If the $5$ becomes $5.01$, the coefficient of $t$ changes by $-0.01$, and the root $2$ moves by about $-0.02$.

And a double root? The polynomial $t^2$ has the root $0$ twice, and its slope there is $0$. The polynomial $t^2 - \varepsilon$ has [the roots][^fork] $\sqrt\varepsilon$ and $-\sqrt\varepsilon$, and $t^2 + \varepsilon$ has no real root.

[^fork]: ![fork]
  The roots $t$ of $t^2 = c$ over the number $c$. At the double root the curve stands upright.

:::pause
A change by $\varepsilon$ on one side, and one by $\sqrt\varepsilon$ on the other. Where have you met this before?
+++
It is the stretched arm. To pull the hand back by $\varepsilon$ the elbow must bend by about $2\sqrt\varepsilon$, to the one side or to the other, and outwards nothing is possible at all. The two positions of the elbow are the two roots, and the stretched arm is the double root.
:::

With $\varepsilon = \frac1{10\,000}$ the root moves by $\frac1{100}$. So a computer that calculates with sixteen digits knows a double root only to about eight. This is not the fault of the method. The root itself is that sensitive.

::live ana-implicit/roots

::drills roots

:::recall guess
This was your guess about the place on the map.
:::

:::write whole-proof proof | The theorem in the plane, with nothing in front of you
Let $F$ have continuous slopes near $(a, b)$, and let $F(a, b) = 0$ and $F_y(a, b) > 0$. Show that there are $k, h > 0$ such that for each $x$ with $|x - a| < k$ exactly one $y$ with $|y - b| < h$ satisfies $F(x, y) = 0$.
+++ hint
Choose the height $h$ of the rectangle first, and the width $k$ afterwards.
+++
Since $F_y$ is continuous and positive at $(a, b)$, there is an $h > 0$ such that $F_y > 0$ at all points with $|x - a| \le h$ and $|y - b| \le h$. So for each fixed $x$ with $|x - a| \le h$ the function $y \mapsto F(x, y)$ rises strictly from $y = b - h$ to $y = b + h$.

For $x = a$ it is $0$ at $b$. So $F(a, b - h) < 0 < F(a, b + h)$. The function $F$ is continuous. So there is a $k$ with $0 < k \le h$ such that $F(x, b - h) < 0 < F(x, b + h)$ for all $x$ with $|x - a| < k$.

Let $|x - a| < k$. The continuous function $y \mapsto F(x, y)$ is negative at $b - h$ and positive at $b + h$. So it is $0$ at some $y$ between, and since it rises strictly, at only one.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask *near which point*, and *solved for which unknown*. If the equation changes when only this unknown changes, it can be solved for it.
- For several unknowns the derivative in the unknowns must be invertible. Add the parameters to the values, and use the inverse of the larger map.
- The slope of the solution comes from differentiating the equation. No formula for the solution is needed.
- Contour lines are smooth where the ground is not level. Simple roots move smoothly. Where the condition fails, square roots appear, solutions meet, or they end.
:::

## Problems

:::write curve-in-space proof | Two surfaces and a curve
All points of space with $x^2 + y^2 + z^2 = 6$ and $x + y + z = 4$ form a curve, on which $(1, 1, 2)$ lies. Near this point, can $y$ and $z$ be written as functions of $x$? Can $x$ and $y$ be written as functions of $z$? Find the slopes where it is possible.
+++ hint
In each case write down the matrix of the derivative in the two unknowns.
+++
Let $F = (x^2 + y^2 + z^2 - 6,\ x + y + z - 4)$. The derivative in $(y, z)$ has the matrix $\begin{pmatrix} 2y & 2z \\ 1 & 1 \end{pmatrix}$ with the determinant $2y - 2z = -2$ at $(1, 1, 2)$. So $y$ and $z$ are functions of $x$ near this point. Differentiate the equations with respect to $x$: $1 + y' + 2z' = 0$, after division by $2$, and $1 + y' + z' = 0$. So $z' = 0$ and $y' = -1$.

The derivative in $(x, y)$ has the determinant $2x - 2y = 0$ at this point. So the theorem says nothing. In fact it is impossible. The curve is a circle in the plane $x + y + z = 4$, and from the equations $x + y = 4 - z$ and $x^2 + y^2 = 6 - z^2$ one gets
$$(x - y)^2 = 2(6 - z^2) - (4 - z)^2 = -3z^2 + 8z - 4 = (3z - 2)(2 - z) .$$
For $z > 2$ this is negative, so there is no solution. For $z$ a little below $2$ there are two, and both are near $(1, 1, 2)$. The point is the highest one of the circle.
:::

:::write eigenvalue-moves proof | How an eigenvalue moves
Let $A$ be a real $n \times n$ matrix, and let $\lambda$ be a real number that is a simple root of $\det(t \cdot 1 - A)$. Show that every real matrix near $A$ has exactly one real eigenvalue near $\lambda$, and that this one depends differentiably on the entries. Give an example of a double root for which a change of an entry by $\varepsilon$ moves the eigenvalue by $\sqrt\varepsilon$.
+++ hint
The entries are $n^2$ parameters, and there is one unknown.
+++
Let $F(B, t) = \det(t \cdot 1 - B)$ for matrices $B$ and real $t$. This is a polynomial in $t$ and in the entries of $B$, so its derivative is continuous. We have $F(A, \lambda) = 0$, and the slope in $t$ at $(A, \lambda)$ is not $0$, since the root is simple. By the implicit function theorem there are balls around $A$ and around $\lambda$ such that for each $B$ in the one there is exactly one $t = g(B)$ in the other with $F(B, t) = 0$, and $g$ is differentiable. The real solutions of $F(B, t) = 0$ are the real eigenvalues of $B$.

The matrix $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ has the eigenvalue $0$ twice. The matrix $\begin{pmatrix} 0 & 1 \\ \varepsilon & 0 \end{pmatrix}$ has the eigenvalues $\sqrt\varepsilon$ and $-\sqrt\varepsilon$, for $\varepsilon > 0$.
:::

:::write kink proof | A solution with a corner
Find a function $F$ of two variables with continuous slopes such that the solutions of $F(x, y) = 0$ are exactly the points of the graph of $|x|$. What must be true of the slopes of $F$ at $(0, 0)$, whatever $F$ you have found?
+++ hint
A function like $\max(0, t)^2$ has a continuous slope.
+++
For real $t$ let $t_+ = \max(0, t)$. The function $t_+^2$ has the slope $2t_+$, which is continuous. The points of the graph are those with $y - x \ge 0$ and $y + x \ge 0$ for which one of the two numbers is $0$. Let $u = y - x$ and $v = y + x$, and
$$F(x, y) = (u_+)^2 (v_+)^2 + ((-u)_+)^2 + ((-v)_+)^2 .$$
All three terms are at least $0$. The last two vanish exactly if $u \ge 0$ and $v \ge 0$. Then the first is $u^2v^2$, and it is $0$ exactly if $u = 0$ or $v = 0$. So the zeros are the points of the graph.

Both slopes of $F$ must vanish at $(0, 0)$. If $F_y(0, 0) \ne 0$, then near this point the solution would be a differentiable function of $x$, and $|x|$ is not. If $F_x(0, 0) \ne 0$, then near this point $x$ would be a function of $y$. But for small $y > 0$ there are two solutions, $x = y$ and $x = -y$.
:::
