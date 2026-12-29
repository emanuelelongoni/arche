---
id: dev.ana.contract.implicit-function.lines-that-cross
title: When does an equation make one unknown a function of the others?
status: draft
commission: the reading "when-equation-solvable" of the inquiry "implicit" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.ana.contract.implicit-function.lines-that-cross/checks/
mathematics: dev.ana.contract.implicit-function.lines-that-cross/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

On a hiking map each contour line joins places of the same height. Follow one of them with your finger. Most of the time it is a smooth curve, and it comes back to where it began.

Now follow [the line of $1200$ metres][^map]. At one place it crosses itself.

[^map]: ![map]
  A piece of the map. The strong line has the height $1200$ metres.

:::write guess line
What is there on the ground, at the place where the line crosses itself? And why does this not happen at the other places?
:::

## Solved for what?

A contour line is given by an equation. If $H(x, y)$ is the height at the place $(x, y)$, the line consists of all solutions of $H(x, y) = 1200$. We put everything on one side and write $F(x, y) = 0$.

To follow the line means to know, for each $x$, which $y$ belongs to it. So we ask whether the equation makes $y$ a function of $x$. Take the simplest closed line, the circle

$$x^2 + y^2 - 1 = 0 .$$

:::pause
Is $y$ a function of $x$ on the circle? Look at the whole circle, then only near $(0, 1)$, and then only near $(1, 0)$.
+++
On the whole circle it is not: above each $x$ with $-1 < x < 1$ there are two points. Near $(0, 1)$ it is, namely $y = \sqrt{1 - x^2}$. Near $(1, 0)$ it is not, however close we look: a little to the left of $1$ there are two solutions $y$, one above and one below, and to the right there is none. But there $x$ is a function of $y$, namely $x = \sqrt{1 - y^2}$.
:::

So the question needs two additions. *Near which solution? And solved for which unknown?* At $(1, 0)$ the circle is as smooth as anywhere. Only our wish to solve for $y$ was a bad one.

What distinguishes $y$ at $(0, 1)$? If we go up from there, the value of $x^2 + y^2 - 1$ becomes positive at once, and if we go down, it becomes negative. At $(1, 0)$ it becomes positive in both directions.

## A small rectangle

We make a proof of this. Let $F$ be a function of two variables whose partial derivatives $F_x$ and $F_y$ are continuous. (Then $F$ [has a derivative at each point][^partial], and so it is continuous.) Let $F(a, b) = 0$, and suppose that $F_y(a, b) > 0$.

[^partial]: The partial derivative $F_y$ is the slope in the direction of $y$, with $x$ fixed. That continuous partial derivatives give a derivative is shown in [When is it enough to look along the axes?](/read/dev.ana.linearise.partials.fog-on-the-mountain)

:::pause
We want to find, for every $x$ near $a$, a solution $y$ near $b$, and to know that there is only one. What does $F_y > 0$ give on a short vertical segment through $(a, b)$? What remains of it on the segments to its left and right?
+++
As $F_y$ is continuous, it is positive in a whole square around $(a, b)$. So in this square $F$ goes [strictly up][^up] along every vertical segment. On the segment through $(a, b)$ it is $0$ in the middle, so it is negative at the lower end and positive at the upper end. And as $F$ is continuous, it is still negative at the lower end and positive at the upper end if $x$ is close enough to $a$.
:::

[^up]: A positive slope on an interval makes a function go strictly up. [What does the sign of the slope say?](/read/dev.ana.deriv.sign.under-your-feet)

Now we have [a rectangle][^rectangle], from $b - h$ to $b + h$ in height and around $a$ in width. $F$ is positive along the whole upper side, negative along the whole lower side, and goes strictly up in between. On each vertical segment $F$ [skips no value][^skip], so it has the value $0$ somewhere. It goes strictly up, so it has this value only once. Existence and uniqueness, both from one picture.

[^rectangle]: ![rectangle]
  Positive above, negative below, and strictly upwards on each vertical line. So on each of them there is exactly one zero.

[^skip]: A continuous function on an interval that is negative at one end and positive at the other is $0$ somewhere. [Why is no value skipped?](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran)

Call the solution $g(x)$. It is continuous. For in the proof we may choose $h$ as small as we like. So for $x$ close to $a$ the solution is as close to $b$ as we like. And every other point $(x, g(x))$ in the rectangle is as good as $(a, b)$, since $F_y$ is positive there, too.

Which slope does $g$ have? If we knew that $g$ has one, we could differentiate the equation $F(x, g(x)) = 0$, and the chain rule would give $F_x + F_y\,g'(x) = 0$. But we do not know it yet.

:::write slope proof | The solution has a slope
Let $g(a) = b$, let $g$ be continuous at $a$, let $F(x, g(x)) = 0$ for all $x$ near $a$, and let $F$ be differentiable at $(a, b)$ with $F_y(a, b) \ne 0$. Show that $g$ has the slope $-\frac{F_x(a, b)}{F_y(a, b)}$ at $a$.
+++ hint
Let $s$ be a small step in $x$, and $t = g(a + s) - b$. Write down what the derivative of $F$ says about $F(a + s, b + t)$. In the error there is $|t|$. First show that $|t|$ is at most a fixed multiple of $|s|$.
+++
Write $p = F_x(a, b)$ and $q = F_y(a, b)$. Let $s \ne 0$ be small and $t = g(a + s) - b$. Then
$$0 = F(a + s, b + t) = p\,s + q\,t + \rho ,$$
and for every $\varepsilon > 0$ we have $|\rho| \le \varepsilon\,(|s| + |t|)$ as soon as $s$ and $t$ are small enough. As $g$ is continuous at $a$, it is enough that $s$ is small.

First take $\varepsilon = \frac{|q|}2$. Then $|q|\,|t| \le |p|\,|s| + \frac{|q|}2\,(|s| + |t|)$, and so $|t| \le M|s|$ with $M = \frac{2|p|}{|q|} + 1$. Now let $\varepsilon$ be arbitrary. From $\frac ts = -\frac pq - \frac{\rho}{q\,s}$ and $|\rho| \le \varepsilon\,(1 + M)\,|s|$ we see that $\frac ts$ differs from $-\frac pq$ by at most $\frac{\varepsilon\,(1 + M)}{|q|}$. So the limit is $-\frac pq$.
:::

:::atom ana.contract.implicit-plane | Solving for one of two unknowns
Let $F$ be a real function on an open set of the plane with continuous partial derivatives. Let $F(a, b) = 0$ and $F_y(a, b) \ne 0$. Then there are $k > 0$ and $h > 0$ such that for every $x$ with $|x - a| < k$ there is exactly one $y = g(x)$ with $|y - b| < h$ and $F(x, y) = 0$. The function $g$ is differentiable, and

$$g'(x) = -\frac{F_x(x, g(x))}{F_y(x, g(x))} .$$
:::

(If $F_y(a, b)$ is negative, take $-F$ in the place of $F$.) For the circle this gives $g'(x) = -\frac{2x}{2y} = -\frac xy$. We have found the slope without a root. And we see where it cannot work: at $y = 0$.

::drills unknown

## Where the line crosses

The theorem answers the second half of our question. Let $F$ again have continuous partial derivatives. At a solution of $F(x, y) = 0$ let one of the two be different from $0$. Then near this point the line is the graph of a differentiable function, over the one axis or over the other. Such a graph does not cross itself. So a line can cross itself only where *both* partial derivatives are $0$. There the ground is level.

The map at the beginning was drawn with

$$F(x, y) = x^3 + y^3 - 3xy ,$$

where the height is counted from $1200$ metres, in a unit that need not interest us.

:::pause
Where is the ground level in this landscape? Which of these places have the height of the line?
+++
$F_x = 3x^2 - 3y$ and $F_y = 3y^2 - 3x$. Both are $0$ if $y = x^2$ and $x = y^2$. Then $x = x^4$, so $x = 0$ or $x = 1$. The level places are $(0, 0)$ and $(1, 1)$. Their heights are $F(0, 0) = 0$ and $F(1, 1) = -1$. So only $(0, 0)$ is on the line, and at all other points the line is smooth.
:::

What does the ground look like at $(0, 0)$? Close to it $x^3$ and $y^3$ are much smaller than $x$ and $y$. Along the line $y = x$ we have $F = 2x^3 - 3x^2$, which is negative on both sides. Along $y = -x$ we have $F = 3x^2$, which is positive on both sides. The place is a [pass][^pass]. One comes up to it from two valleys, and on the right and on the left the ground rises.

That exactly two pieces of the line meet there, one can see with $s = x + y$ and $v = x - y$. Multiply out, and

$$4F = s^2(s - 3) + 3(1 + s)\,v^2 .$$

For $-1 < s \le 3$ this is $0$ exactly if $v = \pm s\,\sqrt{\frac{3 - s}{3(1 + s)}}$. Near $s = 0$ the root is close to $1$. So these are two smooth lines through $(0, 0)$, one close to $v = s$, that is, $y = 0$, and one close to $v = -s$, that is, $x = 0$. They separate two high parts from two low parts.

[^pass]: So is every place where one can go uphill in two opposite directions, and downhill in two others. How to recognise it from second derivatives is the question of [What does the second derivative decide?](/read/dev.ana.linearise.critical.every-direction-up)

The line also has a loop, around the hollow at $(1, 1)$: the part with $0 \le s \le 3$, where the two pieces part at $(0, 0)$ and meet again at $(\frac32, \frac32)$. Where is the loop farthest up on the map?

:::pause
If $F_y \ne 0$ at the farthest point, the slope must be $0$ there. Find it. Why can $F_y$ not be $0$ there?
+++
The slope is $-\frac{F_x}{F_y}$, so we need $F_x = 0$ and $F_y \ne 0$. $F_x = 0$ means $y = x^2$. In the equation of the line this gives $x^3 + x^6 - 3x^3 = 0$, so $x^3 = 2$, if $x \ne 0$. The point is $(\sqrt[3]2, \sqrt[3]4)$, about $(1.26,\ 1.59)$. The loop is [closed and bounded][^compact], so there is a farthest point, and it is not $(0, 0)$. If $F_y$ were $0$ there, then $F_x \ne 0$, and near this point the line would be a graph over the axis of $y$. So it would go on farther up.
:::

[^compact]: On a closed and bounded set of the plane that is not empty every continuous function with real values has a largest value. For an interval this is shown in [What does a closed interval give?](/read/dev.ana.cont.extreme.fastest-kilometre)

Now a trap. Where $F_y$ is not $0$, one can solve for $y$. It is tempting to say: and where $F_y = 0$, one cannot.

:::pause
Test this at $(0, 0)$ with $F(x, y) = y^3 - x$, and with $F(x, y) = y^3 - x^3$.
+++
In both cases $F_y = 3y^2$ is $0$ at $(0, 0)$. But $y^3 = x$ has exactly one solution for each $x$, namely $y = \sqrt[3]x$. It has no slope at $0$. And $y^3 = x^3$ means $y = x$. This is as smooth as a function can be, and even the ground is level at $(0, 0)$.
:::

So the theorem gives a condition that is *enough*. If it fails, nothing is decided, and one must look more closely. In the same way, a level place need not be a crossing. At $(1, 1)$ the contour line of the height $-1$ is, near this place, a single point.

::live ana-contract/height-line

::drills crossing

## Several unknowns

Now let there be $n$ equations with $n$ unknowns $y$, and besides them $m$ parameters $x$. We write them as one equation $F(x, y) = 0$, where $F$ takes a pair of $x$ in $\mathbb R^m$ and $y$ in $\mathbb R^n$ to a point of $\mathbb R^n$. Let $F(a, b) = 0$. Can we solve for $y$?

The rectangle does not help any more. It lived from above and below, from a sign that changes. For $n = 2$ the values of $F$ are points of the plane, and they can go around $0$ without ever meeting it. We need another idea.

If there were no parameters, we would know what to do. An equation $f(y) = z$ with as many equations as unknowns can be solved near a known solution, if [the derivative has an inverse][^inverse]. We have too many unknowns, $m + n$, and only $n$ equations.

[^inverse]: The corrections $y + A^{-1}(z - f(y))$ come to rest. This needs a continuously differentiable $f$, a $z$ close to the known value, and a beginning $y$ close to the known solution, at which $A$ is the derivative. [What does an invertible derivative give?](/read/dev.ana.contract.inverse-function.arm-and-elbow)

:::pause
How can we get $m$ more equations, without asking for anything new?
+++
Add the equations $x = x$. That is, look at the map
$$\Phi(x, y) = (x,\ F(x, y)) ,$$
which remembers the parameters. It takes $\mathbb R^m \times \mathbb R^n$ (or an open part of it) to $\mathbb R^m \times \mathbb R^n$. To solve $F(x, y) = 0$ for a given $x$ means to solve $\Phi(x, y) = (x, 0)$.
:::

From now on let $F$ be continuously differentiable near $(a, b)$. Let $D_xF$ and $D_yF$ be the two parts of the derivative of $F$: what it does to a step $s$ of the parameters, and to a step $t$ of the unknowns. Then the derivative of $\Phi$ at $(a, b)$ is

$$(s, t) \mapsto \bigl(s,\ D_xF\,s + D_yF\,t\bigr) .$$

When does it have an inverse? If $D_yF$ has one, we can calculate back: from the pair $(s, u)$ we get $s$ for nothing, and then $t = D_yF^{-1}(u - D_xF\,s)$. So near $(a, b)$ and $(a, 0)$ the map $\Phi$ can be undone by a differentiable map. (An inverse of the derivative at this one point would not be enough. Here $\Phi$ is continuously differentiable near it, because $F$ is.) The inverse remembers $x$, too. So it takes $(x, 0)$ to $(x, g(x))$, and this $g$ is what we wanted.

:::atom ana.contract.implicit-function | The implicit function theorem
Let $m, n \ge 1$, let $U$ be open in $\mathbb R^m \times \mathbb R^n$, and let $F$ be a continuously differentiable map from $U$ to $\mathbb R^n$. Let $F(a, b) = 0$, and let $D_yF(a, b)$ have an inverse. Then there are open balls $P$ around $a$ and $Q$ around $b$ such that for every $x$ in $P$ there is exactly one $y = g(x)$ in $Q$ with $F(x, y) = 0$. The map $g$ is continuously differentiable, and

$$Dg(x) = -(D_yF)^{-1}\, D_xF ,$$

with both parts of the derivative taken at $(x, g(x))$.
:::

The formula comes from the chain rule, applied to $F(x, g(x)) = 0$. Now this is allowed, since we know that $g$ is differentiable. Notice the two balls. For $x$ in $P$ there may be more solutions, but not in $Q$.

:::note
*Is it a new theorem?* Take $F(x, y) = f(y) - x$. Then $F(x, y) = 0$ says $f(y) = x$, and $D_yF = Df(y)$. So we get back the theorem on inverses. Each of the two follows from the other in a few lines.
:::

## Roots that move

An equation that everybody has solved is $t^3 - 7t + 6 = 0$. Its roots are $1$, $2$ and $-3$. But the $6$ was measured, and perhaps it should be $6.1$. For the new equation there are no such nice numbers. Where are the roots now?

:::pause
Take $F(c, t) = t^3 - 7t + c$ and solve for $t$ near each of the three roots. With which speed does each root move, if $c$ grows? What must the three speeds add up to?
+++
$F_c = 1$ and $F_t = 3t^2 - 7$. At the roots $1$, $2$ and $-3$ this is $-4$, $5$ and $20$. None of them is $0$, so each root is a differentiable function of $c$ near $c = 6$, with the speed $-\frac{F_c}{F_t}$, that is, $\frac14$, $-\frac15$ and $-\frac1{20}$.

There is no $t^2$ in the equation, so the three roots have the sum $0$ for every $c$ near $6$. So the speeds must add up to $0$, and they do.
:::

For $c = 6.1$ this gives about $1.025$, $1.98$ and $-3.005$. To four decimal places the roots are $1.0255$, $1.9795$ and $-3.0050$. In general let the coefficients be real, and let $r$ be a simple *real* root of

$$P(t) = t^n + c_{n-1}t^{n-1} + \dots + c_1t + c_0 ,$$

which means $P(r) = 0$ and $P'(r) \ne 0$. Then $r$ is a differentiable function of the coefficients, near the given ones, and it moves with $c_k$ at the speed $-\frac{r^k}{P'(r)}$. So one can see beforehand which roots are sensitive to $c_k$: those for which $\frac{|r|^k}{|P'(r)|}$ is large. For the last coefficient, $k = 0$, these are the simple roots at which $P$ is nearly flat. For the others the size of the root counts as well: a root $0$ does not notice a change of $c_1$ at all.

What happens if $c$ grows further? The roots $1$ and $2$ [move towards each other][^roots]. They meet where $F_t = 3t^2 - 7$ is $0$, at $t = \sqrt{\frac73}$, about $1.53$. This happens for $c = 7t - t^3 = \frac{14}3\sqrt{\frac73}$, about $7.13$. After that there is only one real root. (The function $7t - t^3$ goes strictly up from $-t_0$ to $t_0 = \sqrt{\frac73}$ and strictly down after it. So for each $c$ from $6$ up to its value at $t_0$ there is exactly one root on each side of $t_0$, and both come to $t_0$. The third root lies left of $-t_0$.)

[^roots]: ![roots]
  The real roots $t$ of $t^3 - 7t + c$ for each $c$. Where the curve turns back, two roots meet.

:::pause
Shortly before the two roots meet, $c$ is by $\varepsilon$ less than its value at the meeting. How far are the two roots apart, about? Where have you seen this before?
+++
Let $t_0 = \sqrt{\frac73}$ and $t = t_0 + u$. Since $c = 7t - t^3$ has the slope $0$ at $t_0$, we get $\varepsilon = 3t_0u^2 + u^3$. For small $u$, positive or negative, the last term is negligible, so $u \approx \pm\sqrt{\frac\varepsilon{3t_0}}$. The distance is about $2\sqrt{\frac\varepsilon{3t_0}}$.

It is the stretched arm again. Two positions of the elbow meet, and to bring the hand a little nearer to the shoulder needs a turn like the root of this distance. After the meeting there is no solution near $t_0$, as there is none for a place beyond the reach of the arm. (The third root goes on.)
:::

So the two pictures of this page are one. The curve of the roots is smooth everywhere. It is even the graph of a function, if one solves for $c$. But at the turning point one cannot solve for $t$.

::live ana-contract/roots-move

::drills roots

## From memory

:::recall guess
A contour line of a height with continuous partial derivatives can cross itself only where the ground is level.
:::

:::note
*Two proofs for one theorem.* In the plane: signs above and below. In general: remember the parameters, and invert. Which of the two shows more easily that there is only one solution? Which survives when the unknown is a point of the plane?
:::

:::write whole-proof proof | From inverses to implicit functions
Let $F$ be a continuously differentiable map from an open set of $\mathbb R^m \times \mathbb R^n$ to $\mathbb R^n$ with $F(a, b) = 0$, and let $D_yF(a, b)$ have an inverse. Use the inverse function theorem to show that there are an open ball $P$ around $a$ and a continuously differentiable map $g$ from $P$ to $\mathbb R^n$ with $g(a) = b$ and $F(x, g(x)) = 0$ for all $x$ in $P$.
+++ hint
Which map remembers $x$?
+++
Let $\Phi(x, y) = (x, F(x, y))$. It is continuously differentiable, and its derivative at $(a, b)$ takes $(s, t)$ to $(s, D_xF\,s + D_yF\,t)$. The map $(s, u) \mapsto (s, D_yF^{-1}(u - D_xF\,s))$ undoes it. By the inverse function theorem there are open sets $W$ around $(a, b)$ and $V$ around $\Phi(a, b) = (a, 0)$ and a continuously differentiable inverse $\Psi$ from $V$ to $W$.

As $V$ is open, there is an open ball $P$ around $a$ with $(x, 0)$ in $V$ for all $x$ in $P$. For these $x$ write $\Psi(x, 0) = (x', g(x))$. Then $(x, 0) = \Phi(x', g(x)) = (x', F(x', g(x)))$. So $x' = x$ and $F(x, g(x)) = 0$. The map $g$ is a part of $\Psi$, so it is continuously differentiable, and $\Psi(a, 0) = (a, b)$ gives $g(a) = b$.

This is the existence. That there is a fixed ball $Q$ around $b$ in which $g(x)$ is the *only* solution, for each $x$ in a smaller $P$, follows from the same map: $\Phi$ takes no value twice in $W$. Take $Q$ so small that all $(x, y)$ with $y$ in $Q$ and $x$ close to $a$ lie in $W$, and then $P$ so small that $g(x)$ stays in $Q$. [The whole proof](/atom/ana.contract.implicit-function).
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask always: near which solution, and solved for what?
- Let the equations be continuously differentiable. If at a known solution the derivative in the unknowns has an inverse, they are differentiable functions of all the rest, nearby. One finds their derivative by differentiating the equation.
- With one unknown one sees the solution between a negative and a positive side. With several, one adds the parameters to the values and inverts.
- The condition is enough, not necessary.
- Where it fails, look for solutions that meet. Contour lines of a function with continuous partial derivatives cross only at level places, and a simple real root does not suddenly disappear.
:::

## Problems

:::write minus-one proof | Three fractions that do not cancel
Let $F(x, y, z)$ be continuously differentiable, let $F = 0$ at a point, and let none of the three partial derivatives be $0$ there. So near this point each of the unknowns is a function of the other two. Let $\frac{\partial x}{\partial y}$ be the partial derivative of the first of these functions, with $z$ fixed, and so on. Show that at this point
$$\frac{\partial x}{\partial y}\cdot\frac{\partial y}{\partial z}\cdot\frac{\partial z}{\partial x} = -1 .$$
Test it with $xy = z$.
+++ hint
Find each of the three from the partial derivatives of $F$.
+++
With $z$ fixed we solve $F = 0$ for $x$ and get $\frac{\partial x}{\partial y} = -\frac{F_y}{F_x}$. In the same way $\frac{\partial y}{\partial z} = -\frac{F_z}{F_y}$ and $\frac{\partial z}{\partial x} = -\frac{F_x}{F_z}$. In the product everything cancels except three minus signs.

For $xy = z$ we have $x = \frac zy$, $y = \frac zx$ and $z = xy$. So the three are $-\frac z{y^2}$, $\frac1x$ and $y$, with the product $-\frac z{xy} = -1$.

If one treats the three as fractions and cancels, one gets $1$. It is wrong, because in each of them something else is held fixed.
:::

:::write eigenvalues proof | Eigenvalues that move
For real numbers $s$ and $t$ let $M(s, t) = \begin{pmatrix}s & t\\ t & -s\end{pmatrix}$.

1. Let $A$ be a real square matrix, and let $\lambda$ be a *real* simple root of its characteristic polynomial. Show that near $\lambda$ there is an eigenvalue that is a differentiable function of the entries of the matrix, near those of $A$.
2. Find the eigenvalues of $M(s, t)$. Is there a function $\lambda(s, t)$ near $(0, 0)$ that is an eigenvalue of $M(s, t)$ for all $(s, t)$ and is differentiable at $(0, 0)$?
3. Why does this not contradict the first part?
+++ hint
For the second part look at the line $t = 0$ first, and then at what happens on a circle around $(0, 0)$.
+++
1. The coefficients of $P(t) = \det(t - A)$ are polynomials in the entries. So $F(A, t) = \det(t - A)$ is continuously differentiable, and its partial derivative in $t$ is $P'(\lambda) \ne 0$. The theorem gives $\lambda$ as a differentiable function of the entries. (For a simple root that is not real, take its real and its imaginary part as two unknowns. The derivative in them is the multiplication by $P'(\lambda)$, with the determinant $|P'(\lambda)|^2 > 0$.)
2. $\det(\lambda - M) = \lambda^2 - s^2 - t^2$, so the eigenvalues are $\pm\sqrt{s^2 + t^2}$. Suppose that $\lambda$ is differentiable at $(0, 0)$, where it is $0$. Then $\lambda(s, t) = ps + qt + \rho$ with an error $\rho$ that is small in comparison with $r = \sqrt{s^2 + t^2}$. There is a direction in which $ps + qt = 0$, and along it $|\lambda| = r$ would have to be small in comparison with $r$. So there is no such function.
3. At $(0, 0)$ the characteristic polynomial is $\lambda^2$, and $0$ is a double root.
:::

The next page looks for [the best point on a line or a surface](/read/dev.ana.contract.lagrange.price-of-a-fence) that is given in this way. It is found by asking where our condition fails, for the equations and the quantity in question taken together.
