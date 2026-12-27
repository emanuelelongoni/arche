---
id: dev.geo.manifolds.regular-value.four-bars
title: What are charts for?
status: draft
commission: the reading "what-charts-for" of the inquiry "manifolds" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.geo.manifolds.regular-value.four-bars/checks/
mathematics: dev.geo.manifolds.regular-value.four-bars/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Four bars are joined by hinges to a quadrilateral, and one of them is screwed to the table. Such [a mechanism][^bars] moves the wiper of a windscreen. A motor turns a short arm, the crank, and a second arm goes to and fro.

[^bars]: ![bars]
  The crank with the length $a$, the coupler $b$, the second arm $c$ and the frame $d$.

:::write guess line
Think of all positions that the four bars can take. They form a curve, one feels. Which curve? Can it have ends? Can it consist of several pieces, or cross itself?
:::

One would like to name a position by a number, for example by the angle of the crank. We shall see that this fails at some positions, and that this does no harm.

## Two angles and one equation

Let the crank have the length $a$ and turn about the point $A = (0, 0)$, and let the second arm have the length $c$ and turn about $D = (d, 0)$. If their angles are $\alpha$ and $\beta$, their free ends are
$$\begin{aligned} P &= (a \cos \alpha, \, a \sin \alpha), \\ Q &= (d + c \cos \beta, \, c \sin \beta). \end{aligned}$$
The coupler joins $P$ and $Q$ and has the length $b$. So a position is a pair of angles with
$$G(\alpha, \beta) = |P - Q|^2 = b^2.$$

A pair of angles, each up to full turns, is a point of a torus. On it the equation picks out the positions. There are two unknowns and one equation, so one expects a curve.

Take the lengths $a = 3$, $b = 3$, $c = 4$, $d = 5$, and turn the crank. At some moment [it stops][^stop]. The coupler and the second arm lie on one line then, and the crank cannot go further, because $P$ would be too far from $D$. It has to turn back, while the second arm may go on. Shortly before and shortly after this moment the crank has the same angle, but the positions are different. *Here the angle of the crank does not name the position.*

[^stop]: ![stop]
  The coupler and the second arm are stretched to $3 + 4 = 7$. The crank cannot turn further to the left.

::live geo-manifolds/four-bar

## Where an angle works

When can one use the angle $\alpha$ as a coordinate? Near a given position one must be able to solve the equation for $\beta$, with a smooth solution $\beta = h(\alpha)$. The [implicit function theorem][^implicit] says that this is possible if $\frac{\partial G}{\partial \beta}$ is not $0$ there.

[^implicit]: *Recall.* If $G(\alpha_0, \beta_0) = s$ and $\frac{\partial G}{\partial \beta} \ne 0$ at this point, then near it the solutions of $G = s$ are the graph of a smooth function $\beta = h(\alpha)$. [The implicit function theorem](/atom/ana.contract.implicit-function)

This derivative has a meaning that one can see. If only $\beta$ changes, $Q$ moves at right angles to the second arm. The distance from $P$ to $Q$ does not change in the first moment exactly if the coupler is at right angles to this motion, that is, if the coupler lies on the line of the second arm. So
$$\begin{aligned} \tfrac{\partial G}{\partial \beta} = 0: &\ \ \text{coupler and arm in line}, \\ \tfrac{\partial G}{\partial \alpha} = 0: &\ \ \text{coupler and crank in line}. \end{aligned}$$

The first are the positions at which the crank turns back. There one takes the other angle, and solves for $\alpha$ instead.

:::pause
Both angles fail only if both derivatives are $0$. What do the bars look like then, and what does this say about their lengths?
+++
The crank, the coupler and the second arm have the same direction. The path from $A$ over $P$ and $Q$ to $D$ stays on one line, so the frame lies on it, too. Running along this line one goes $a$, $b$, $c$ to the right or to the left and arrives at the distance $d$. So for a choice of signs
$$\pm a \pm b \pm c = d.$$
Conversely, if this holds for a choice of signs, the bars can be put on one line in this way.
:::

For $3, 3, 4, 5$ this cannot be, since the sum of the four numbers is odd. So for these bars *near each position one of the two angles is a coordinate*. Where both are, one passes from one to the other by the functions $\beta = h(\alpha)$ and $\alpha = k(\beta)$, and both are smooth.

## Charts

This is all one needs. If one wants to know how fast something changes along the curve, one calculates with $\alpha$ or with $\beta$, whichever is at hand. By the chain rule the results fit together. *Whether a function on the curve is smooth does not depend on the chosen coordinate*, because the change between the coordinates is smooth in both directions.

A space in which each point has a neighbourhood that is described by $m$ numbers, in such a way that between any two of these descriptions the change is smooth, is called a [*manifold*][^manifold] of dimension $m$, and the descriptions are its *charts*. A sphere is one, with two coordinates near each point and no pair of coordinates that works for the whole.

[^manifold]: Two more conditions exclude strange spaces: two different points have disjoint neighbourhoods, and the topology has a countable base. For subsets of $\mathbb{R}^k$ both hold by themselves.

The argument with the bars works for every system of equations. Call $y$ a *regular value* of a smooth map $f$ if the derivative $Df(p)$ is surjective at each $p$ with $f(p) = y$.

:::atom geo.manifolds.regular-value | Equations that define a manifold
Let $M$ and $N$ be manifolds of dimensions $m$ and $n$, let $f$ be a smooth map from $M$ to $N$, and let $y$ be a regular value of $f$. If the set $L$ of all $p$ with $f(p) = y$ is not empty, it is a manifold of dimension $m - n$, closed in $M$.

The velocities at $p$ of curves in $L$ are the vectors $v$ with $Df(p) v = 0$.
:::

For the proof one can calculate in charts, so let $f$ go from an open set in $\mathbb{R}^m$ to $\mathbb{R}^n$. Let $p$ be a solution. The matrix $Df(p)$ has $n$ rows and is surjective, so it has $n$ columns that are linearly independent. By the implicit function theorem one can solve $f = y$ near $p$ for the $n$ unknowns that belong to these columns. They are smooth functions of the $m - n$ others. *So these others are the coordinates of a chart.* Between two such charts one passes by first calculating all $m$ unknowns and then choosing others among them, and this is smooth.

A curve in $L$ satisfies $f = y$ all the time, so its velocity $v$ satisfies $Df(p) v = 0$. These $v$ form a space of dimension $m - n$, and the velocities do so as well. So there are no others. $\blacksquare$

One needs to know [nothing but the equations][^equations]. For example, take the matrices $A$ with $n$ rows and $n$ columns and $A^T A = 1$. They describe the linear maps of $\mathbb{R}^n$ that keep all lengths. The map $f(A) = A^T A$ goes to the symmetric matrices, and at a solution $A$ its derivative is $H \mapsto A^T H + H^T A$. This is surjective, for the symmetric matrix $S$ comes from $H = \frac 12 A S$. So these matrices form a manifold of the dimension
$$n^2 - \frac{n(n + 1)}2 = \frac{n(n - 1)}2,$$
which is $3$ for the rotations of space.

[^equations]: If $y$ is not a regular value, the theorem says nothing. The solutions of $x^2 = 0$ in the plane form a line, although the derivative of $x^2$ is $0$ at each of them.

::drills charts

## Which curve is it?

Back to the bars. Which curve do the positions form? Let us walk along it. A good number to watch is the length $s$ of [the diagonal][^diagonal] from $P$ to $D$.

[^diagonal]: ![diagonal]
  The diagonal $s$ divides the mechanism into two triangles.

The triangle with the sides $a$, $d$, $s$ exists exactly if $|a - d| \le s \le a + d$. The triangle with the sides $b$, $c$, $s$ exists exactly if $|b - c| \le s \le b + c$. So $s$ runs through the common part of two intervals,
$$\bigl[\, |a - d|, \, a + d \,\bigr] \quad \text{and} \quad \bigl[\, |b - c|, \, b + c \,\bigr].$$
We suppose that no sum $\pm a \pm b \pm c \pm d$ is $0$. Then the four ends of these intervals are different.

If $s$ lies in the inside of both intervals, there are *four* positions. The first triangle can lie above or below the frame, and the second one on one or the other side of the diagonal. Now let $s$ grow until it comes to an end of the common part. This is an end of only one of the intervals. There the triangle that belongs to it becomes flat, and its two positions become one. The other triangle remains as it is. So at each end the four branches are [joined in pairs][^sheets].

[^sheets]: ![sheets]
  Four branches over the interval of $s$. On the left different triangles become flat at the two ends, on the right the same one.

- *If the intervals overlap only partly*, the ends of the common part belong to different intervals. At one end the first triangle turns over, at the other end the second one. One runs through all four branches before one comes back. The positions form one circle.
- *If one interval lies inside the other*, both ends belong to the same triangle. The other triangle never turns over. The positions form two circles.
- *If the intervals have no common point*, there is no position.

For the bars $3, 3, 4, 5$ the intervals are $[2, 8]$ and $[1, 7]$, so there is one circle. For a wiper with $2, 5, 4, 5$ they are $[3, 7]$ and $[1, 9]$, and there are two circles. Nobody can move the mechanism from a position on one of them to a position on the other. One has to take it apart and put it together again.

:::pause
At which lengths can the crank turn all the way round?
+++
The crank can have the angle $\alpha$ exactly if the point $P$ that belongs to it has a distance $s$ from $D$ that lies in the second interval. If the crank turns all the way round, $s$ runs through the whole first interval. So this is possible exactly if the first interval is contained in the second one. This is what the motor of a wiper needs.
:::

## Without counting

That the pieces are circles was clear before the count. The set of the positions is closed in the torus, so it is compact. And in dimension one there is no choice.

:::atom geo.manifolds.one-manifolds | The connected curves
A connected manifold of dimension $1$ that is not empty is diffeomorphic to a circle if it is compact, and to the line $\mathbb{R}$ if it is not.
:::

The idea of the proof is to walk. Measure lengths on the curve and go from one point in one direction with speed $1$, as far as possible. The start and the direction determine the whole walk. So either no point is reached twice, and the curve is a line. Or one comes back to a point, then with the same direction as before, and from there on everything is repeated. The curve is a circle.

So a compact manifold of dimension one consists of finitely many circles. *It has no ends and no crossings.* If one also admits ends, there is one more connected compact curve, the closed interval, and it [has two ends][^ends].

[^ends]: So the number of ends of a compact curve is always even. That is another reason why the layers of a crumpled cloth come and go in pairs. [How often is a point covered?](/read/dev.top.degree.degree.needle-through-the-cloth)

And if a sum with signs is $0$? Take the parallelogram, with $a = c$ and $b = d$, and $a \ne b$. With $u = \frac{\alpha + \beta}2$ and $w = \frac{\beta - \alpha}2$ the equation becomes
$$\sin w \cdot \bigl( a \sin w - d \sin u \bigr) = 0.$$
The first factor is $0$ if $\alpha = \beta$. Then the bars form a parallelogram. The second factor belongs to positions in which two bars cross each other. Each factor gives a circle, and the two circles [meet at two points][^cross]. They are the positions with all bars on one line. *There the mechanism can choose how to go on*, and no single number describes all positions nearby.

[^cross]: ![cross]
  The positions for $a = c = 3$, $b = d = 5$, with $\alpha$ to the right and $\beta$ up. Opposite sides of the square belong together.

::drills circles

:::recall guess
If the bars cannot lie on one line, the positions form one circle or two, or there are none. There are no ends. A crossing is possible only at a position with all bars on one line.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One coordinate for everything is often impossible. Charts are coordinates near each point, with smooth changes between them.
- If the derivative is surjective at all solutions, one can solve for some of the unknowns, and the others form a chart. The dimension is the number of unknowns minus the number of equations.
- A compact manifold of dimension one consists of finitely many circles, whatever the equations are.
- The mechanism with four bars has one circle of positions or two, or none. Only if all bars can lie on one line can the curve cross itself.
:::

:::write whole-proof proof | The positions form a manifold
Let $a, b, c, d > 0$, and suppose that no sum $\pm a \pm b \pm c \pm d$ is $0$. Show that the set of all pairs of angles $(\alpha, \beta)$ with $|P - Q| = b$ is empty or a compact manifold of dimension $1$.
+++ hint
At which positions are both partial derivatives of $G = |P - Q|^2$ zero?
+++
Let $G(\alpha, \beta) = |P - Q|^2$. This is a smooth function on the torus, which has the dimension $2$. We show that $b^2$ is a regular value.

Let $e = (\cos \alpha, \sin \alpha)$ and $e' = (- \sin \alpha, \cos \alpha)$, and in the same way $f$ and $f'$ for $\beta$. Then $P = a e$ and $Q = (d, 0) + c f$, so
$$\begin{aligned} \tfrac{\partial G}{\partial \alpha} &= 2a \, (P - Q) \cdot e', \\ \tfrac{\partial G}{\partial \beta} &= - 2c \, (P - Q) \cdot f'. \end{aligned}$$

Let $G(\alpha, \beta) = b^2$, and suppose that both are $0$. As $P - Q$ is at right angles to $e'$ and has the length $b$, it is $b e$ or $-b e$. In the same way it is $b f$ or $-b f$. So $f = e$ or $f = -e$. From $P - Q = a e - (d, 0) - c f$ we get
$$(d, 0) = a e - c f - (P - Q),$$
and this is a multiple of $e$ by a number $\pm a \pm c \pm b$. Comparing lengths, $d = |\pm a \pm c \pm b|$. Hence a sum of $a, b, c, d$ with signs is $0$, against the assumption.

So at each solution one of the derivatives is not $0$, and the linear map $DG$ to $\mathbb{R}$ is surjective. By the theorem on regular values the set of the solutions is empty or a manifold of dimension $2 - 1 = 1$. It is closed in the torus, because $G$ is continuous. The torus is compact, so the set is compact.
:::

## Problems

:::write grashof proof | The rule of the engineers
Let no sum $\pm a \pm b \pm c \pm d$ be $0$, and let there be positions. Show that they form two circles exactly if the shortest and the longest bar together are shorter than the two others together.
+++ hint
Let $\ell$ be the longest bar and $x$ the bar that forms a pair with it, $\{a, d\}$ or $\{b, c\}$. Let $y \ge z$ be the other pair. When does one of the intervals $[\ell - x, \ell + x]$ and $[y - z, y + z]$ lie inside the other?
+++
With the notation of the hint there are two circles exactly if one of the two intervals lies inside the other. Since no sum with signs is $0$, their ends are different numbers. So there are two circles exactly if one of these cases holds:

- $\ell - x > y - z$ and $\ell + x < y + z$,
- $\ell - x < y - z$ and $\ell + x > y + z$.

*The shortest bar is* $x$. Then $\ell - x \ge y - z$, because $\ell \ge y$ and $x \le z$, and equality is excluded. So only the first case is possible, and it holds exactly if $\ell + x < y + z$. This is the rule.

*The shortest bar is* $z$. Then $\ell + x \ge y + z$, because $\ell \ge y$ and $x \ge z$, and equality is excluded. So only the second case is possible, and it holds exactly if $\ell - x < y - z$, that is, $\ell + z < x + y$. This is the rule again.

One of $x$ and $z$ is a shortest bar, because $y \ge z$ and $\ell$ is longest. If two bars are equally long, each choice gives a correct argument.
:::

:::write determinant proof | Matrices with the determinant one
Let $n \ge 2$. Show that the real matrices with $n$ rows and $n$ columns and the determinant $1$ form a manifold, and find its dimension. Is it compact? Which matrices $H$ are velocities at the matrix $1$?
+++ hint
You need only one direction in which the derivative of the determinant is not $0$. What is $\det(tA)$?
+++
Let $\det A = 1$. In the direction of $A$ itself we have $\det(A + tA) = (1 + t)^n$, and the derivative at $t = 0$ is $n \ne 0$. So the derivative of $\det$ at $A$ is a linear map to $\mathbb{R}$ that is not $0$. Hence it is surjective, and $1$ is a regular value of the smooth function $\det$. The solutions form a manifold of dimension $n^2 - 1$. It is not empty, since it contains the matrix $1$.

It is not compact, because it is not bounded. For $r > 0$ the diagonal matrix with the entries $r, \frac 1r, 1, \dots, 1$ has the determinant $1$.

The velocities at $1$ are the $H$ in the kernel of the derivative. If one multiplies out $\det(1 + tH)$, the terms with only one factor $t$ come from the diagonal, and they give $t (h_{11} + \dots + h_{nn})$. So the velocities are the matrices whose diagonal has the sum $0$.
:::
