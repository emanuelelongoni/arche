---
id: dev.ana.linearise.partials.fog-on-the-mountain
title: Is it enough to know how a map changes along the axes?
status: draft
commission: the reading "enough-to-check-axes" of the inquiry "best-linear" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.linearise.partials.fog-on-the-mountain/checks/
mathematics: dev.ana.linearise.partials.fog-on-the-mountain/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You stand on a mountain in thick fog and want to put up a tent. You walk a few steps to the east, and back, and a few steps to the west. Everything is level. You walk to the north and to the south. Level again. So you put up the tent.

In the morning the fog is gone, and you see where you have slept. The height of the ground at the place $(x, y)$ was

$$f(x, y) = \frac{xy}{x^2 + y^2}, \qquad f(0, 0) = 0 ,$$

and the tent stood at $(0, 0)$.

:::write guess line
What does the ground look like around the tent? Go along the line $y = x$, and along $y = -x$. What have the two walks in the fog overlooked?
:::

## Two walks and a landscape

The walks have measured two slopes. For a map $f$ from an open part of the plane to a normed space let

$$\begin{aligned}\partial_xf(a, b) &= \lim_{t \to 0}\frac{f(a + t, b) - f(a, b)}t ,\\ \partial_yf(a, b) &= \lim_{t \to 0}\frac{f(a, b + t) - f(a, b)}t ,\end{aligned}$$

if these limits exist. They are called the *partial derivatives*. To find $\partial_xf$ one treats $y$ as a fixed number. Then only one variable is left.

:::aloud
$\partial_xf(a, b)$ | the partial derivative of f with respect to x, at a, b
$Df(a, b)(h, k)$ | D f at a, b, applied to h, k
:::

If $f$ [is differentiable][^derivative] at $(a, b)$, the two walks tell everything about the derivative. For the derivative is a linear map, and [a linear map is known by what it does to a basis][^basis]:

$$Df(a, b)(h, k) = h\,\partial_xf(a, b) + k\,\partial_yf(a, b) .$$

[^derivative]: There is a bounded linear map $Df(a, b)$ that gives the change of $f$ for small steps, with an error that is small in comparison with the step. (*Bounded* means $\|Ah\| \le C\,\|h\|$ for all $h$, with one number $C$. On the plane every linear map is bounded.) [What takes the place of the slope?](/read/dev.ana.linearise.derivative.step-that-vanished)

[^basis]: [What may a linear map do on a basis?](/read/dev.lin.bases.maps.any-values) If $f$ has $m$ numbers as its value, one writes the two partial derivatives as the two columns of a matrix.

But the walker does not know *whether* there is a derivative.

:::atom ana.linearise.false-partials | At least continuous?
Let $f$ be a function on the plane with numbers as values, and let both partial derivatives exist at every point of the plane. Then $f$ is continuous.
:::

:::pause
Test the claim on the place of the tent. How high is the ground along the ray in the direction $(\cos\varphi, \sin\varphi)$?
+++
At the distance $r$ the height is $\frac{r\cos\varphi \cdot r\sin\varphi}{r^2} = \cos\varphi\sin\varphi = \frac12\sin 2\varphi$. It does not depend on $r$. So on [each ray][^rays] the height is constant. Along the axes it is $0$. Along $y = x$ it is $\frac12$, and along $y = -x$ it is $-\frac12$, right up to the tent.

So $f$ is not continuous at $(0, 0)$. Yet both partial derivatives exist everywhere: at $(0, 0)$ they are $0$, and elsewhere $f$ is a quotient of polynomials whose denominator is not $0$. The claim is false.
:::

[^rays]: ![rays]
  Seen from above, in green the rays above the height $0$, in red those below. On each ray the ground has one height. All heights between $-\frac12$ and $\frac12$ meet at the tent.

A function that is differentiable must be continuous. So here there is no derivative. We have met [a worse case][^wall], where the slopes along *all* lines did not help. Here it is only that two lines are very few.

[^wall]: The function that is $1$ at the points $(x, x^2)$ with $x \ne 0$, and $0$ everywhere else. Every straight walk through $(0, 0)$ is level near this point, and still the function is not continuous there. [What takes the place of the slope?](/read/dev.ana.linearise.derivative.step-that-vanished)

::drills axes

## Along the edges

What should the walker have asked? Let the tent stand at $(a, b)$, on any ground. Suppose that the walker wants to reach a point near the tent, $h$ to the east and $k$ to the north. They can go there [along two edges][^edges]: first to the east, and then to the north.

[^edges]: ![edges]
  From $(a, b)$ to $(a + h, b + k)$ along two edges.

:::pause
For the first edge the walker has the slope to the east, measured at the tent. Which slope do they need for the second edge? Has it been measured?
+++
The slope to the north at the points $(a + h, y)$ with $y$ between $b$ and $b + k$. It has not been measured. The walk to the north began at the tent, and not $h$ to the east of it.
:::

So it would help to know that $\partial_yf$ is, at the points near $(a, b)$, nearly what it is at $(a, b)$. This is continuity, but not that of $f$.

:::write edges proof | Two edges, two errors
Let $f$ be a map from an open part $U$ of the plane to a normed space. Suppose that both partial derivatives exist at every point of $U$, and that they are continuous at $(a, b)$. Write $p = \partial_xf(a, b)$ and $q = \partial_yf(a, b)$. We want to show that $f$ is differentiable at $(a, b)$.

1. If there is a derivative, which linear map is it, and why?
2. Let $\varepsilon > 0$. Show for all small $h$ and $k$ that $\|f(a + h, b + k) - f(a + h, b) - kq\| \le \varepsilon\,|k|$.
3. Do the same for the first edge, and conclude.
+++ hint
Look at $u(s) = f(a + h, b + s) - sq$ for $s$ between $0$ and $k$. How large can its velocity be? A bound for the speed bounds the way.
+++
1. $(h, k) \mapsto hp + kq$. For a derivative takes $(1, 0)$ to $p$ and $(0, 1)$ to $q$, and it is linear.
2. As $U$ is open, both edges lie in $U$ if $h$ and $k$ are small enough. The velocity of $u$ is $\partial_yf(a + h, b + s) - q$. As $\partial_yf$ is continuous at $(a, b)$, this has a length of at most $\varepsilon$, if $h$ and $k$ are small enough. So $u(k)$ and $u(0)$ [have at most the distance][^way] $\varepsilon\,|k|$, and this is the claim.
3. In the same way $\|f(a + h, b) - f(a, b) - hp\| \le \varepsilon\,|h|$. Add the two edges: the error for $f(a + h, b + k) - f(a, b)$ is at most $\varepsilon\,(|h| + |k|)$, and this is at most $2\varepsilon$ times the length of the step $(h, k)$. As $\varepsilon$ may be as small as we like, it is small in comparison with the step.
:::

[^way]: [How far apart can two maps with the same derivative be?](/read/dev.ana.linearise.antiderivatives.two-altimeters)

In space the way has three edges, and in $\mathbb R^n$ it has $n$. The proof is the same. We write $a = (a_1, \dots, a_n)$ for a point, $h = (h_1, \dots, h_n)$ for a step, and $\partial_if$ for the slope in the direction of the axis number $i$.

:::atom ana.linearise.partials | The test by partial derivatives
Let $U$ be an open part of $\mathbb R^n$, and let $f$ be a map from $U$ to a real normed space.

- If all partial derivatives exist on $U$ and are continuous at the point $a$, then $f$ is differentiable at $a$, and $Df(a)h = h_1\,\partial_1f(a) + \dots + h_n\,\partial_nf(a)$.
- The derivative $Df(x)$ exists for every $x$ in $U$ and depends continuously on $x$ if and only if all partial derivatives exist on $U$ and are continuous on $U$.
:::

Why the second point? The partial derivatives are the values of $Df(x)$ on the basis. If $Df(x)$ changes little, so do they. And if they change little, [so does the linear map][^norm]. That $Df(x)$ exists is the first point.

[^norm]: $\partial_if(x) = Df(x)e_i$ for the vector $e_i$ of the basis. If $|h_i| \le \|h\|$ for all $i$, as for the usual length, then $\|Df(x) - Df(y)\| \le \sum_i\|\partial_if(x) - \partial_if(y)\|$.

This is what makes calculations easy. A formula made of polynomials, $\sin$, $\cos$, $e^x$ and quotients with a denominator that is not $0$ has partial derivatives that are formulas of the same kind. They are continuous. So there is a derivative, and one never has to estimate an error.

:::pause
The tent stood at a place where both partial derivatives exist, and they exist at all other places. Which assumption of the theorem is not satisfied? Calculate $\partial_xf$ at the points $(0, y)$ with $y \ne 0$.
+++
$\frac{f(t, y) - f(0, y)}t = \frac{y}{t^2 + y^2} \to \frac1y$. So $\partial_xf(0, y) = \frac1y$, and this becomes as large as one likes near the tent, while $\partial_xf(0, 0) = 0$. So $\partial_xf$ is not continuous there, and by symmetry $\partial_yf$ is not, either. Just to the north of the tent a walk to the east would have been steep, and the nearer to the tent, the steeper.
:::

The test is enough, but [it is not necessary][^sine]. If the partial derivatives exist at the point, but the test fails, it decides nothing, and one may have to go back to the definition.

::live ana-linearise/fog

[^sine]: Already on the line: $x^2\sin\frac1x$, with the value $0$ at $0$, has the slope $0$ at $0$ and the slope $2x\sin\frac1x - \cos\frac1x$ at every $x \ne 0$. This has no limit for $x \to 0$.

::drills edges

:::note
*One thing at a time.* To compare two states that differ in several respects, change one respect after the other, and add up. So one compares the powers $A^m$ and $B^m$ of two square matrices of the same size by exchanging one factor at a time, and [two bases](/read/dev.lin.dimension.size.changing-places) by exchanging one vector at a time.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $f$ is differentiable at $a$, the partial derivatives at $a$ determine $Df(a)$.
- That the partial derivatives exist, even at every point, does not make $f$ continuous.
- If they exist near a point $a$ and are continuous at $a$, then $f$ is differentiable at $a$. One goes to the neighbour point along the edges of a box.
- The test is enough, but it is not necessary.
:::

## Problems

:::write last-edge proof | How much may one forget?
Let $f$ be a map from an open part $U$ of the plane to a normed space, and let $(a, b)$ be a point of $U$.

1. Read the proof with the two edges again. Suppose that $\partial_yf$ exists at every point of $U$ and is continuous at $(a, b)$, but of $\partial_xf$ you know only that it exists *at the point* $(a, b)$. Show that $f$ is still differentiable at $(a, b)$.
2. What would the same argument give in $\mathbb R^n$?
3. Can one do without the continuity of $\partial_yf$, too?
+++ hint
What does "$\partial_xf(a, b)$ exists" say about $f(a + h, b) - f(a, b)$?
+++
1. The second edge needs only $\partial_yf$. For the first edge the existence of $p = \partial_xf(a, b)$ says that $f(a + h, b) - f(a, b) - hp$ is small in comparison with $h$. So both errors are small in comparison with the step, and we add them as before.
2. It is enough that all partial derivatives except one exist near a point and are continuous there, and that the remaining one exists at the point. The way begins with the edge that belongs to it.
3. No. For the ground under the tent both partial derivatives exist everywhere, and the function is not even continuous.
:::

:::write cones proof | Linear on every line through $0$
Let $V$ and $W$ be real normed spaces, and let $f : V \to W$ satisfy $f(tx) = t\,f(x)$ for all $x$ in $V$ and all real numbers $t$.

1. Show that $f$ has at $0$ a slope in every direction $v$, and find it.
2. Show: $f$ is differentiable at $0$ if and only if $f$ is linear and bounded.
3. Let $f(x, y) = \frac{x^3}{x^2 + y^2}$, with the value $0$ at $(0, 0)$. Find both partial derivatives at $(0, 0)$, and show that this function is continuous there, but not differentiable.
+++ hint
Which slope would a derivative have to give along $v$?
+++
1. $f(0) = 0$, with $t = 0$. So $\frac{f(tv) - f(0)}t = f(v)$ for all $t \ne 0$. The slope along $v$ is $f(v)$.
2. If $f$ is differentiable at $0$, then $Df(0)v$ is the slope along $v$, and this is $f(v)$. So $f = Df(0)$, and a derivative is by definition linear and bounded. Conversely a bounded linear map is its own derivative: the error is $0$.
3. We have $f(tx, ty) = t\,f(x, y)$, so the first two parts apply. The partial derivatives are $f(1, 0) = 1$ and $f(0, 1) = 0$. As $|f(x, y)| \le |x|$, the function is continuous at $(0, 0)$. But it is not linear: $f(1, 1) = \frac12$, and not $1 + 0$. So by part 2 it is not differentiable at $(0, 0)$.
:::
