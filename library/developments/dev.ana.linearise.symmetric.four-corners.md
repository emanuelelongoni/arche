---
id: dev.ana.linearise.symmetric.four-corners
title: Does it matter in which direction one differentiates first?
status: draft
commission: the reading "first-this-then-that" of the inquiry "best-linear" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.linearise.symmetric.four-corners/checks/
mathematics: dev.ana.linearise.symmetric.four-corners/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here are the prices of a small railway, in euros.

| | short trip | long trip |
|---|---|---|
| **child** | 2 | 5 |
| **adult** | 3 | 9 |

An adult pays more than a child: $1$ more on the short trip, and $4$ more on the long one. So on the long trip the surcharge for adults is higher by $3$.

Now read the table the other way. A long trip costs more than a short one: $3$ more for a child, and $6$ more for an adult. So for an adult the surcharge for the long trip is higher by $3$.

Both times $3$. Try it with other prices.

::live ana-linearise/prices

:::write guess line
Do the two ways always give the same? Now let the steps from child to adult and from short to long become smaller and smaller, and ask for slopes instead of surcharges. Will the two ways still give the same?
:::

## Four corners

Let $f$ be a map, and go from $a$ by two steps $h$ and $k$. How much does the change along $k$ change, if one first goes along $h$? It is

$$\bigl(f(a + h + k) - f(a + h)\bigr) - \bigl(f(a + k) - f(a)\bigr) .$$

Without brackets this is a sum over [four corners][^corners], two with plus and two with minus:

$$\Delta(h, k) = f(a + h + k) - f(a + h) - f(a + k) + f(a) .$$

[^corners]: ![corners]
  The same four numbers with the same signs. In red the sides along which one subtracts first: on the left the sides $h$, on the right the sides $k$.

:::aloud
$\Delta(h, k)$ | delta of h and k
$\partial_y\partial_xf$ | the partial derivative with respect to y of the partial derivative of f with respect to x
$D^2f(a)(h, k)$ | D two f at a, applied to h and k
:::

If $h$ and $k$ are exchanged, only the two middle terms change places. So for finite steps the order never matters.

Slopes are made from differences by a limit. For a function on the plane let $\partial_xf$ and $\partial_yf$ be [the slopes along the two axes][^partial]. They are functions again. The slope of $\partial_xf$ along the second axis is called $\partial_y\partial_xf$, and the slope of $\partial_yf$ along the first axis is $\partial_x\partial_yf$.

[^partial]: Treat the other variable as a fixed number. [Is it enough to know how a map changes along the axes?](/read/dev.ana.linearise.partials.fog-on-the-mountain)

:::atom ana.linearise.false-mixed | The order never matters?
Let $f$ be a function on the plane with numbers as values, with partial derivatives that are continuous everywhere. Let $\partial_x\partial_yf$ and $\partial_y\partial_xf$ exist at every point of the plane. Then they are equal at every point.
:::

:::pause
Test the claim at $(0, 0)$ with the function
$$f(x, y) = xy\,\frac{x^2 - y^2}{x^2 + y^2}, \qquad f(0, 0) = 0 .$$
Find first $\partial_xf(0, y)$ for each $y$, and $\partial_yf(x, 0)$ for each $x$.
+++
For $y \ne 0$ we have $\frac{f(t, y) - f(0, y)}t = y\,\frac{t^2 - y^2}{t^2 + y^2} \to -y$. For $y = 0$ the slope is $0$, and this is $-y$, too. So $\partial_xf(0, y) = -y$, and therefore $\partial_y\partial_xf(0, 0) = -1$.

In the same way $\partial_yf(x, 0) = x$, and therefore $\partial_x\partial_yf(0, 0) = 1$.

At the other points $f$ is a quotient of polynomials, so there all these slopes exist. One can check that $\partial_xf$ and $\partial_yf$ [are continuous][^six], also at $(0, 0)$. So the claim is false.
:::

[^six]: At a distance of $r$ from $(0, 0)$ both have at most the size $6r$. [The calculation](/atom/ana.linearise.false-mixed.witness)

Where did the equality get lost? Take the corner $a = (0, 0)$ and the steps $(h, 0)$ and $(0, k)$ with numbers $h \ne 0$ and $k \ne 0$. Three of the four corners have the value $0$. So

$$\frac{\Delta}{hk} = \frac{h^2 - k^2}{h^2 + k^2} .$$

For $\partial_y\partial_xf$ one lets $h$ go to $0$ first. This gives $-1$. For $\partial_x\partial_yf$ one lets $k$ go first, and this gives $1$. The four corners do not mind the order. But [two limits do][^syrup].

::live ana-linearise/order

[^syrup]: [Does it matter which limit is taken first?](/read/dev.ana.exchange.limits.syrup-and-water) There, too, a quotient of this kind gave one value in one order and another in the other.

::drills corners

## A derivative of the derivative

When does it not matter? What helped with two limits was [a common pace][^pace]. An assumption that speaks about all directions at once can give it.

[^pace]: One bound for the error that serves for all values of the other variable. [Does it matter which limit is taken first?](/read/dev.ana.exchange.limits.syrup-and-water)

Let $f$ be a map from an open part $U$ of a normed space $V$ to a normed space $W$, differentiable at every point. Then $Df$ takes each point $x$ to a bounded linear map $Df(x)$. The bounded linear maps from $V$ to $W$ are again [a normed space][^space]. So $Df$ is a map between normed spaces, and we can ask whether it is differentiable.

[^space]: *Bounded* means $\|Ah\| \le C\,\|h\|$ for all $h$, with one number $C \ge 0$. The least such $C$ is the norm of $A$. [What can one do in a space whose points are maps?](/read/dev.ana.operators.exponential.carousel)

If it is so at $a$, its derivative takes a step $h$ to a linear map, and this takes a step $k$ to a vector. We write

$$D^2f(a)(h, k)$$

for this vector: the rate at which the slope along $k$ changes, when one sets out along $h$. It is linear in $h$ and [in $k$][^parabola].

[^parabola]: For a function of one variable this is $f''(a)\,h\,k$. For $f(A) = A^2$ on square matrices $Df(A)K = AK + KA$, and so $D^2f(A)(H, K) = HK + KH$, at every $A$.

:::atom ana.linearise.symmetric | The second derivative is symmetric
Let $V$ and $W$ be real normed spaces, let $f$ be a map from an open part $U$ of $V$ to $W$, differentiable at every point of $U$. Let $Df$ be differentiable at the point $a$. Then for all $h$ and $k$ in $V$

$$D^2f(a)(h, k) = D^2f(a)(k, h) .$$

Moreover $\frac{\Delta(th, tk)}{t^2} \to D^2f(a)(h, k)$ for $t \to 0$. For $V = \mathbb R^n$ the symmetry says $\partial_i\partial_jf(a) = \partial_j\partial_if(a)$ for all $i$ and $j$.
:::

:::write corners proof | One sum, seen from two sides
Write $B(h, k)$ for $D^2f(a)(h, k)$. That $Df$ is differentiable at $a$ says: $Df(a + x)k = Df(a)k + B(x, k) + R(x)k$, where the linear map $R(x)$ has a norm of at most $\varepsilon\,\|x\|$ for all small $x$, however small $\varepsilon > 0$ was chosen. Fix $\varepsilon$, $h$ and $k$, and let $t \ne 0$ be a number so small that all points that occur lie in a ball around $a$ in $U$ on which this bound for $R$ holds.

1. Let $u(s) = f(a + th + stk) - f(a + stk)$ for $0 \le s \le 1$. What are $u(0)$, $u(1)$ and $u(1) - u(0)$?
2. Find the velocity $u'(s)$, and show that it is $t^2\,B(h, k)$ up to an error of at most $2\varepsilon t^2(\|h\| + \|k\|)\,\|k\|$.
3. Conclude that $\frac{\Delta(th, tk)}{t^2} \to B(h, k)$.
4. Why is $B$ symmetric?
+++ hint
For the second part apply the formula for $Df(a + x)$ to the step $tk$, once with $x = th + stk$ and once with $x = stk$. For the third part use the bound along a segment, with a constant velocity subtracted.
+++
1. $u(0) = f(a + th) - f(a)$ is the change along $th$ at one side, and $u(1)$ is the change along $th$ at the opposite side. The difference is $\Delta(th, tk)$.
2. $u'(s) = Df(a + th + stk)\,tk - Df(a + stk)\,tk$. Put in the formula. The terms $Df(a)\,tk$ cancel, and $B(th + stk, tk) - B(stk, tk) = B(th, tk) = t^2\,B(h, k)$. There remain $R(th + stk)\,tk$ and $R(stk)\,tk$. Each has at most the length $\varepsilon\,|t|\,(\|h\| + \|k\|) \cdot |t|\,\|k\|$.
3. The velocity differs from the constant $t^2\,B(h, k)$ by at most the bound of part 2. [So $u(1) - u(0)$][^way] differs from $t^2\,B(h, k)$ by at most the same bound. Divide by $t^2$: the quotient differs from $B(h, k)$ by at most $2\varepsilon\,(\|h\| + \|k\|)\,\|k\|$. This is as small as we like.
4. $\Delta(th, tk) = \Delta(tk, th)$. So $B(h, k)$ and $B(k, h)$ are limits of the same quotients.
:::

[^way]: The bound along a segment, with a linear map subtracted: [How far apart can two maps with the same derivative be?](/read/dev.ana.linearise.antiderivatives.two-altimeters)

Look at what has happened. $\Delta$ is symmetric, but nobody sees a derivative in it. $B$ is a derivative, but nobody sees a symmetry in it. The proof only shows that $\Delta(th, tk)$ is $t^2B(h, k)$, up to an error that is small in comparison with $t^2$.

::proofs corners

And the function from before? There $Df$ exists everywhere and is continuous, because the partial derivatives are. But $Df$ is not differentiable at $(0, 0)$, for otherwise the two mixed slopes would be equal there.

:::note
*Two directions at right angles.* Let $f$ be a function on $\mathbb R^n$ with numbers as values, and let $Df$ be differentiable at $a$. Then the numbers $\partial_i\partial_jf(a)$ form a real symmetric matrix. Such a matrix has [an orthonormal basis of eigenvectors](/read/dev.lin.spectral.symmetric.tilted-ellipse). So at the point $a$ of a landscape with the height $f$ there are two directions at right angles with this property: when one sets out along the one, the slope along the other has the rate of change $0$.
:::

## A test for prescribed slopes

Not every rule that gives a linear map $g(x)$ at each point is the derivative of a function. Now there is a test. If $g = Df$ and $g$ is differentiable, then the derivative of $g$ is a second derivative of $f$, so it must be symmetric.

[^stairs]: For $-yh + xk$ two routes from $(0, 0)$ to $(1, 1)$ gave different climbs. [How far apart can two maps with the same derivative be?](/read/dev.ana.linearise.antiderivatives.two-altimeters)

:::pause
In the plane let $g(x, y)$ take the step $(h, k)$ to $p(x, y)\,h + q(x, y)\,k$, with functions $p$ and $q$ that have continuous partial derivatives. What must hold for $p$ and $q$, if $g$ is to be a derivative? Test $-yh + xk$.
+++
If $g = Df$, then $p = \partial_xf$ and $q = \partial_yf$. As $p$ and $q$ have continuous partial derivatives, $g$ is differentiable, and the theorem applies. So $\partial_yp = \partial_y\partial_xf = \partial_x\partial_yf = \partial_xq$. For $p = -y$ and $q = x$ we get $-1$ and $1$. So $-yh + xk$ [is no derivative][^stairs], not even in the smallest disc.
:::

::drills test

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The change of a change is a sum over four corners, and it does not mind the order.
- That both mixed partial derivatives exist everywhere does not make them equal. They are limits taken in two orders.
- If $Df$ is differentiable at $a$, then $D^2f(a)(h, k) = D^2f(a)(k, h)$. In coordinates: $\partial_i\partial_jf(a) = \partial_j\partial_if(a)$.
- If $ph + qk$ is the derivative of a function, and $p$ and $q$ have continuous partial derivatives, then $\partial_yp = \partial_xq$.
:::

## Problems

:::write round proof | Once round the hole
On the plane without the point $(0, 0)$ let $g(x, y)$ take the step $(h, k)$ to $\frac{-yh + xk}{x^2 + y^2}$.

1. Show that $g$ passes the test $\partial_yp = \partial_xq$.
2. Suppose that $f$ is a function on the plane without $(0, 0)$ with $Df = g$. How does $f$ change along the circle $(\cos t, \sin t)$, from $t = 0$ to $t = 2\pi$?
3. What follows? Find a smaller open set, and on it a function with the derivative $g$.
+++ hint
For the second part calculate the velocity of $u(t) = f(\cos t, \sin t)$ with the chain rule.
+++
1. $p = \frac{-y}{x^2 + y^2}$ has $\partial_yp = \frac{-(x^2 + y^2) + 2y^2}{(x^2 + y^2)^2} = \frac{y^2 - x^2}{(x^2 + y^2)^2}$. And $q = \frac x{x^2 + y^2}$ has $\partial_xq = \frac{(x^2 + y^2) - 2x^2}{(x^2 + y^2)^2}$, which is the same.
2. The velocity of the point is $(-\sin t, \cos t)$, so $u'(t) = \sin^2t + \cos^2t = 1$. So $f$ would grow by $2\pi$ on the way round.
3. But the way ends where it began, and there $f$ has only one value. So there is no such $f$, although $g$ passes the test. On the plane without $(0, 0)$ and without the negative half of the $x$-axis the angle between $-\pi$ and $\pi$ has the derivative $g$. For $x > 0$ it is $\arctan\frac yx$, and one can calculate the derivative from this. For $y > 0$ use $\frac\pi2 - \arctan\frac xy$, and for $y < 0$ use $-\frac\pi2 - \arctan\frac xy$. The test sees each point and its neighbourhood. [It does not see the hole.](/atom/ana.forms.false-exact.witness)
:::

::live ana-linearise/roads show=hole

:::write diagonal proof | The diagonal knows everything
For vectors $h$ and $k$ of a real vector space let $B(h, k)$ be a vector of a second one, linear in $h$ and in $k$.

1. Let $B$ be symmetric. Show that $B(h, k) = \frac12\bigl(B(h + k, h + k) - B(h, h) - B(k, k)\bigr)$.
2. Let $f$ satisfy the assumptions of the theorem. How can one find $D^2f(a)(h, k)$, if one may only look at $f$ along straight lines through $a$?
3. Is the first part true without the symmetry?
4. For $f(x) = x^2$ and for $f(x) = x^3$ on the numbers compare $\Delta(h, k)$ with $D^2f(a)(h, k) = f''(a)\,hk$. How large is the error?
+++ hint
Along the line $a + tv$ look at the second derivative at $t = 0$.
+++
1. $B(h + k, h + k) = B(h, h) + B(h, k) + B(k, h) + B(k, k)$, and the two in the middle are equal.
2. Let $u(t) = f(a + tv)$. Then $u'(t) = Df(a + tv)v$ and $u''(0) = D^2f(a)(v, v)$. Do this for $v = h$, $v = k$ and $v = h + k$, and use the first part.
3. No. On the plane let $B(h, k) = h_1k_2 - h_2k_1$. Then $B(v, v) = 0$ for all $v$, but $B$ is not $0$. For any $B$ the right side gives $\frac12\bigl(B(h, k) + B(k, h)\bigr)$.
4. For $x^2$ both are $2hk$, without any limit. For $x^3$ multiplying out gives $\Delta(h, k) = 6ahk + 3hk(h + k)$. The first term is $f''(a)\,hk$. The error $3hk(h + k)$ contains three small factors, and $hk$ only two.
:::
