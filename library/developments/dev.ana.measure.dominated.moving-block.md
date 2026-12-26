---
id: dev.ana.measure.dominated.moving-block
title: What are the three theorems?
status: draft
commission: the reading "what-three-theorems" of the inquiry "limit-integral" in docs/proposals/levels, written in the lane "c2" of issue 1645
checks: dev.ana.measure.dominated.moving-block/checks/
mathematics: dev.ana.measure.dominated.moving-block/mathematics.yaml
assumes: []
---

Take a block of area $1$ and move it, step by step. There are [three ways][^moves] to do it.

- *Up.* In step $n$ the block stands on the interval from $0$ to $\frac1n$ and has the height $n$.
- *Away.* In step $n$ it stands on the interval from $n$ to $n + 1$ and has the height $1$.
- *Flat.* In step $n$ it lies on the interval from $0$ to $n$ and has the height $\frac1n$.

[^moves]: ![moves]
  Up, away and flat, three steps each. The area is always $1$.

The area is always $1$. Now choose any point of the line, stay there and wait. What do you see?

:::pause
Follow each of the three blocks from the point $x = \frac1{10}$, and then from $x = 0$. (Say that the first block does not contain the ends of its interval.)
+++
At $\frac1{10}$ the first block is over you until step $9$, higher and higher, and then never again. The second one never comes. The third one lies over you all the time, but it gets as low as you like. At $0$ the first one is never over you at all. So at every point the height tends to $0$, for all three.
:::

At every point the functions tend to $0$. The limit is the function $0$, and its area is $0$. But the areas were $1$ all the time. *Where did the block go?*

:::write guess line
Now the other way round. Functions $f_n \ge 0$ tend at every point to a function $f$. Can the area of $f$ be larger than all the areas of the $f_n$? Can area come from nowhere?
:::

## Never more

So the integral of the limit need not be the limit of the integrals. How bad can it be? [For growing functions][^grow] nothing is lost. All we have is this theorem, so let us use it: let us make a growing sequence out of any sequence.

[^grow]: If $0 \le f_1 \le f_2 \le \cdots$, then $\int f_n\,d\mu$ tends to the integral of the limit. This holds for every measure $\mu$. [What if one cuts the values and not the domain?](/read/dev.ana.measure.monotone.sorted-coins)

Let $f_n \ge 0$ be any measurable functions. At each point $x$ look at the values from step $k$ on,

$$f_k(x),\ f_{k + 1}(x),\ f_{k + 2}(x),\ \dots$$

and let $g_k(x)$ be their greatest lower bound. It is what one can be sure of from now on. If $k$ gets larger, there are fewer values to care for, and so $g_k(x)$ can only grow. Its limit is called the *lower limit* of the values $f_n(x)$, and one writes $\liminf f_n(x)$. If the values have a limit, [it is this one][^lower].

[^lower]: The lower limit always exists, though it may be $\infty$. For $0, 1, 0, 1, \dots$ it is $0$, and for the block that goes up it is $0$ at every point.

:::pause
The function $g_k$ lies under each of $f_k, f_{k + 1}, f_{k + 2}, \dots$ What does this say about its integral? Then let $k$ grow.
+++
$\int g_k\,d\mu$ is at most each of $\int f_k\,d\mu, \int f_{k + 1}\,d\mu, \dots$, and so at most their greatest lower bound. Now let $k$ grow. On the left the functions grow, so the integrals tend to the integral of $\liminf f_n$. On the right we get the lower limit of the numbers $\int f_n\,d\mu$.
:::

:::atom ana.measure.fatou | Area can be lost, but never won
(Fatou) Let $f_1, f_2, \dots$ be measurable and nowhere negative. Then

$$\int\liminf f_n\,d\mu \le \liminf\int f_n\,d\mu .$$

:::

So if $f_n \ge 0$ tends to $f$, and all areas are at most $1$, the area of $f$ is at most $1$. Area can disappear, but it cannot come from nowhere.

:::recall guess
No. The area of the limit is at most the lower limit of the areas. For the moving blocks it is $0 \le 1$.
:::

What if the functions may be negative? Take the block that goes away with a minus sign. The areas are $-1$, and the area of the limit is $0$. Now something was won! But it is only a debt that disappeared. We shall use this in a moment.

::drills lost

## One roof over all

When can nothing be lost? Look at the three blocks and ask what they need. The first needs endless height. The second and the third need endless room on the line. Put a roof over everything, a function $g$ that is never less than any of the blocks. What must the area under the roof be?

:::pause
Find the lowest roof over the blocks that go up, and the lowest one over the blocks that go away. How large is the area under each?
+++
Over the point $x$, with $0 < x < 1$, the first block stands as long as $n < \frac1x$. So the roof has there the height of [the largest such $n$][^roof]. This is at least $\frac1x - 1$, and the area under it is infinite. The second block passes over every point to the right of $1$. The roof has the height $1$ there, and the area is infinite.
:::

[^roof]: ![roof]
  The blocks that go up and their lowest roof, a staircase just under the curve $\frac1x$.

For the flat block it is the same: over $x > 0$ the roof has the height $\frac1n$ with the smallest $n \ge x$, about $\frac1x$, and the area far away to the right is infinite. All three blocks need a roof with infinite area. So let us forbid that, with one condition.

:::atom ana.measure.dominated | With an integrable roof nothing is lost
Let $f_1, f_2, \dots$ be measurable functions, with real or complex values, that tend to $f$ at every point. Let there be *one* function $g$ with

$$\int g\,d\mu < \infty \quad\text{and}\quad |f_n(x)| \le g(x)$$

for all $n$ and all $x$.

Then $\int|f_n - f|\,d\mu$ tends to $0$. So $\int f_n\,d\mu$ tends to $\int f\,d\mu$.
:::

The proof is a small piece of magic. We have an inequality that points in one direction only. We need the other one. So use it for a function in which the error stands [with a minus sign][^gap].

[^gap]: ![gap]
  Under the ceiling $2g$ hangs the error $|f_n - f|$, here in pale green. What is under the error tends to the ceiling at every point.

*Proof.* The limit satisfies $|f| \le g$ too. So the error $|f_n - f|$ is at most $2g$, and $2g - |f_n - f|$ is nowhere negative. At every point it tends to $2g$. Area can be lost, but never won:

$$\begin{aligned}&\int 2g\,d\mu \\ &\quad\le \liminf\left(\int 2g\,d\mu - \int|f_n - f|\,d\mu\right) .\end{aligned}$$

On the left stands the full area under the ceiling. On the right stands the same number, less something. Since it is a finite number, one may subtract it. What remains says that the errors $\int|f_n - f|\,d\mu$ cannot stay over any positive number again and again. So they tend to $0$. Finally $\bigl|\int f_n\,d\mu - \int f\,d\mu\bigr| \le \int|f_n - f|\,d\mu$. $\blacksquare$

:::pause
Where was it used that the area under $g$ is finite? And where would the proof break for the block that goes away?
+++
Only where $\int 2g\,d\mu$ is subtracted from both sides. With an infinite area the inequality says $\infty \le \infty$, and nothing follows. For the block that goes away every roof has infinite area, and so we get just this.
:::

What happens on a set of size $0$ does not matter for an integral. So it is enough if the functions tend to $f$ and stay under the roof [at almost every point][^almost], that is, except on a set of size $0$.

[^almost]: For each $n$ there may be another exceptional set. A sequence of sets of size $0$ has a union of size $0$, and there one may change all functions to $0$.

Now the three theorems are together. The functions *grow*: nothing is lost. They are *nowhere negative*: nothing is won. They lie under *one integrable roof*: nothing is lost and nothing is won.

::drills roof

## The roof over a single function

Take even a single function $g \ge 0$ with a finite integral. It may have no bound. Can much of its area stand on a very small set?

:::atom ana.measure.small-sets | Small sets carry little
Let $g \ge 0$ and $\int g\,d\mu < \infty$. For every $\varepsilon > 0$ there is $\delta > 0$ such that the integral of $g$ over any set of size less than $\delta$ is less than $\varepsilon$.
:::

:::pause
For a function with a bound $m$ this is clear: over a set of size $\delta$ there is at most the area $m\delta$. Get the general case from it.
+++
Cut $g$ off at the height $m$. For growing $m$ the functions $\min(g, m)$ grow to $g$. So for some $m$ the area cut off is less than $\frac\varepsilon2$. The rest has the bound $m$, and over a set of size less than $\frac\varepsilon{2m}$ it has less than the area $\frac\varepsilon2$.
:::

One integrable function cannot do what the block does that goes up. It cannot gather its area on smaller and smaller sets. But a whole sequence can, and that is why *one* function must stand over all of them.

## A knob on the integral

Often a function under an integral depends on a number $t$ that one can turn like a knob:

$$F(t) = \int f(t, x)\,d\mu(x) .$$

If one turns the knob a little, does $F$ change only a little? Has it a slope, and may one find the slope under the integral? Both are questions about limits, for one looks at $t_1, t_2, t_3, \dots$ tending to $t$.

:::pause
For the slope we need a roof over all quotients $\frac{f(t_n, x) - f(t, x)}{t_n - t}$. Suppose you know a roof $g(x)$ over the slopes $\frac{\partial f}{\partial t}(t, x)$, for all $t$ at once. Is it also a roof over the quotients?
+++
Yes, for real $f$ by the [mean value theorem][^mean]: each quotient is equal to the slope at some place between $t$ and $t_n$. So it is at most $g(x)$.
:::

[^mean]: Somewhere on the way the slope is the average slope. [How does one calculate with slopes, and what do they force?](/read/dev.ana.deriv.mean-value.two-cameras) For complex values turn the quotient until it is positive, and look at the real part.

:::atom ana.integrate.parameter | Slopes under the integral
Let $f(t, x)$ be defined for $t$ in an open interval $J$ and $x$ in $X$, and integrable in $x$ for each $t$. Suppose that $f$ has a slope in $t$ everywhere on $J$, and that there is one function $g$ with $\int g\,d\mu < \infty$ and

$$\left|\frac{\partial f}{\partial t}(t, x)\right| \le g(x)$$

for all $t$ in $J$ and all $x$.

Then $F$ has a slope on $J$, and $F'(t) = \int\frac{\partial f}{\partial t}(t, x)\,d\mu(x)$.
:::

How useful this is one sees at a famous trick. We look for $\int_0^\infty x^n e^{-x}dx$. Put in a knob: $\int_0^\infty e^{-tx}dx = \frac1t$ for $t > 0$. Take slopes on both sides, $n$ times. On the left each slope brings down a factor $-x$, and on the right one gets $\frac{(-1)^n\,n!}{t^{n + 1}}$. With $t = 1$

$$\int_0^\infty x^n e^{-x}\,dx = n!$$

[The roof?][^local] Near $t = 1$, say for $t > \frac12$, all these slopes lie under $x^n e^{-x/2}$, and this has a finite integral.

[^local]: For all $t > 0$ at once there is no integrable roof. But to have a slope at $t = 1$ is a matter of the neighbourhood of $1$ only. So a roof over a small interval is enough.

Is the roof really needed here? Everything looks so smooth. Take $f(t, x) = t^3e^{-t^2x}$ for $x \ge 0$. For $t \ne 0$ its integral is $t^3 \cdot \frac1{t^2} = t$, and for $t = 0$ it is $0$. So $F(t) = t$ and $F'(0) = 1$.

:::pause
Now find the slope of $f$ in $t$ at $t = 0$, for a fixed $x$, and integrate it. What has happened?
+++
The slope is $(3t^2 - 2t^4x)\,e^{-t^2x}$, and for $t = 0$ it is $0$ for every $x$. Its integral is $0$, not $1$. Near $t = 0$ the function under the integral is a very low and very long hill. Its area is lost as $t$ comes to $0$. It is [the flat block once more][^hill].
:::

[^hill]: ![hill]
  The quotient $\frac{f(t, x)}t = t^2e^{-t^2x}$ for three values of $t$. The smaller $t$ is, the lower and longer the hill. The area is always $1$.

:::atom ana.integrate.false-parameter | Not true
*If $f$ has slopes of every order, and $\int f\,dx$ and $\int\frac{\partial f}{\partial t}\,dx$ exist for every $t$, and $F$ has a slope, then $F'(t) = \int\frac{\partial f}{\partial t}\,dx$.*
:::

Not a jump and not an edge is at fault, but only that no roof with a finite area stands over the slopes near $0$.

::drills knob

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Area gets lost in three ways: upwards, far away, and by becoming flat. Before you exchange a limit and an integral, ask for each of them why it cannot happen.
- If nothing is negative, the limit has at most the area that the functions have in the end.
- One integrable function over all of them forbids all three ways at once.
- If an inequality points in the wrong direction, use it for "something minus the error".
- To take a slope under the integral, find one roof over the slopes for all $t$ near the place you care about.
:::

:::write proof proof | From memory
Let $f_n$ tend to $f$ at every point, let $|f_n| \le g$ for all $n$, and let $\int g\,d\mu$ be finite. Show that $\int|f_n - f|\,d\mu$ tends to $0$. You may use the theorem of Fatou.
+++ hint
Which function that is nowhere negative contains the error with a minus sign?
+++
We have $|f| \le g$, so $2g - |f_n - f| \ge 0$, and this tends to $2g$. By Fatou $\int 2g\,d\mu \le \liminf\int(2g - |f_n - f|)\,d\mu = \int 2g\,d\mu - \limsup\int|f_n - f|\,d\mu$. The number $\int 2g\,d\mu$ is finite, so one may subtract it. The upper limit of $\int|f_n - f|\,d\mu$ is at most $0$. As these numbers are not negative, they tend to $0$.
:::

## Problems

:::write arctan short | The knob removes a denominator
Find $F(t) = \displaystyle\int_0^\infty e^{-x}\,\frac{\sin tx}x\,dx$ for every real $t$.
+++ hint
What is the slope in $t$ of $\frac{\sin tx}x$? And what is $F(0)$?
+++
The slope of the function under the integral is $e^{-x}\cos tx$. It lies under the roof $e^{-x}$ for all $t$. And the function itself is at most $|t|e^{-x}$, because $|\sin tx| \le |t|x$. So $F'(t) = \int_0^\infty e^{-x}\cos tx\,dx = \frac1{1 + t^2}$, as one finds by integrating by parts twice. As $F(0) = 0$, we have $F(t) = \arctan t$. ([The problem on its own](/atom/x.ana.integrate.arctangent).)
:::

:::write noroof proof | Without a roof
Let $f_n \ge 0$ tend to $f$ at every point, and let $\int f_n\,d\mu$ tend to $\int f\,d\mu$, a finite number. Nobody gives you a roof. Show that nevertheless $\int|f_n - f|\,d\mu$ tends to $0$.
+++ hint
Look at $f_n + f - |f_n - f|$. Can it be negative?
+++
From some $n$ on $\int f_n\,d\mu$ is finite, and we look only at these $n$. We have $|f_n - f| \le f_n + f$. So $f_n + f - |f_n - f|$ is not negative, and it tends to $2f$. By Fatou $2\int f\,d\mu \le \liminf\bigl(\int f_n\,d\mu + \int f\,d\mu - \int|f_n - f|\,d\mu\bigr) = 2\int f\,d\mu - \limsup\int|f_n - f|\,d\mu$. Subtract. So the errors tend to $0$. If nothing is lost in the total, nothing is lost anywhere.
:::
