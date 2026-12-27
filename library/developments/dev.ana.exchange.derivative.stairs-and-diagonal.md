---
id: dev.ana.exchange.derivative.stairs-and-diagonal
title: May one differentiate a limit?
status: draft
commission: the reading "limit-and-slope" of the inquiry "exchange" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.exchange.derivative.stairs-and-diagonal/checks/
mathematics: dev.ana.exchange.derivative.stairs-and-diagonal/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You want to go from one corner of a square place to the opposite one. The sides are $1$ kilometre long. You go along two sides: $2$ kilometres. Now go in [stairs][^stairs] instead: half a side, turn, half a side, turn, and so on. The way is still $2$ kilometres long. With a hundred steps it is $2$ kilometres, and with a million, too.

[^stairs]: ![stairs]
  Two, four and sixteen steps. The way along the stairs always has the length $2$.

But the stairs come closer and closer to the diagonal. In the end nobody can see a difference. So the diagonal is $2$ kilometres long.

:::write guess line
It is not: its length is $\sqrt2$, about $1.41$. The stairs do come as close to it as one likes, at all places at once. So what does *not* come close?
:::

## Areas are easy

We know what it means that functions $f_n$ converge [*uniformly*][^uniform] to $f$: from some $n$ on, the graph of $f_n$ lies everywhere in a thin strip around the graph of $f$.

[^uniform]: For every $\varepsilon > 0$ one $N$ serves for all points: $|f_n(x) - f(x)| < \varepsilon$ for all $n \ge N$ and all $x$. We also say: the $f_n$ settle *at one pace*. [Does it matter which limit is taken first?](/read/dev.ana.exchange.limits.syrup-and-water)

What passes to the limit then? Areas do. If two functions differ nowhere by more than $r$, the areas under them from $a$ to $b$ differ by at most $r\,(b - a)$. So for continuous $f_n$

$$\int_a^b f_n(x)\,dx \to \int_a^b f(x)\,dx .$$

And slopes?

:::pause
Look at [the curves][^corner] $f_n(x) = \sqrt{x^2 + \frac1{n^2}}$. To which function do they converge? Is the convergence uniform? What is their slope at $0$?
+++
They converge to $|x|$. The error is largest at $0$, where it is $\frac1n$. For $\sqrt{x^2 + \frac1{n^2}} \le |x| + \frac1n$, as one sees by squaring. So the convergence is uniform.

Every $f_n$ is symmetric and has the slope $0$ at $0$. But $|x|$ has a corner there, and no slope at all.
:::

[^corner]: ![corner]
  Above, the curves for $n = 1, 2, 4, 8$ and the corner to which they converge. Below, their slopes. At every point they converge, to a function with a jump. Continuous functions cannot do this at one pace.

:::atom ana.second-proofs.false-termwise | If the limit has a slope, is it the right one?
Let $f_1, f_2, \dots$ have derivatives of all orders on the whole line. Let $\sum f_n$ converge uniformly to a function $f$ that has a slope everywhere, and let $\sum f_n'(x)$ converge for every $x$. Then $f'(x) = \sum f_n'(x)$ for every $x$.
:::

This looks better: now nothing has a corner, and all limits exist.

:::pause
Let $g_n(x) = \dfrac x{1 + n^2x^2}$ be the sum of the first $n$ terms. What is the largest value of $|g_n|$? What is the slope of $g_n$ at $0$?
+++
Since $1 + n^2x^2 \ge 2n|x|$, we have $|g_n(x)| \le \frac1{2n}$, with equality at $x = \frac1n$. So the $g_n$ converge uniformly to $0$, and the slope of the limit is $0$ everywhere. But every $g_n$ has at $0$ the slope $1$. The slope is $\frac{1 - n^2x^2}{(1 + n^2x^2)^2}$, and for every other $x$ it goes to $0$.

The claim is false. A wave can be as low as one likes and still be steep at one point.
:::

:::aloud
$\sum f_n'(x)$ | the sum of all f n prime of x
:::

So closeness of the heights does not make the slopes close. It is the wrong promise.

::drills heights

::live ana-exchange/waves

## The right promise

Let us ask for a promise about the slopes. Suppose that the *slopes* $f_n'$ converge uniformly to some function $g$. Do we then have to demand anything of the heights? Hardly: a bound for the slope bounds the growth.

:::pause
We do need something. Give functions with $f_n' = 0$ for all $n$ that do not converge anywhere.
+++
$f_n(x) = n$. The slopes do not know at which height the graphs lie. So we ask that the $f_n$ converge at *one* point.
:::

:::atom ana.exchange.derivative | The slope of a limit
Let $f_1, f_2, \dots$ be functions on a bounded interval that have a slope at every point. Their values may be numbers, real or complex, or vectors in a complete normed space. Suppose that the slopes $f_n'$ converge *uniformly* to a function $g$, and that the values $f_n(x_0)$ converge for one point $x_0$.

Then the $f_n$ converge uniformly to a function $f$, and $f' = g$.
:::

Nothing is said about the $f_n'$ being continuous. The interval must have more than one point, of course, and $|\ |$ is the norm if the values are vectors. (If the slopes are continuous, there is [a short way with areas][^short].)

[^short]: Then $f_n(x) = f_n(x_0) + \int_{x_0}^x f_n'$. Areas pass to a uniform limit, so $f(x) = f(x_0) + \int_{x_0}^x g$. As a uniform limit of continuous functions $g$ is continuous, so the slope of this area is the height $g(x)$.

A slope is itself a limit: $h$ goes to $0$ in the quotient $\frac{f(c + h) - f(c)}h$. So the theorem says that two limits may be exchanged. We know a promise that is enough: one of them is reached at one pace. So here is the plan. For a fixed point $c$ look at the quotients

$$q_n(x) = \frac{f_n(x) - f_n(c)}{x - c}, \qquad x \ne c ,$$

and show that they converge *uniformly in $x$*, however short the step from $c$ to $x$ is.

:::write slope proof | All steps at once
Let $r_{mn}$ be the least upper bound of all $|f_m'(x) - f_n'(x)|$. For large $m$ and $n$ it is as small as we like.

1. Why is $|q_m(x) - q_n(x)| \le r_{mn}$ for all $x \ne c$?
2. Show that the $f_n$ converge uniformly on the interval.
3. Conclude that the limit $f$ has at $c$ the slope $g(c)$.
4. Why did we compare two members $f_m$ and $f_n$, and not $f_n$ with the limit $f$?
+++ hint
Look at the one function $f_m - f_n$. [A bound for the speed bounds the way.](/read/dev.ana.deriv.sign.under-your-feet)
+++
1. The slope of $f_m - f_n$ has everywhere at most the size $r_{mn}$. So between $c$ and $x$ this function changes by at most $r_{mn}\,|x - c|$. Divide by $|x - c|$.
2. In the same way, with $x_0$ in the place of $c$: $|f_m(x) - f_n(x)| \le |f_m(x_0) - f_n(x_0)| + r_{mn}\,\ell$, where $\ell$ is the length of the interval. The right side does not depend on $x$, and it is small for large $m$ and $n$. The space is complete, so the $f_n(x)$ converge. Let $m$ grow in the bound: they do so at one pace.
3. Let $m$ grow in 1. Then $|q(x) - q_n(x)|$ is small for large $n$, for all $x$ at once, where $q$ is the quotient of $f$. For each $n$ the limit of $q_n$ at $c$ is $f_n'(c)$. By [the theorem on two limits][^two], $q$ has a limit at $c$, and it is the limit of the $f_n'(c)$, that is, $g(c)$.
4. We do not know yet that $f$ has a slope. That is what we want to prove.
:::

[^two]: If $q_n \to q$ uniformly and each $q_n$ has a limit $L_n$ at $c$, then the $L_n$ converge, and $q$ has their limit at $c$. The values must lie in a complete space. [One late map stands for all](/read/dev.ana.exchange.limits.syrup-and-water)

:::aloud
$|q_m(x) - q_n(x)|$ | the distance of q m of x and q n of x
:::

The key is step 1. One bound for the slopes is a bound for *all* quotients, for long steps and for short ones.

::live ana-exchange/all-steps

:::recall guess
The *directions* do not come close. The stairs run to the right or upwards, and never along the diagonal. The length of a way depends on its direction at every place. The problem "The length of a limit" at the end shows how.
:::

::live ana-exchange/own-stairs

## Term by term

A series is a limit of finite sums, and a finite sum may be differentiated term by term. So we need a promise that the slopes of the finite sums converge uniformly. [One series of numbers][^major] gives it.

[^major]: If $|u_k(x)| \le M_k$ for all $x$, and $\sum M_k$ has a value, then $\sum u_k$ converges uniformly. [May one add infinitely many numbers in any order?](/read/dev.ana.exchange.double-sum.coins-and-debts)

:::atom ana.exchange.termwise-derivative | The slope of a series
Let $f_1, f_2, \dots$ be functions on a bounded interval that have a slope at every point. Suppose that there are numbers $M_k$ with $|f_k'(x)| \le M_k$ for all $x$, and that $\sum M_k$ has a value. Suppose also that $\sum f_k(x_0)$ converges for one $x_0$. Then $\sum f_k$ converges uniformly, and

$$\Bigl(\sum f_k\Bigr)' = \sum f_k' .$$
:::

:::pause
We know $1 + x + x^2 + x^3 + \cdots = \frac1{1 - x}$ for $|x| < 1$. Differentiate both sides. Why is this allowed? What do you get for $\frac13 + \frac29 + \frac3{27} + \frac4{81} + \cdots$?
+++
On all of $-1 < x < 1$ the slopes $kx^{k - 1}$ have no good common bound. But a slope is a question about a point and its near neighbours. So take a $q$ with $0 < q < 1$ and look only at $-q \le x \le q$. There $|kx^{k - 1}| \le kq^{k - 1}$, and $\sum kq^{k - 1}$ has a value, because the ratio of neighbouring terms goes to $q$. Every $x$ with $|x| < 1$ lies inside such an interval. [So][^letter]

$$1 + 2x + 3x^2 + 4x^3 + \cdots = \frac1{(1 - x)^2} .$$

Multiply by $x$ and put $x = \frac13$: the sum is $\frac13 \cdot \frac94 = \frac34$.
:::

[^letter]: Another way is to multiply $1 + X + X^2 + \cdots$ by itself, with $X$ as a mere letter. The coefficient of $X^n$ is $n + 1$, and [nothing has to converge](/read/dev.comb.genfun.operations.series-multiply). Only when one puts a number in the place of $X$ does one need convergence again.

The trick with the $q$ is worth keeping: *to know a slope one needs a promise only near the point*. In this way every power series in a real $x$ that converges at more points than $0$ may be differentiated term by term [between its border points][^circle], as often as one likes. (If it has no border, everywhere.)

[^circle]: Let $\sum c_kr^k$ converge, and $|x| \le q$ with $0 < q < r$. The numbers $|c_k|r^k$ have a bound $M$, so $|kc_kx^{k - 1}| \le \frac Mr\,k\left(\frac qr\right)^{k - 1}$ for $k \ge 1$, and these numbers have a finite sum. So the new series converges, too, and one can begin again. At the border itself this gives nothing. [What does a power series do at its border?](/read/dev.ana.series.abel.fading-weights)

::drills terms

## Under the integral

An integral is a limit of sums, too. So let us ask the same question for an integral that contains a second variable, a *parameter* $t$:

$$F(t) = \int_a^b f(t, x)\,dx .$$

If $t$ changes a little, every height $f(t, x)$ changes a little, with the slope $\partial_tf(t, x)$. (This is the slope in $t$, while $x$ is kept.) Does the area change with the sum of all these slopes?

:::atom ana.exchange.parameter | The slope of an integral with a parameter
Let $t$ run through an interval, and $x$ from $a$ to $b$, both ends included. Let the real function $f(t, x)$ be continuous, have for every $x$ a slope $\partial_tf(t, x)$ in $t$, and let $\partial_tf$ be continuous, too, as a function of both variables. Then

$$F'(t) = \int_a^b\partial_tf(t, x)\,dx .$$
:::

:::pause
Again the quotients must come close at one pace, now for all $x$ at once. Turn the quotient $\frac{f(t + h, x) - f(t, x)}h$ into a slope. Where does the continuity of $\partial_tf$ enter?
+++
By the mean value theorem the quotient is $\partial_tf(s, x)$ for some $s$ between $t$ and $t + h$. This $s$ depends on $x$, but it is never farther from $t$ than $|h|$. Now we need that $\partial_tf(s, x)$ and $\partial_tf(t, x)$ are close, with *one* bound for all $x$. Let $t + h$ stay in a closed bounded piece of the interval. With $x$ from $a$ to $b$ this makes a closed bounded rectangle, and there a continuous function [does it][^rect]. So the quotients converge uniformly in $x$, and areas pass to a uniform limit.
:::

[^rect]: For every $\varepsilon > 0$ there is one $\delta > 0$ for all points: values at points closer than $\delta$ differ by less than $\varepsilon$. [Compact metric spaces](/atom/ana.contract.compact)

:::aloud
$\partial_tf(t, x)$ | the slope of f in t, or: d f by d t, at t and x
$F'(t)$ | capital F prime of t
:::

::proofs pace

The theorem on integrals is also a tool. An integral that one cannot find may have a slope that one can. So one puts a parameter into it, and lets the parameter do the work. The last problem shows it.

::drills parameter

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If continuous functions converge uniformly, areas on a bounded interval pass to the limit. Slopes need not, not even if the limit has a slope everywhere.
- It is enough that the *slopes* converge uniformly on a bounded interval and the functions at one point. Then the functions converge uniformly, and the limit has the limit of the slopes as its slope.
- The reason: a bound for the slopes is a bound for all difference quotients, however small the step is.
- Let a series converge at one point of a bounded interval, and let one series of numbers with a value bound the slopes of its terms on the whole interval. Then it may be differentiated term by term on this interval.
- $\int_a^b f(t, x)\,dx$ may be differentiated in $t$ under the integral if $f$ and its slope in $t$ are continuous in both variables.
:::

## Problems

:::write length proof | The length of a limit
If $f$ has a continuous slope from $0$ to $1$, the length of its graph is $L(f) = \int_0^1\sqrt{1 + f'(x)^2}\,dx$.

1. Let $f_n$ and $f$ have continuous slopes, and let $f_n' \to f'$ uniformly. Show that $L(f_n) \to L(f)$.
2. Find functions with continuous slopes that converge uniformly to $f(x) = x$, and whose lengths grow without a bound.
3. Let $f_n$ and $f$ have continuous slopes, and let $f_n \to f$ at every point. Suppose that $L(f_n) \le K$ for all $n$. Show that $L(f) \le K$. So what cannot happen to a length in the limit? You may use that a chord is never longer than the curve between the same two points, and that $L(f)$ is the least upper bound of the lengths of all ways that go in finitely many chords from point to point of the graph of $f$, always from left to right.
+++ hint
For the first part: how much does $\sqrt{1 + u^2}$ change if $u$ changes by $r$? What is the slope of this function of $u$?
+++
1. The function $\sqrt{1 + u^2}$ has the slope $\frac u{\sqrt{1 + u^2}}$, which lies between $-1$ and $1$. So $\bigl|\sqrt{1 + f_n'^2} - \sqrt{1 + f'^2}\bigr| \le |f_n' - f'|$. So these functions converge uniformly, and areas pass to the limit.
2. $f_n(x) = x + \frac1n\sin(n^2x)$ has the slope $1 + n\cos(n^2x)$. Since $\sqrt{1 + u^2} \ge |u|$, the length is at least $\int_0^1|f_n'| \ge n\int_0^1|\cos(n^2x)|\,dx - 1$. The average of $|\cos|$ over long intervals is close to $\frac2\pi$, so this grows without a bound.
3. Take a way in chords along the graph of $f$, from left to right, with finitely many corners. The way in chords of $f_n$ with corners at the same places $x$ is at most as long as the graph of $f_n$, so at most $K$. Its finitely many corners converge to those of $f$, and so does its length. So every way in chords of $f$ is at most $K$ long, and so is $L(f)$. In the limit a way can suddenly become shorter, as the stairs do, but not longer.
:::

:::write logarithm proof | An integral that gives way
We want to know $\int_0^1\frac{x - 1}{\ln x}\,dx$. (At $x = 0$ let the function be $0$, and at $x = 1$ let it be $1$. Then it is continuous.) No formula in the functions that we know seems to have this slope. So put a parameter into it: for $t > 0$ let

$$F(t) = \int_0^1\frac{x^t - 1}{\ln x}\,dx ,$$

with the value $0$ at $x = 0$ and $t$ at $x = 1$.

1. Differentiate under the integral. What is $F'(t)$? (You may use that the function and its slope in $t$ are continuous in both variables.)
2. Show that $0 \le \frac{x^t - 1}{\ln x} \le t$. What does this say about $F(t)$ for small $t$?
3. Find $F(t)$, and the number that we wanted.
+++ hint
$x^t = e^{t\ln x}$. What is its slope in $t$? For the second part write $\frac{x^t - 1}{\ln x}$ as an integral over the exponent.
+++
1. The slope of $x^t$ in $t$ is $x^t\ln x$. So the logarithm cancels, and $\partial_tf = x^t$. At $x = 0$ and $x = 1$ the values $0$ and $t$ have the slopes $0$ and $1$, which are $x^t$, too. Hence $F'(t) = \int_0^1x^t\,dx = \frac1{t + 1}$.
2. For $0 < x < 1$ we have $\frac{x^t - 1}{\ln x} = \int_0^tx^u\,du$, and $0 \le x^u \le 1$. So $0 \le F(t) \le t$, and $F(t) \to 0$ as $t \to 0$.
3. $F(t)$ and $\ln(t + 1)$ have the same slope for $t > 0$, so they differ by a constant. Both go to $0$ as $t \to 0$. So $F(t) = \ln(t + 1)$, and the number is $F(1) = \ln2$.
:::
