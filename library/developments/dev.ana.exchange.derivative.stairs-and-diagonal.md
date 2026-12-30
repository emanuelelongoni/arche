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
  Two, four and sixteen steps. The way along the stairs always has the length $2$. With $n$ steps, each $\frac1n$ to the right and then $\frac1n$ upwards, no point of it is farther from the diagonal than $\frac1{n\sqrt2}$.

But the stairs come closer and closer to the diagonal. In the end nobody can see a difference. So the diagonal is $2$ kilometres long.

:::write guess line
It is not: its length is $\sqrt2$, about $1.41$. The stairs do come as close to it as one likes, at all places at once. So what does *not* come close?
:::

## Areas are easy

We know what it means that functions $f_n$ converge [*uniformly*][^uniform] to $f$: from some $n$ on, the graph of $f_n$ lies everywhere in a thin strip around the graph of $f$. (The strip is measured upwards and downwards, at the same $x$.)

[^uniform]: For every $\varepsilon > 0$ one $N$ serves for all points: $|f_n(x) - f(x)| < \varepsilon$ for all $n \ge N$ and all $x$. We also say: the $f_n$ settle *at one pace*. [Does it matter which limit is taken first?](/read/dev.ana.exchange.limits.syrup-and-water)

What passes to the limit then? Areas do. Let $a \le b$. If two functions have an area from $a$ to $b$ and differ nowhere by more than $r$, these areas differ by at most $r\,(b - a)$. So for continuous $f_n$ that converge uniformly to $f$ from $a$ to $b$, both ends included, the limit $f$ is continuous too, and

$$\int_a^b f_n(x)\,dx \to \int_a^b f(x)\,dx .$$

And slopes?

:::pause
Look at [the curves][^corner] $f_n(x) = \sqrt{x^2 + \frac1{n^2}}$. To which function do they converge? Is the convergence uniform? What is their slope at $0$?
+++
They converge to $|x|$. The error is largest at $0$, where it is $\frac1n$. For $\sqrt{x^2 + \frac1{n^2}} \le |x| + \frac1n$, as one sees by squaring. So the convergence is uniform.

Under the root there is never a $0$, so $f_n$ has everywhere a slope, $\dfrac x{\sqrt{x^2 + 1/n^2}}$. At $0$ this is $0$. But $|x|$ has the slope $-1$ on the left of $0$ and $1$ on the right. So it has a corner there, and no slope.
:::

[^corner]: ![corner]
  Above, the curves for $n = 1, 2, 4, 8$ and the corner to which they converge. Below, their slopes. At every point they converge: to $-1$ on the left of $0$, to $1$ on the right, and at $0$ to $0$. This limit is not continuous, and so continuous functions cannot reach it at one pace.

:::atom ana.second-proofs.false-termwise | If the limit has a slope, is it the right one?
Let $f_1, f_2, \dots$ have derivatives of all orders on the whole line. Let $\sum f_n$ converge uniformly to a function $f$ that has a slope everywhere, and let $\sum f_n'(x)$ converge for every $x$. Then $f'(x) = \sum f_n'(x)$ for every $x$.
:::

This looks better: now nothing has a corner, and all limits exist.

:::pause
Let $g_n(x) = \dfrac x{1 + n^2x^2}$ for $n \ge 1$, and $g_0 = 0$. Take the terms $f_n = g_n - g_{n - 1}$ for $n \ge 1$. Then $g_n$ is the sum of the first $n$ terms, and its slope is the sum of their slopes. What is the largest value of $|g_n|$? What is the slope of $g_n$ at $0$?
+++
Since $1 + n^2x^2 \ge 2n|x|$, we have $|g_n(x)| \le \frac1{2n}$, with equality at $x = \frac1n$. So the $g_n$ converge uniformly to $0$, and the slope of the limit is $0$ everywhere. But every $g_n$ with $n \ge 1$ has at $0$ the slope $1$. The slope is $\frac{1 - n^2x^2}{(1 + n^2x^2)^2}$. Its size is at most $\frac1{1 + n^2x^2}$, and for every other $x$ this goes to $0$. So the sum of the slopes exists everywhere, and at $0$ it is the wrong one.

The claim is false. A wave can be as low as one likes and still be steep at one point.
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

Nothing is said about the $f_n'$ being continuous. The interval must have more than one point, of course. At an end that belongs to it the slope is taken from one side. And $|\ |$ is the norm if the values are vectors. (If the values are real numbers and the slopes are continuous, there is [a short way with areas][^short].)

[^short]: Then $f_n(x) = f_n(x_0) + \int_{x_0}^x f_n'$. Let $A$ be the limit of the $f_n(x_0)$, and put $f(x) = A + \int_{x_0}^x g$. If $|f_n' - g| \le r$ everywhere, and the interval has the length $\ell$, then $f_n(x)$ and $f(x)$ differ by at most $|f_n(x_0) - A| + r\,\ell$. So $f_n \to f$ uniformly. As a uniform limit of continuous functions $g$ is continuous, so the slope of this area is the height $g(x)$.

A slope is itself a limit: $h$ goes to $0$ in the quotient $\frac{f(c + h) - f(c)}h$. So the theorem says that two limits may be exchanged. We know a promise that is enough: one of them is reached at one pace. So here is the plan. For a fixed point $c$ look at the quotients

$$q_n(x) = \frac{f_n(x) - f_n(c)}{x - c}, \qquad x \ne c ,$$

and show that they converge *uniformly in $x$*, however short the step from $c$ to $x$ is.

:::write slope proof | All steps at once
Let $r_{mn}$ be the least upper bound of all $|f_m'(x) - f_n'(x)|$. For large $m$ and $n$ there is one, and it is as small as we like, because $f_m'$ and $f_n'$ are both close to $g$. (For some early pairs there may be no bound. We leave them out.)

1. Why is $|q_m(x) - q_n(x)| \le r_{mn}$ for all $x \ne c$?
2. Show that the $f_n$ converge uniformly on the interval.
3. Conclude that the limit $f$ has at $c$ the slope $g(c)$.
4. Why did we compare two members $f_m$ and $f_n$, and not $f_n$ with the limit $f$?
+++ hint
Look at the one function $f_m - f_n$. [A bound for the speed bounds the way.](/read/dev.ana.deriv.sign.under-your-feet)
+++
1. The slope of $f_m - f_n$ has everywhere at most the size $r_{mn}$. So between $c$ and $x$ this function changes by at most $r_{mn}\,|x - c|$. Divide by $|x - c|$.
2. In the same way, with $x_0$ in the place of $c$: $|f_m(x) - f_n(x)| \le |f_m(x_0) - f_n(x_0)| + r_{mn}\,\ell$, where $\ell$ is the length of the interval. The right side does not depend on $x$. Let $\varepsilon > 0$. From some $N$ on, for all $m, n \ge N$, it is at most $\varepsilon$. The space is complete, so the $f_n(x)$ converge to some $f(x)$. Now keep $n \ge N$ and $x$, and let $m$ grow: $|f(x) - f_n(x)| \le \varepsilon$. This $N$ serves for all $x$, so they converge at one pace.
3. Let $m$ grow in 1 in the same way. If $r_{mn} \le \varepsilon$ for all $m, n \ge N$, then $|q(x) - q_n(x)| \le \varepsilon$ for all $n \ge N$ and all $x \ne c$ at once, where $q$ is the quotient of $f$. For each $n$ the limit of $q_n$ at $c$ is $f_n'(c)$. By [the theorem on two limits][^two], $q$ has a limit at $c$, and it is the limit of the $f_n'(c)$, that is, $g(c)$.
4. We do not know yet that $f$ has a slope. That is what we want to prove.
:::

[^two]: Let $q_n \to q$ uniformly for all $x \ne c$ of the interval, and let each $q_n$ have a limit $L_n$ at $c$. Then the $L_n$ converge, if the values lie in a complete space, and $q$ has their limit at $c$. (Here we know already that the $L_n = f_n'(c)$ converge.) [One late map stands for all](/read/dev.ana.exchange.limits.syrup-and-water)

The key is step 1. One bound for the size of the slopes is a bound for the size of *all* quotients, for long steps and for short ones.

::live ana-exchange/all-steps

:::recall guess
The *directions* do not come close. However small the steps are, the stairs run to the right or upwards, and never along the diagonal. And how long a way must be to lead from one place to another depends on the directions that it takes. The problem "The length of a limit" at the end shows how.
:::

::live ana-exchange/own-stairs

:::pause
Suppose that every point of the square may be the corner. Which lengths can you bring to the diagonal in this way?
+++
All numbers from $\sqrt2$ to $2$, and no others. A way over a corner is never shorter than the straight one. And a straight piece is never longer than what it goes to the right and what it goes upwards, together. For both pieces this makes $1 + 1 = 2$. Now move the corner up along the left side, from $(0, 0)$ to $(0, 1)$. The length goes from $\sqrt2$ to $2$ without a jump, so it takes every value between them.
:::

## Term by term

A series is a limit of finite sums, and a finite sum may be differentiated term by term. So it is enough to have a promise that the slopes of the finite sums converge uniformly, and that the finite sums themselves converge at one point. For the slopes [one series of numbers][^major] gives it.

[^major]: If $|u_k(x)| \le M_k$ for all $x$, and $\sum M_k$ has a value, then $\sum u_k$ converges uniformly. Here too the $u_k(x)$ are numbers, or [vectors in a complete normed space](/atom/ana.exchange.majorant). [May one add infinitely many numbers in any order?](/read/dev.ana.exchange.double-sum.coins-and-debts)

:::atom ana.exchange.termwise-derivative | The slope of a series
Let $f_1, f_2, \dots$ be functions on a bounded interval that have a slope at every point, with numbers or vectors in a complete normed space as values. Suppose that there are numbers $M_k$ with $|f_k'(x)| \le M_k$ for all $x$, and that $\sum M_k$ has a value. Suppose also that $\sum f_k(x_0)$ converges for one $x_0$. Then $\sum f_k$ converges uniformly, and

$$\Bigl(\sum f_k\Bigr)' = \sum f_k' .$$
:::

:::pause
We know $1 + x + x^2 + x^3 + \cdots = \frac1{1 - x}$ for $|x| < 1$. Differentiate both sides. Why is this allowed? What do you get for $\frac13 + \frac29 + \frac3{27} + \frac4{81} + \cdots$?
+++
On all of $-1 < x < 1$ the least bound for the size of $kx^{k - 1}$ is $k$, and $1 + 2 + 3 + \cdots$ has no value. But a slope is a question about a point and its near neighbours. So take a $q$ with $0 < q < 1$ and look only at $-q \le x \le q$. There $|kx^{k - 1}| \le kq^{k - 1}$, and $\sum kq^{k - 1}$ has a value, because the ratio of neighbouring terms goes to $q$. And at $0$ the series converges. Every $x$ with $|x| < 1$ lies inside such an interval. [So][^letter]

$$1 + 2x + 3x^2 + 4x^3 + \cdots = \frac1{(1 - x)^2} .$$

Multiply by $x$ and put $x = \frac13$: the sum is $\frac13 \cdot \frac94 = \frac34$.
:::

[^letter]: Another way is to multiply $1 + X + X^2 + \cdots$ by itself, with $X$ as a mere letter. The coefficient of $X^n$ is $n + 1$, and [nothing has to converge](/read/dev.comb.genfun.operations.series-multiply). When one puts a number $x$ in the place of $X$, one needs convergence again. For $|x| < 1$ all is well: the sizes of all the products $x^ix^j$ together have the sum $\frac1{(1 - |x|)^2}$, so [one may collect them in any order](/read/dev.ana.exchange.double-sum.coins-and-debts).

The trick with the $q$ is worth keeping: *to know a slope one needs a promise only near the point*. In this way every power series in a real $x$ that converges at more points than $0$ may be differentiated term by term [between its border points][^circle], as often as one likes. (If it has no border, everywhere.)

[^circle]: Let $r > 0$, let $\sum c_kx^k$ converge at $r$ or at $-r$, and let $|x| \le q$ with $0 < q < r$. The numbers $|c_k|r^k$ have a bound $M$, so $|kc_kx^{k - 1}| \le \frac Mr\,k\left(\frac qr\right)^{k - 1}$ for $k \ge 1$, and these numbers have a finite sum. So the new series converges, too, at $q$ itself and at all smaller sizes. Since $q$ can be as close to $r$ as one likes, one can begin again with the new series and with $q$ in the place of $r$. At the border itself this gives nothing. [What does a power series do at its border?](/read/dev.ana.series.abel.fading-weights)

::drills terms

## Under the integral

An integral is a limit of sums, too. So let us ask the same question for an integral that contains a second variable, a *parameter* $t$:

$$F(t) = \int_a^b f(t, x)\,dx .$$

If $t$ changes, the height $f(t, x)$ at each place $x$ may change, with the slope $\partial_tf(t, x)$. (This is the slope in $t$, while $x$ is kept. It can be $0$.) Does the area change with the sum of all these slopes?

:::atom ana.exchange.parameter | The slope of an integral with a parameter
Let $t$ run through an interval with more than one point, and $x$ from $a$ to $b$, both ends included, with $a < b$. Let the real function $f(t, x)$ be continuous, have for every $x$ a slope $\partial_tf(t, x)$ in $t$, and let $\partial_tf$ be continuous, too, as a function of both variables. Then

$$F'(t) = \int_a^b\partial_tf(t, x)\,dx .$$
:::

:::pause
Again it is enough that the quotients come close at one pace, now for all $x$ at once. Turn the quotient $\frac{f(t + h, x) - f(t, x)}h$ into a slope. Where does the continuity of $\partial_tf$ enter?
+++
By the mean value theorem the quotient is $\partial_tf(s, x)$ for some $s$ between $t$ and $t + h$. This $s$ may depend on $x$ and $h$, but it is never farther from $t$ than $|h|$. Now we need that $\partial_tf(s, x)$ and $\partial_tf(t, x)$ are close, with *one* bound for all $x$. Choose one closed bounded piece of the interval that contains $t$ and all its near neighbours in the interval. For all small $h$ the numbers $t + h$ and $s$ lie in it. With $x$ from $a$ to $b$ it makes a closed bounded rectangle, and there a continuous function [does it][^rect]. So for every $\varepsilon > 0$ there is one $\delta > 0$ such that for $0 < |h| < \delta$, with $t + h$ in the interval, all the quotients, for all $x$, are within $\varepsilon$ of $\partial_tf(t, x)$. The quotient of $F$ is the area under the quotients. So it is within $\varepsilon\,(b - a)$ of $\int_a^b\partial_tf(t, x)\,dx$.
:::

[^rect]: For every $\varepsilon > 0$ there is one $\delta > 0$ for all points: values at points closer than $\delta$ differ by less than $\varepsilon$. [Compact metric spaces](/atom/ana.contract.compact)

::proofs pace

The theorem on integrals is also a tool. An integral that one cannot find may have a slope that one can. So one puts a parameter into it, and lets the parameter do the work. The last problem shows it.

::drills parameter

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If continuous functions converge uniformly from $a$ to $b$, both ends included, their areas pass to the limit. Slopes need not, not even if the limit has a slope everywhere.
- For numbers, or vectors in a complete normed space, as values it is enough that the *slopes* converge uniformly on a bounded interval and the functions at one point. Then the functions converge uniformly, and the limit has the limit of the slopes as its slope.
- The reason: a bound for the size of the slopes is a bound for the size of all difference quotients, however small the step is.
- Let a series of such functions converge at one point of a bounded interval, and let numbers with a finite sum bound the sizes of the slopes of its terms on the whole interval, one number for each term. Then it may be differentiated term by term on this interval.
- $\int_a^b f(t, x)\,dx$, with fixed ends $a < b$, may be differentiated in $t$ under the integral if the real function $f$ and its slope in $t$ are continuous in both variables.
:::

## Problems

:::write length proof | The length of a limit
All functions here have real numbers as values. If $f$ has a continuous slope from $0$ to $1$, both ends included, the length of its graph is $L(f) = \int_0^1\sqrt{1 + f'(x)^2}\,dx$.

1. Let $f_n$ and $f$ have continuous slopes, and let $f_n' \to f'$ uniformly. Show that $L(f_n) \to L(f)$.
2. Find functions with continuous slopes that converge uniformly to $f(x) = x$, and whose lengths grow without a bound.
3. Let $f_n$ and $f$ have continuous slopes, and let $f_n \to f$ at every point. Suppose that $L(f_n) \le K$ for all $n$. Show that $L(f) \le K$. So what cannot happen to a length in the limit? You may use that a chord is never longer than the curve between the same two points, and that $L(f)$ is the least upper bound of the lengths of all ways that go in finitely many chords from point to point of the graph of $f$, always from left to right.
+++ hint
For the first part: how much does $\sqrt{1 + u^2}$ change if $u$ changes by $r$? What is the slope of this function of $u$?
+++
1. The function $\sqrt{1 + u^2}$ has the slope $\frac u{\sqrt{1 + u^2}}$, which lies between $-1$ and $1$. So $\bigl|\sqrt{1 + f_n'^2} - \sqrt{1 + f'^2}\bigr| \le |f_n' - f'|$. So these functions converge uniformly, and areas pass to the limit.
2. Take $f_n(x) = x + \frac1n\sin(n^2x)$. It differs from $x$ by at most $\frac1n$, and has the slope $1 + n\cos(n^2x)$. Since $\sqrt{1 + u^2} \ge |u|$, the length is at least $\int_0^1|f_n'| \ge n\int_0^1|\cos(n^2x)|\,dx - 1$. With $u = n^2x$ the last integral is the average of $|\cos u|$ from $0$ to $n^2$. Over each interval of length $\pi$ the area under $|\cos u|$ is $2$. So the average over a long interval is close to $\frac2\pi$, and the lengths grow without a bound.
3. Take a way in chords along the graph of $f$, from left to right, with finitely many corners. The way in chords of $f_n$ with corners at the same places $x$ is at most as long as the graph of $f_n$, so at most $K$. Its finitely many corners converge to those of $f$, and so does its length. So every way in chords of $f$ is at most $K$ long, and so is $L(f)$. In the limit a way can suddenly become shorter, as the stairs do. But it cannot become longer than a number below which infinitely many of the lengths $L(f_n)$ stay, for the same proof works with these $n$ alone. (It may well be longer than each $L(f_n)$. Take $f_n(x) = \left(1 - \frac1n\right)x$.)
:::

:::write logarithm proof | An integral that gives way
We want to know $\int_0^1\frac{x - 1}{\ln x}\,dx$. (At $x = 0$ let the function be $0$, and at $x = 1$ let it be $1$. Then it is continuous.) No formula in the functions that we know seems to have this slope. So put a parameter into it: for $t > 0$ let

$$F(t) = \int_0^1\frac{x^t - 1}{\ln x}\,dx ,$$

with the value $0$ at $x = 0$ and $t$ at $x = 1$.

1. Differentiate under the integral. What is $F'(t)$? (You may use that the function and its slope in $t$ are continuous in both variables.)
2. Show that $0 \le \frac{x^t - 1}{\ln x} \le t$. What does this say about $F(t)$ for small $t$?
3. Find $F(t)$, and the number that we wanted.
+++ hint
For $x > 0$ we have $x^t = e^{t\ln x}$. What is its slope in $t$? For the second part write $\frac{x^t - 1}{\ln x}$ as an integral over the exponent.
+++
1. For $0 < x < 1$ the slope of $x^t$ in $t$ is $x^t\ln x$. So the logarithm cancels, and $\partial_tf = x^t$. At $x = 0$ and $x = 1$ the values $0$ and $t$ have the slopes $0$ and $1$, which are $x^t$, too. Hence $F'(t) = \int_0^1x^t\,dx = \frac1{t + 1}$.
2. For $0 < x < 1$ we have $\frac{x^t - 1}{\ln x} = \int_0^tx^u\,du$, and $0 \le x^u \le 1$. At the ends the values $0$ and $t$ satisfy the inequalities as well. So $0 \le F(t) \le t$, and $F(t) \to 0$ as $t \to 0$.
3. $F(t)$ and $\ln(t + 1)$ have the same slope for $t > 0$, so they differ by a constant. Both go to $0$ as $t \to 0$. So $F(t) = \ln(t + 1)$, and the number is $F(1) = \ln2$.
:::
