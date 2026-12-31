---
id: dev.ana.lebesgue.absolutely-continuous.climb-without-slope
title: When is a function the integral of its derivative?
status: draft
commission: the reading "when-function-integral-derivative" of the inquiry "averages" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.lebesgue.absolutely-continuous.climb-without-slope/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here is a staircase from $(0, 0)$ up to $(1, 1)$. Cut the interval $[0, 1]$ into thirds. Over the middle third the staircase has the constant height $\frac12$. Now cut each of the two other thirds in three. Over their middle parts the heights are $\frac14$ and $\frac34$. Go on in this way: over each new gap the height lies in the middle between the two neighbours.

[^stairs]: ![stairs]
  The staircase after four rounds. All the flat pieces together have the length $\frac13 + \frac29 + \frac4{27} + \cdots = 1$.

The result is [a continuous function][^stairs] $f$ that never goes down. For the steps come closer and closer together: after $n$ rounds all jumps between neighbouring steps are at most $\frac1{2^n}$.

:::pause
Over each gap the staircase is flat, so there it has the slope $0$. How long are all gaps together? How high does the staircase climb?
+++
After $n$ rounds the gaps leave over $2^n$ intervals of the length $\frac1{3^n}$. Together this is $\left(\frac23\right)^n$, which tends to $0$. So the gaps have the length $1$ altogether. *At almost every point the slope is $0$, and still the staircase climbs from $0$ to $1$.*
:::

You can calculate its values with digits. Write a number in base three without using the digit $1$, if this is possible. Replace each $2$ by a $1$ and read the result in base two. That is the height.

:::write guess line
In school one learns that $\int_0^1f'(x)\,dx = f(1) - f(0)$. Here the left side is $0$ and the right side is $1$. What is missing? Which condition would you ask for?
:::

## Where can the growth hide?

If the slope is $0$ at *every* point of an interval, [the function is constant][^sign]. Here only one word is different: almost. The points where the staircase climbs form a set of length $0$, and all of the growth is there.

[^sign]: By the mean value theorem. [What does the sign of a slope say?](/read/dev.ana.deriv.sign.under-your-feet)

So two things are to be understood. First, does a function that never goes down have a slope at almost every point at all? And then, for which functions does the slope tell the whole growth?

For the first question we need to know how often a function can be steep.

:::pause
A continuous function climbs from $0$ to $1$ over $[0, 1]$ and never goes down. Suppose that it is steeper than $100$ on some disjoint intervals. How long can they be together?
+++
On each of these intervals it climbs more than $100$ times the length. All climbs together are at most $1$. So the intervals have a total length of less than $\frac1{100}$.
:::

It is the same thought as with [the large averages](/read/dev.ana.lebesgue.differentiation.grain-under-the-glass): disjoint pieces cannot hold more than there is. But the steep *points* do not come to us as intervals. We need disjoint intervals that cover them. On the line there is a beautiful way to find them.

## The rising sun

Think of the graph of a continuous function $g$ on $[a, b]$ as [a range of hills][^hills]. Far to the right the sun is rising, and its light comes in horizontally. A point lies in the shade if something higher stands to its right.

[^hills]: ![hills]
  The sun comes from the right. The valleys in the shade are filled. Their left ends are not higher than the right ones.

:::atom ana.lebesgue.rising-sun | The rising sun lemma
(Riesz) Let $g$ be continuous on $[a, b]$. The points of $(a, b)$ in the shade form a union of disjoint open intervals, at most countably many. If $(c, d)$ is one of them, then $g(c) \le g(d)$.
:::

:::pause
Why? Take a point $x$ in the interval $(c, d)$ of shade. Suppose that $g(x) > g(d)$, and look at the last highest point between $x$ and $d$.
+++
Let $y$ be the last point in $[x, d]$ at which $g$ is as large as possible there. By assumption $y < d$. So $y$ lies in the shade, and something higher stands to its right. By the choice of $y$ it stands beyond $d$. It is higher than $g(y)$ and so higher than $g(d)$. But then $d$ would lie in the shade too, and $d$ is an end of the shade. So $g(x) \le g(d)$ for all $x$ in the interval, and also at the limit $c$.
:::

(That the shade is open is clear: if something is higher than you, this is still so after a very small step.)

Now let $f$ be continuous, and suppose that it never goes down. A point $x$ is *steep* if there are points $y > x$ [as close as you like][^upper] with $f(y) - f(x) > C(y - x)$. Tilt the picture: look at $g(x) = f(x) - Cx$.

[^upper]: In other words: the upper limit of the slopes to the right is larger than $C$, or it is equal to $C$ and reached from above.

:::pause
What does "steep" say about $g$? What does the lemma say about $f$ on an interval of shade?
+++
$f(y) - f(x) > C(y - x)$ says $g(y) > g(x)$. So the steep points lie in the shade. And on an interval $(c, d)$ of shade $g(c) \le g(d)$ says $f(d) - f(c) \ge C(d - c)$. So the intervals of shade have together at most the length $\frac{f(b) - f(a)}C$.
:::

So steep points are rare. In particular the points at which the slopes to the right are unbounded have length $0$, because $C$ is as large as you like.

::drills shade

::live ana-lebesgue/own-hills show=sun

## Two suns

Can a function be steep to the right and flat to the left, at many points at once? Let $0 < c < C$. Look at the points where slopes to the left below $c$ occur again and again, arbitrarily close, and slopes to the right above $C$ too. Call them *torn*.

Let the sun rise in the *left* over the hills $f(x) - cx$. The torn points lie in the shade. On each interval of this shade $f$ climbs *at most* $c$ times the length. In each of these intervals let the sun rise in the right over $f(x) - Cx$. The torn points lie in the shade again. This second shade has at most $\frac1C$ times the length that $f$ climbs there.

:::pause
By which factor is the second shade shorter than the first? What happens if you repeat both steps inside the second shade?
+++
The second shade has at most $\frac cC$ times the length of the first. After $m$ rounds the torn points lie in a set that has at most $\left(\frac cC\right)^m$ times the length of $[a, b]$. As $\frac cC < 1$, the torn points have the length $0$.
:::

Do this for all fractions $c < C$. These are countably many cases. So at almost every point all slopes to the right come down to at most the slopes to the left. Turn the picture by half a turn, and you get [the opposite][^turn]. So all four limits agree.

[^turn]: The function $-f(-x)$ never goes down either. Left and right are exchanged for it, and slopes stay the same.

:::atom ana.lebesgue.monotone | Increasing functions have a derivative
(Lebesgue) Let $f$ be continuous on $[a, b]$, with $f(x) \le f(y)$ for $x \le y$. At almost every point the derivative $f'(x)$ exists and is finite. Moreover

$$\int_a^bf'(x)\,dx \le f(b) - f(a) .$$
:::

The inequality comes from [the lemma of the lost area][^fatou]. Take the slopes over steps of length $\frac1m$. Their integrals are at most $f(b) - f(a)$, if one lets $f$ stay constant after $b$. In the limit area can be lost, but none can be won. The staircase loses all of it.

[^fatou]: For functions that are never negative the integral of the limit is not larger than the lower limit of the integrals. [What are the three theorems?](/read/dev.ana.measure.dominated.moving-block)

## Growth as a measure

Now the second question. For which functions is there equality?

Let $f$ be continuous, and suppose that it never goes down. For a Borel set $B$ in $[a, b]$ let $\nu(B)$ be the growth of $f$ over $B$. For an interval this is the difference of the values at its ends. In general it is the length of the set of heights that $f$ reaches over $B$. This is a finite measure.

:::pause
Suppose that $f(x) = f(a) + \int_a^xh(t)\,dt$ with an integrable $h \ge 0$. What is $h$ for the measure $\nu$? Which condition on $\nu$ is enough for such an $h$ to exist?
+++
$h$ is a density of $\nu$ for the length. And [such a density exists][^rn] exactly if $\nu(B) = 0$ for each Borel set $B$ of length $0$. So the condition is: *over a set of length $0$ the function does not grow.*
:::

[^rn]: [When has one measure a density for another?](/read/dev.ana.measure.radon-nikodym.which-coin) The density is the limit of $\nu$ of small intervals divided by their lengths, at almost every point. So here it is the slope.

The staircase violates it in the worst way. Now a set of length $0$ can be covered by countably many disjoint open intervals whose total length is as small as you like. So one can also state the condition with intervals. Then it makes sense for functions that go up and down.

:::atom ana.lebesgue.absolutely-continuous | The fundamental theorem for the Lebesgue integral
For $f : [a, b] \to \mathbb R$ the following are equivalent.

- $f$ is *absolutely continuous*: for each $\varepsilon > 0$ there is $\delta > 0$ such that over any finitely many disjoint intervals of total length at most $\delta$ the absolute changes of $f$ add up to at most $\varepsilon$.
- There is an integrable $h$ with $f(x) = f(a) + \int_a^xh(t)\,dt$ for all $x$.

In this case $f'(x)$ exists and is equal to $h(x)$ at almost every $x$.
:::

:::recall guess
What is missing is that small sets carry little growth. For ordinary continuity one interval of length $\delta$ must not carry much. Here it may be cut into any finite number of pieces, and they may be spread over the whole of $[a, b]$.
:::

:::pause
Show directly that the staircase is not absolutely continuous. And show that a function with $|f(x) - f(y)| \le L|x - y|$ for all $x, y$, with a fixed number $L > 0$, is absolutely continuous.
+++
After $n$ rounds there are $2^n$ intervals of the total length $\left(\frac23\right)^n$, and over them the staircase climbs the whole height $1$. So for $\varepsilon = \frac12$ no $\delta$ works. In the second case the changes add up to at most $L$ times the total length, so $\delta = \frac\varepsilon L$ is enough.
:::

::drills recover

## Up and down

What about a function that goes up and down? Think of [a hiker][^hiker]. Let $f(x)$ be the height at the time $x$. Let $V(x)$ be the length of the way travelled up and down until then. This is the least upper bound of the sums $\sum|f(x_i) - f(x_{i - 1})|$ over all divisions of $[a, x]$.

[^hiker]: ![hiker]
  The solid line is the height, the dashed one the way travelled up and down so far. The way never decreases, and neither does the way minus the height.

:::pause
Suppose that $V(b)$ is finite. Write $f$ as a difference of two functions that never go down.
+++
$V$ never goes down. And $V - f$ never goes down either, for between two times the height cannot grow by more than the way travelled between them. So $f = V - (V - f)$.
:::

:::atom ana.density.variation | Functions that travel a finite way
(Jordan) A function on $[a, b]$ has a finite *variation* $V(b)$ exactly if it is the difference of two functions that never go down. If it is also continuous, it has a finite derivative at almost every point, and $\int_a^b|f'(x)|\,dx \le V(b)$.
:::

::live ana-lebesgue/own-hills show=way

An absolutely continuous function has finite variation, and $V$ is absolutely continuous too. So the theorem above for functions that go up and down follows from the case of growth.

And is a slope at *every* point enough? No. Let $f(x) = x^2\sin\frac1{x^2}$ for $0 < x \le 1$ and $f(0) = 0$. At $0$ the slope is $0$, because $|f(x)| \le x^2$. But at the points with $\frac1{x^2} = \pi k + \frac\pi2$ the function is $x^2$ or $-x^2$, in turn. So it travels more than $\frac1{\pi(k + 1)}$ between two of them, and the sum of these numbers is infinite. This function has a finite slope everywhere and an infinite way. Its slope is not integrable, so it cannot be the integral of it.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A continuous function that never goes down has a slope at almost every point. But the slope may miss growth that sits on a set of length $0$.
- The rising sun turns steep points into disjoint intervals, and on disjoint intervals a function cannot climb more than its whole height.
- A function is the integral of its derivative exactly if it is absolutely continuous: any finitely many disjoint intervals with a small total length carry little change.
- A function with finite variation is a difference of two functions that never go down: the way, and the way minus the position.
:::

:::write proof proof | From memory
Let $f$ be continuous on $[0, 1]$ and never go down, with $f(0) = 0$ and $f(1) = 1$. Let $C > 0$. Let $S$ be the set of all $x$ in $(0, 1)$ for which there is $y$ in $(x, 1]$ with $f(y) - f(x) > C(y - x)$. Show with the rising sun lemma that the length of $S$ is at most $\frac1C$.
+++ hint
For which function are the points of $S$ the points in the shade?
+++
Let $g(x) = f(x) - Cx$. The condition says $g(y) > g(x)$. So $S$ is the set of the points in the shade for $g$. By the lemma it is a union of disjoint open intervals $(c_k, d_k)$ with $g(c_k) \le g(d_k)$, that is, $C(d_k - c_k) \le f(d_k) - f(c_k)$. For any finitely many of them the right sides add up to at most $f(1) - f(0) = 1$, as the intervals are disjoint and $f$ never goes down. So the sum of all lengths $d_k - c_k$ is at most $\frac1C$.
:::

## Problems

:::write length proof | How long is the staircase?
The length of a graph is the least upper bound of the lengths of the polygons with corners on it, from the left end to the right end, with the corners in order. Show that the graph of the staircase has the length $2$. Compare this with $\int_0^1\sqrt{1 + f'(x)^2}\,dx$.
+++ hint
For the upper bound use that a side of a triangle is not longer than the other two together. For the lower bound take the ends of all gaps after $n$ rounds as corners.
+++
A side of the polygon that goes $p$ to the right and $q$ up has a length of at most $p + q$. All $p$ add up to $1$ and all $q$ too, so the length is at most $2$. Now take $0$, $1$ and the ends of the gaps of the first $n$ rounds. Over the gaps the sides are horizontal and have together the length $1 - \left(\frac23\right)^n$. The other sides climb the whole height $1$, and each is at least as long as its climb. So the length is at least $2 - \left(\frac23\right)^n$ for each $n$. The integral is $1$, since $f' = 0$ almost everywhere. The formula for the length of a graph loses here all that climbs.
:::

:::write strictly proof | No flat piece at all
Find a continuous function on $[0, 1]$ with $f(x) < f(y)$ for all $x < y$ whose slope is $0$ at almost every point.
+++ hint
Put a small staircase over each interval with fractions as ends, and add them all up. Look at the growth as a measure.
+++
Write the intervals $[p, q]$ in $[0, 1]$ with $p < q$ and fractions as ends in a list. Let $f_k$ be $0$ to the left of the $k$-th interval, the staircase squeezed onto this interval, and $1$ to the right of it. Let $f = \sum_k2^{-k}f_k$. The series converges uniformly, so $f$ is continuous. For $x < y$ there is an interval of the list between $x$ and $y$, so $f(x) < f(y)$, since no summand goes down. The growth of $f_k$ is a measure that lives on a set of length $0$. So the growth $\nu = \sum2^{-k}\nu_k$ lives on the union of these sets, which has the length $0$ too. By the theorem on small balls $\frac{\nu((x - r, x + r))}{2r}$ tends to $0$ at almost every $x$. For $0 < |t| < r$ we have $\left|\frac{f(x + t) - f(x)}t\right| \le \frac{\nu((x - r, x + r))}{|t|}$. With $r = 2|t|$ this tends to $0$.
:::
