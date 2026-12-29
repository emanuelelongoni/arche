---
id: dev.ana.lebesgue.absolutely-continuous.level-staircase
title: When is a function the integral of its derivative?
status: draft
commission: the reading "when-function-integral-derivative" of the inquiry "averages" in docs/proposals/levels
checks: dev.ana.lebesgue.absolutely-continuous.level-staircase/checks/
mathematics: dev.ana.lebesgue.absolutely-continuous.level-staircase/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

There is a staircase that rises from $0$ to $1$ and has no step. Nowhere does it jump. And yet it is level almost everywhere: its level pieces have together the length $1$, and the whole staircase is only $1$ wide.

Somebody walks along it. They are on level ground all the time, except for a set of moments of length zero. At the end they stand one metre higher.

:::write guess line
How can this be? When did they go up?
:::

::live ana-averages/stairs

## A staircase from digits

Start with the straight ramp from $(0, 0)$ to $(1, 1)$. Replace it by two ramps of half the height, on the first and on the last third, with [a level piece][^steps] between them. Do the same with each ramp, and so on. After $n$ rounds the function changes by at most $2^{-n}$ in the next round. So these functions converge uniformly, and the limit $f$ is continuous.

[^steps]: ![steps]
  The first three rounds. The level pieces stay where they are from then on.

The level pieces are the gaps of Cantor’s set. In round $n$ there are $2^{n-1}$ new ones of the length $3^{-n}$. Together all of them have the length

$$\frac13 + \frac29 + \frac4{27} + \cdots = 1 .$$

:::pause
Find the value $f(x)$ from the digits of $x$ in base three, first for a number $x$ that has only the digits $0$ and $2$. What is $f\left(\frac14\right)$?
+++
The first digit says in which third $x$ lies. In the first third the value is less than $\frac12$ or equal, in the last third it is at least $\frac12$. So a $0$ becomes the first digit $0$ in base two, and a $2$ becomes a $1$. Then the picture repeats itself on a smaller scale. So replace each $2$ by $1$, and read the result in base two.

In base three $\frac14 = 0.020202\dots$ So $f\left(\frac14\right)$ is $0.010101\dots$ in base two, and this is $\frac14 + \frac1{16} + \cdots = \frac13$.

If a digit $1$ occurs, $x$ lies in a gap or at its edge. There $f$ has the value of the left end of the gap.
:::

At each point of a gap the slope is $0$. So $f'(x) = 0$ for almost every $x$, and

$$\int_0^1 f'(x)\,dx = 0, \qquad f(1) - f(0) = 1 .$$

:::atom ana.lebesgue.false-staircase | A false conclusion
Let $f$ be continuous and increasing on $[0, 1]$. *Then $f(1) - f(0) = \int_0^1f'(x)\,dx$.* This is false.
:::

If the slope were $0$ at *every* point, the function [would be constant](/read/dev.ana.deriv.sign.under-your-feet). Only one word has been changed, *almost*. A set of length $0$ can do all the work.

::drills digits

## Is there a slope at all?

Before we ask what the slope tells, let us ask whether there is one. Could a continuous increasing function have no slope on a set of positive length?

To see where a function is steep, one lets the sun shine. Think of the graph of a continuous function $g$ on $[a, b]$ as hills, and let the sun rise far away on the right, with horizontal rays. A point lies [in the shade][^sun] if somewhere to the right of it the ground is higher.

[^sun]: ![sun]
  The sun shines from the right. The shaded valleys lie in the shadow of a hill farther to the right.

:::atom ana.lebesgue.rising-sun | The rising sun
Let $g$ be continuous on $[a, b]$. The points of $(a, b)$ in the shade form countably many disjoint open intervals $(a_k, b_k)$, and $g(a_k) \le g(b_k)$ for each of them.
:::

:::pause
Prove it. Why is the set open? Suppose that $g(x) > g(b_k)$ for some $x$ in $(a_k, b_k)$, and look at the last point $z$ of $[x, b_k]$ with $g(z) \ge g(x)$.
+++
If $g(y) > g(x)$ for some $y > x$, then the same $y$ serves for all points near $x$, since $g$ is continuous. So the set is open, and an open set on the line is a union of countably many disjoint open intervals.

Suppose that $g(x) > g(b_k)$ with $x \in (a_k, b_k)$. The last point $z$ in $[x, b_k]$ with $g(z) \ge g(x)$ is not $b_k$, so it lies in the shade. So there is $y > z$ with $g(y) > g(z) \ge g(x)$. This $y$ is not in $(z, b_k]$, by the choice of $z$. So $y > b_k$ and $g(y) > g(x) > g(b_k)$. Then $b_k$ would be in the shade too, or $b_k = b$ and there is no such $y$. Both are impossible: $b_k$ is the end of an interval of the shade and does not belong to it. So $g(x) \le g(b_k)$ for all $x$ in the interval. Let $x \to a_k$.
:::

What does this say about slopes? Let $f$ be continuous and increasing, and let $C > 0$. Look at $g(x) = f(x) - Cx$. If $f$ rises from $x$ to some $y > x$ at more than the rate $C$, then $g(y) > g(x)$, and $x$ lies in the shade of $g$.

::live ana-averages/sun

:::pause
The steep points lie in the intervals $(a_k, b_k)$. How long can these be together?
+++
From $g(a_k) \le g(b_k)$ we get $C(b_k - a_k) \le f(b_k) - f(a_k)$. The intervals are disjoint and $f$ is increasing, so the right sides add up to at most $f(b) - f(a)$. So the total length is at most
$$\frac{f(b) - f(a)}C .$$
This is the inequality for disjoint balls again, in another dress.
:::

So the points with an infinite slope to the right have length $0$: take $C$ larger and larger. And if the slopes at $x$ do not settle down, then there are two numbers $c < C$ such that the function is flatter than $c$ again and again on the one side, and steeper than $C$ again and again on the other. Let the flat side be the left one, since the other case is the mirror image. The flat points lie in the shade of $f(x) - cx$ when the sun shines from the left. In each of these intervals the steep points lie in the shade from the right. Together the second intervals have at most $\frac cC$ of the length of the first. Now repeat this inside of them, again and again. What remains is a set of length $0$.

:::atom ana.lebesgue.monotone | Slopes almost everywhere
Let $f$ be continuous and increasing on $[a, b]$. Then $f$ has a finite slope at almost every point, and
$$\int_a^bf'(x)\,dx \le f(b) - f(a) .$$
:::

The slope never tells too much, but it can tell too little. In the staircase it tells nothing.

::drills shade

## Growth as a measure

When does the slope tell the whole story? Let us look at the growth of $f$ not from point to point but from set to set. For a continuous increasing $f$ [there is a measure][^growth] $\nu$ on $[a, b]$ with

$$\nu([c, d]) = f(d) - f(c) .$$

[^growth]: Choose a height $t$ evenly between $f(a)$ and $f(b)$, and look at the first place where $f$ reaches it. Then $\nu(B)$ is the length of the set of those $t$ whose place lies in $B$.

It says how much growth happens on a set. If $f$ is the integral of a function $g$, then $g$ is a density of $\nu$ for the length. And we know [when there is a density](/read/dev.ana.density.decomposition.one-of-two-coins): exactly if $\nu$ gives nothing to sets of length $0$. The staircase violates this. Cantor’s set has the length $0$, and all the growth happens on it.

One can say the condition without measures.

:::atom ana.lebesgue.absolutely-continuous | Absolutely continuous
For a function $f$ on $[a, b]$ the following are equivalent.

(1) $f$ is **absolutely continuous**: for every $\varepsilon > 0$ there is $\delta > 0$ such that $\sum|f(y_k) - f(x_k)| \le \varepsilon$ for all finitely many disjoint intervals $(x_k, y_k)$ in $[a, b]$ with the total length at most $\delta$.

(2) There is an integrable function $g$ with $f(x) = f(a) + \int_a^xg(t)\,dt$ for all $x$.

Then $f'(x) = g(x)$ for almost every $x$.
:::

With a single interval, (1) says that $f$ is uniformly continuous. With many intervals it says more. They may lie wherever the function is steepest.

:::pause
Show that the staircase is not absolutely continuous. Then show for an increasing $f$ that (1) implies (2).
+++
For the staircase take the $2^n$ intervals of round $n$ that remain. Their total length is $\left(\frac23\right)^n$, which is as small as we like, but the changes add up to $1$.

Now let $f$ be increasing with (1). Let $B$ be a set of length $0$, and let $\varepsilon > 0$. Take $\delta$ from (1). There is an open set $O$ around $B$ that is shorter than $\delta$. It consists of disjoint intervals. The growth on finitely many of them is at most $\varepsilon$, so it is at most $\varepsilon$ on all of them. So $\nu(B) \le \varepsilon$, for each $\varepsilon$, and $\nu(B) = 0$. By the theorem of Radon and Nikodym $\nu$ has a density $g$. This is (2), with $[a, x]$ as the set.
:::

That $g$ is the slope almost everywhere, we know from [small averages](/read/dev.ana.lebesgue.differentiation.grain-of-dust): the slope of $f$ over a short interval is the average of $g$ on it. (The interval has $x$ at its end and not in its middle, but it is half of one around $x$. This is enough, as we shall see at the end.)

So every continuous increasing function is a sum of two: the integral of its slope, and a rest that has the slope $0$ almost everywhere and grows on a set of length $0$.

## Up and down

What about functions that go up and down? Think of a hiker. Let $f(x)$ be the height after $x$ hours. The *way in height* until $x$, up and down added, is the least upper bound of the sums

$$\sum|f(x_i) - f(x_{i-1})|$$

for all divisions of $[a, x]$, or infinite. It is called the **variation**.

:::pause
Suppose that the variation $V(x)$ until $x$ is finite. Write $f$ as a difference of two increasing functions.
+++
$V$ is increasing. And $V - f$ is increasing too: between $x$ and $y$ the height grows by at most the way travelled, $f(y) - f(x) \le V(y) - V(x)$. So $f = V - (V - f)$.
:::

:::atom ana.density.variation | Finite variation
A function on $[a, b]$ has finite variation if and only if it is a difference of two increasing functions. If it is also continuous, it has a slope at almost every point, and $\int|f'|$ is at most its variation.
:::

A continuous function need not have finite variation, not even if it has a slope at every point. Take $f(x) = x^2\sin\frac1{x^2}$ with $f(0) = 0$. [Near $0$ it goes up and down][^wild] infinitely often, and the ways add up to infinity. So its slope exists everywhere, but it is not integrable, and $f$ is not the integral of its derivative in our sense.

[^wild]: ![wild]
  The graph of $x^2\sin\frac1{x^2}$ stays between two parabolas. There are so many waves that their heights add up to infinity.

An absolutely continuous function has finite variation: divide $[a, b]$ into finitely many intervals shorter than the $\delta$ that belongs to $\varepsilon = 1$. On each of them the variation is at most $1$.

::drills which-kind

:::recall guess
This was your guess about the walk.
:::

:::write whole-proof proof | From nothing on null sets to the slope, with nothing in front of you
Let $g$ be integrable on $[a, b]$ and $f(x) = f(a) + \int_a^xg(t)\,dt$. Show that $f$ is absolutely continuous, and that $f'(x) = g(x)$ for almost every $x$. You may use that the averages of $|g(t) - g(x)|$ over $(x - r, x + r)$ tend to $0$ at almost every $x$.
+++ hint
For the first part cut $g$ off at a large height.
+++
Let $\varepsilon > 0$. For $m = 1, 2, \dots$ let $E_m$ be the set where $|g| > m$. The functions $|g|\,1_{E_m}$ are bounded by $|g|$ and tend to $0$ almost everywhere. So [their integrals tend to $0$](/atom/ana.measure.dominated). Choose $m$ with $\int_{E_m}|g| \le \frac\varepsilon2$, and let $\delta = \frac\varepsilon{2m}$. For disjoint intervals $(x_k, y_k)$ with the union $B$ and the total length at most $\delta$
$$\sum|f(y_k) - f(x_k)| \le \int_B|g| \le \int_{E_m}|g| + m|B| \le \varepsilon .$$

Now let $a < x < b$ be a point with the property that we may use. For small $h > 0$
$$\left|\frac{f(x + h) - f(x)}h - g(x)\right| = \left|\frac1h\int_x^{x+h}(g(t) - g(x))\,dt\right| \le 2 \cdot \frac1{2h}\int_{x-h}^{x+h}|g(t) - g(x)|\,dt ,$$
and this tends to $0$. The same holds for $h < 0$. So $f'(x) = g(x)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The staircase is continuous, has the slope $0$ almost everywhere, and rises from $0$ to $1$. All its growth happens on a set of length $0$.
- Each continuous increasing function has a slope almost everywhere. The integral of the slope is at most the growth.
- It is equal to the growth exactly if the function is absolutely continuous: small total length allows only a small sum of changes.
- The sun from the right finds the steep points, and shows that they fill little room.
- A function has finite variation exactly if it is the difference of two increasing ones.
:::

## Problems

:::write lipschitz proof | Functions with a bounded slope
(a) Let $|f(x) - f(y)| \le L|x - y|$ for all $x, y \in [a, b]$. Show that $f$ is absolutely continuous.

(b) Conversely let $f$ be absolutely continuous with $|f'(x)| \le L$ at almost every $x$. Show that $|f(x) - f(y)| \le L|x - y|$ for all $x$ and $y$.

(c) Does (b) hold if $f$ is only continuous with $|f'| \le L$ almost everywhere? Is $\sqrt x$ on $[0, 1]$ absolutely continuous?
+++ hint
For (b) use the integral. For (c) you know a function.
+++
(a) For $\varepsilon > 0$ take $\delta = \frac\varepsilon{L + 1}$. Then $\sum|f(y_k) - f(x_k)| \le L\sum(y_k - x_k) \le \varepsilon$.

(b) For $x < y$ we have $f(y) - f(x) = \int_x^yf'(t)\,dt$, and the integral is at most $L(y - x)$ in absolute value.

(c) No: the staircase has $f' = 0$ almost everywhere, and it is not constant. The function $\sqrt x$ is absolutely continuous, although its slope is not bounded: $\sqrt x = \int_0^x\frac{dt}{2\sqrt t}$, and $\frac1{2\sqrt t}$ is integrable on $[0, 1]$.
:::

:::write parts proof | Integration by parts
Let $f$ and $g$ be absolutely continuous on $[a, b]$. Show that $fg$ is absolutely continuous and that
$$\int_a^bf'g = f(b)g(b) - f(a)g(a) - \int_a^bfg' .$$
Does the formula hold for the staircase $f$ and $g(x) = x$, with $f'$ taken almost everywhere?
+++ hint
$f(y)g(y) - f(x)g(x) = f(y)(g(y) - g(x)) + g(x)(f(y) - f(x))$.
+++
Both functions are continuous, so there is $M$ with $|f| \le M$ and $|g| \le M$. By the hint
$$\sum|f(y_k)g(y_k) - f(x_k)g(x_k)| \le M\sum|g(y_k) - g(x_k)| + M\sum|f(y_k) - f(x_k)| .$$
If the total length is small, both sums are small. So $fg$ is absolutely continuous, and it is the integral of its derivative. At almost every point both $f$ and $g$ have a slope, and there $(fg)' = f'g + fg'$. Integrate.

For the staircase the left side is $0$. On the right we have $1 - \int_0^1f(x)\,dx$. By the symmetry $f(1 - x) = 1 - f(x)$ this integral is $\frac12$. So the right side is $\frac12$, and the formula fails.
:::

:::write curve-length proof | The length of the staircase
The length of the graph of a function $f$ on $[0, 1]$ is the least upper bound of the lengths of the polygons with corners on the graph. Show that the graph of a continuous increasing function from $(0, 0)$ to $(1, 1)$ has at most the length $2$, and that the staircase has the length $2$. Show that the length is less than $2$ if $f$ is absolutely continuous.
+++ hint
Each side of a polygon is at most as long as its horizontal and its vertical part together. For the last part look at $f'$ on a set where it is neither $0$ nor large.
+++
A side from $(x, f(x))$ to $(y, f(y))$ has at most the length $(y - x) + (f(y) - f(x))$. The sum over a division of $[0, 1]$ is $1 + 1$.

For the staircase take the ends of the $2^n$ intervals of round $n$. Their total length is $\left(\frac23\right)^n$, so the level sides between them have the length $1 - \left(\frac23\right)^n$. On the intervals the function rises by $1$ altogether, so the sides over them have together at least the length $1$. So the length of the graph is at least $2 - \left(\frac23\right)^n$ for each $n$.

Let $f$ be absolutely continuous. Then $\int_0^1f' = 1$, so $f' > 0$ on a set of positive length. For a side from $x$ to $y$ with $s = y - x$ and $t = f(y) - f(x) = \int_x^yf'$ we have
$$\sqrt{s^2 + t^2} = \left|\int_x^y(1, f')\right| \le \int_x^y\sqrt{1 + f'^2} .$$
So the length is at most $\int_0^1\sqrt{1 + f'^2}$. Here $\sqrt{1 + f'^2} \le 1 + f'$, with the sign $<$ where $f' > 0$. So the integral is less than $\int_0^1(1 + f') = 2$.
:::
