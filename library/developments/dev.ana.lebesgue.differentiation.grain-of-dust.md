---
id: dev.ana.lebesgue.differentiation.grain-of-dust
title: What do small averages say?
status: draft
commission: the reading "what-small-averages-say" of the inquiry "averages" in docs/proposals/levels
checks: dev.ana.lebesgue.differentiation.grain-of-dust/checks/
mathematics: dev.ana.lebesgue.differentiation.grain-of-dust/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take a stick of length $1$. Cut a piece of length $\frac14$ out of its middle, from each of the two remaining pieces a piece of length $\frac1{16}$, from each of the four that remain a piece of length $\frac1{64}$, and so on without end. What is left over is [dust](/read/dev.ana.length.dust.half-a-stick). No two grains hang together. And yet the dust has the length $\frac12$.

Stand on one of its grains and look around with a magnifying glass. You always see gaps, however strong the glass is.

:::write guess line
How much of what you see is dust, when the glass becomes stronger and stronger?
:::

::live ana-averages/dust

## At almost every grain

Let us calculate. After $n$ rounds there are $2^n$ equal pieces. Each has the length

$$\frac{1 + 2^{-n}}{2^{n+1}} ,$$

and they share the dust equally, so each contains the length $\frac1{2^{n+1}}$ of it.

:::pause
Which part of a piece is dust? What happens to this part for large $n$?
+++
The part is $\frac1{1 + 2^{-n}}$. It tends to $1$. After ten rounds more than $99.9$ percent of each piece is dust, although each piece has gaps everywhere.
:::

So the closer one looks, the less empty is the picture. This is strange, since at the first glance half of the stick was empty. The gaps that are still to come are too small to matter.

Not every grain sees this. Stand on a grain at [the edge of a gap][^edge]. Then half of the picture is the gap, as soon as the glass is strong enough, and it stays so. But there are only countably many gaps, so only countably many such grains. Together they have the length $0$.

[^edge]: ![edge]
  The dust near a grain at the edge of a gap, seen with stronger and stronger glasses. The left half stays empty.

Is this a property of this dust, which is so regular? Or is it so for every set?

## Averages

Let us ask a little more generally. Let $f$ be a function on $\mathbb R^n$ that is integrable on every ball. Let $B(x, r)$ be the ball around $x$ with the radius $r$, and $|B|$ the volume of a ball $B$. The *average* of $f$ on this ball is

$$\frac1{|B(x, r)|}\int_{B(x, r)} f .$$

For the function that is $1$ on the dust and $0$ elsewhere, this is the part of the picture that is dust. Do the averages tend to $f(x)$ for $r \to 0$?

:::pause
Suppose that $f$ is continuous at $x$. Show that they do.
+++
For each $\varepsilon > 0$ we have $|f(y) - f(x)| < \varepsilon$ for all $y$ in a small ball around $x$. So the average on this ball, and on each smaller one, differs from $f(x)$ by at most $\varepsilon$.
:::

:::atom ana.lebesgue.differentiation | Averages find the function
Let $f$ be a measurable function on $\mathbb R^n$ that is integrable on every ball. Then for almost every $x$ the averages of $f$ on $B(x, r)$ tend to $f(x)$ for $r \to 0$.

If $E$ is a Borel set, then at almost every point $x$ of $E$ the part of $B(x, r)$ that lies in $E$ tends to $1$, and at almost every other point it tends to $0$.
:::

*Almost every* means: all except for a set of volume $0$. The function may be as wild as one likes. It may be discontinuous at every point.

A set of half the length, as in the dust, could be spread evenly, one would think, so that every small interval is half full. The second part of the theorem says that this cannot be done. Under the magnifying glass there is no grey. Almost everywhere the picture becomes black or white.

::drills limits

## A tower, seen from its foot

How do we get from continuous functions to all? We know that [a continuous function $g$ comes as close to $f$ as we like in the mean](/atom/ana.measure.continuous-dense): on a large ball, the integral of $|f - g|$ is less than $\varepsilon$. Let $h$ be the difference $f - g$ on this ball, and $0$ elsewhere. For $g$ the claim is true. So if the averages of $|h|$ on small balls are small, we are done.

*The integral of $|h|$ is small, so its averages are small.* This is wrong.

:::pause
Let $h$ be a narrow high tower on the line, of width $w$ and height $\frac\varepsilon w$. How large is the average of $h$ on the interval of length $2w$ around a point of the tower?
+++
It is at least $\frac\varepsilon{2w}$, since the whole tower fits into the interval. For small $w$ this is as large as one likes.
:::

So the averages can be large. But they are large only [near the foot of the tower][^tower], and there is not much room there. This is the way out: not *the averages are small*, but *the averages are small except on a small set*.

[^tower]: ![tower]
  A narrow tower, and below it the set of points around which some interval has a large average.

Let $t > 0$. Call $x$ a *bad* point if there is some ball around $x$, large or small, on which the average of $|h|$ is larger than $t$. How large is the set of bad points?

:::write bad-guess line
Around each bad point there is a ball $B$ with $|B| < \frac1t\int_B|h|$. If these balls were disjoint, what would follow for their total volume?
:::

If they were disjoint, the integrals over them would add up to at most $\int|h|$. So their total volume would be at most $\frac1t\int|h|$. Disjoint balls cannot hold more than there is.

But the balls overlap, and one part of $h$ may be counted many times. We have to choose.

::live ana-averages/circles

:::pause
Finitely many balls are given. Find disjoint ones among them such that, if one makes these three times as large, they cover all the others. Try a greedy choice.
+++
Take the largest ball. Throw away all balls that meet it. Of those that are left take the largest again, and go on. The chosen balls are disjoint.

Let $B$ be a ball that was thrown away because of the chosen ball $C$. Then $B$ meets $C$, and [the radius of $B$ is not larger][^three]. So each point of $B$ has a distance of less than three times the radius of $C$ from the centre of $C$.
:::

[^three]: ![three]
  A ball that meets a larger one lies in the ball with the same centre as the larger one and three times its radius.

:::atom ana.lebesgue.vitali | Choose the largest
Let finitely many balls in a metric space be given. Some of them are disjoint, and the balls with the same centres and three times the radii cover all the given ones.
:::

And now the bound. In space three times the radius means $3^n$ times the volume. That is a price, but it is the same for every function.

:::atom ana.lebesgue.maximal | There are few bad points
Let $h$ be integrable on $\mathbb R^n$. For $t > 0$ the set of all points around which some ball has an average of $|h|$ larger than $t$ is open, and its volume is at most
$$\frac{3^n}t\int|h| .$$
:::

:::pause
Prove the bound. You may use that the set $G$ of bad points is open, and that an open set is filled up by an increasing sequence of closed bounded sets $K$.
+++
Let $K$ be a closed bounded part of $G$. The balls that belong to the points of $K$ cover it, and finitely many of them are enough, since $K$ is compact. Choose disjoint ones $B_1, \dots, B_m$ among these as above. Then
$$|K| \le \sum 3^n|B_i| \le \frac{3^n}t\sum\int_{B_i}|h| \le \frac{3^n}t\int|h| .$$
The bound does not depend on $K$. So it holds for $G$.
:::

::drills few-bad-points

## The theorem in five lines

Now we put things together. Let $R$ be a radius, and look at points $x$ with $|x| < R$. Let $\varepsilon > 0$, let $g$ be continuous with $\int_{|x| < R}|f - g| < \varepsilon$, and let $h$ be as above. We want to show that $|f(y) - f(x)|$ has a small average over $y$ in small balls around $x$.

:::pause
Bound $|f(y) - f(x)|$ by three terms. What do the averages of each term do? For how many $x$ can the limit be larger than $2t$?
+++
For $x$ and $y$ in the large ball
$$|f(y) - f(x)| \le |g(y) - g(x)| + |h(y)| + |h(x)| .$$
The averages of the first term tend to $0$, since $g$ is continuous. Those of the second are at most $t$, unless $x$ is bad. The third does not depend on $y$. It is at most $t$, except on a set of volume at most $\frac\varepsilon t$, for otherwise the integral of $|h|$ would be larger than $\varepsilon$.

So the averages of $|f(y) - f(x)|$ have an upper limit larger than $2t$ only for $x$ in a set of volume at most $\frac{(3^n + 1)\varepsilon}t$. This is true for each $\varepsilon > 0$. The set of these $x$ does not depend on $\varepsilon$, so its volume is $0$. Take $t = 1, \frac12, \frac13, \dots$ and $R = 1, 2, 3, \dots$ Countably many sets of volume $0$ have together the volume $0$.
:::

This way of proving is worth more than the theorem. *A claim is true for good functions. The good functions come close to all. And one inequality controls, for all radii at the same time, how much a small error can do.* In the same way one shows that averages over long times have limits, and many other things that hold almost everywhere.

One would like a stronger inequality: that the largest average has an integral that is at most a constant times $\int|h|$. This is false. For [a block of area $1$][^block] the largest average around a point at the distance $x$ is about $\frac1{2x}$, and the integral of this is infinite.

[^block]: For the function that is $1$ on $[0, 1]$ and $0$ elsewhere, the intervals around $x > 1$ must have at least the radius $x$ to contain the whole block. The average is then $\frac1{2x}$.

## What a crowded place is good for

A set of positive length can be full of gaps. But by the theorem there is a point around which it fills more than $99$ percent of some interval. There the set is almost an interval, and one can work with it.

:::atom ana.measure.steinhaus | All small differences
Let $A$ be a Borel set of real numbers with positive length. Then there is $\delta > 0$ such that each real number $t$ with $|t| < \delta$ is a difference $x - y$ of two numbers $x, y$ in $A$.
:::

:::pause
Prove it. Choose an interval $I$ of which $A$ fills more than $\frac34$, and look at $A$ and the shifted set $A + t$.
+++
Let $|t| < \frac12|I|$. The parts $A \cap I$ and $(A \cap I) + t$ both lie in an interval that is shorter than $\frac32|I|$. Each of them has more than the length $\frac34|I|$, together more than $\frac32|I|$. So they are not disjoint. A common point is $x = y + t$ with $x, y \in A$.
:::

So the differences of the grains of our dust fill a whole interval around $0$, although no two grains hang together.

::drills crowded

:::recall guess
This was your guess about the dust.
:::

:::write whole-proof proof | Few bad points, with nothing in front of you
Let $h$ be integrable on $\mathbb R^n$ and $t > 0$. Let $K$ be a closed bounded set such that around each point of $K$ there is an open ball $B$ with $\int_B|h| > t|B|$. Show that the volume of $K$ is at most $\frac{3^n}t\int|h|$.
+++ hint
First make the number of balls finite. Then choose greedily.
+++
The balls cover $K$, and $K$ is compact. So finitely many of them, $B_1, \dots, B_k$, cover $K$. Choose the largest one, and throw away all that meet it. Among those that are left choose the largest, throw away all that meet it, and so on until none is left. The chosen balls $C_1, \dots, C_m$ are disjoint.

Each $B_j$ is chosen itself or was thrown away because of a chosen ball $C_i$ with the centre $c$ and the radius $r$. In the second case the radius $s$ of $B_j$ is at most $r$, and there is a common point $p$. For $y \in B_j$ we have $|y - c| \le |y - p| + |p - c| < 2s + r \le 3r$. So the balls $3C_i$, with the same centres and three times the radii, cover $K$. Since $|3C_i| = 3^n|C_i|$ and the $C_i$ are disjoint,
$$|K| \le 3^n\sum_i|C_i| < \frac{3^n}t\sum_i\int_{C_i}|h| \le \frac{3^n}t\int|h| ,$$
if $K$ is not empty. If $K$ is empty, there is nothing to show.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- At almost every point the averages on small balls tend to the value there. Under the magnifying glass a set becomes full or empty at almost every point.
- A small integral does not make all averages small. It makes them small outside a small set.
- To choose among balls that overlap, take the largest, throw away what meets it, and repeat. Three times the radius covers the rest.
- From good functions to all: approximate, and control the error with one inequality for all radii at once.
- A set of positive length is almost an interval at some place. So its differences fill an interval around $0$.
:::

## Problems

:::write corner proof | A value at every point?
(a) For the function that is $1$ for $x > 0$ and $0$ for $x \le 0$ find the limit of the averages at $0$. Can one change the value at $0$ so that it is the limit at each point?

(b) Let $0 < c < 1$. Find a Borel set on the line for which the part of $E$ in the interval of length $2r$ around $0$ tends to $c$ for $r \to 0$.

(c) Find a Borel set for which this part has no limit at $0$.
+++ hint
For (b) and (c) build the set from short intervals between $2^{-k-1}$ and $2^{-k}$, on both sides alike.
+++
(a) Each interval around $0$ is half in the positive numbers, so all averages are $\frac12$. With the value $\frac12$ at $0$ the averages tend to the value everywhere, since at the other points the function is constant nearby.

(b) Divide each interval $(2^{-k-1}, 2^{-k}]$ into $k$ equal parts, and let $E$ contain in each part the left piece that makes up the share $c$. Do the same on the negative side, as a mirror image. For $2^{-k-1} < r \le 2^{-k}$ all complete parts up to $r$ have exactly the share $c$. The one incomplete part has at most the length $\frac{2^{-k-1}}k < \frac rk$. So the share of $E$ in $(-r, r)$ differs from $c$ by at most $\frac1k$, which tends to $0$.

(c) Let $E$ be the set of all $x$ with $4^{-k} < |x| \le 2 \cdot 4^{-k}$ for some integer $k \ge 0$. For $r = 2 \cdot 4^{-k}$ the interval $(0, r)$ contains the last piece of length $4^{-k}$, so the share is at least $\frac12$. It is
$$\frac{4^{-k}\left(1 + \frac14 + \frac1{16} + \cdots\right)}{2 \cdot 4^{-k}} = \frac23 .$$
For $r = 4^{-k}$ the share is $\frac{4^{-k-1} \cdot \frac43}{4^{-k}} = \frac13$. So there is no limit.
:::

:::write periods proof | Many periods
Let $E$ be a Borel set of real numbers, and suppose that $E + t = E$ for every rational number $t$. Show that $E$ or its complement has the length $0$. Is there such a set $E$ that is neither empty nor everything?
+++ hint
Suppose that both have positive length. Look at one crowded place of each with intervals of the same length.
+++
Suppose that both $E$ and its complement $E'$ have positive length. By the theorem there are points $x$ and $x'$ such that for all small $r$ the set $E$ fills more than $\frac34$ of $(x - r, x + r)$, and $E'$ fills more than $\frac34$ of $(x' - r, x' + r)$. Fix such an $r$. Choose a rational number $t$ with $|x + t - x'| < \frac r4$. Since $E + t = E$, the set $E$ fills more than $\frac34$ of the interval $J = (x + t - r, x + t + r)$, which has more than the length $\frac32r$. The interval $J' = (x' - r, x' + r)$ contains more than $\frac32r$ of $E'$. Both intervals lie in one interval of length less than $2r + \frac r4 < 3r$. But $E$ and $E'$ are disjoint and would need more than $3r$ in it. This is a contradiction.

The rational numbers are an example of a set that is neither empty nor everything. It has the length $0$.
:::

:::write weak-only proof | The largest average is not integrable
Let $h$ be an integrable function on the line with $\int|h| > 0$. For each $x$ let $M(x)$ be the least upper bound of the averages of $|h|$ over all intervals $(x - r, x + r)$. Show that $M$ is not integrable. Show that nevertheless $\int_G \sqrt{M} < \infty$ for each Borel set $G$ of finite length.
+++ hint
For the first part take an interval $(-R, R)$ that contains half of the mass. For the second, how long is the set where $\sqrt M > s$?
+++
Let $m = \int|h|$. There is $R \geq 1$ with $\int_{-R}^R|h| \ge \frac m2$. For $|x| > R$ the interval around $x$ with the radius $2|x|$ contains $(-R, R)$. So $M(x) \ge \frac1{4|x|} \cdot \frac m2$, and the integral of $\frac m{8|x|}$ over $|x| > R$ is infinite.

For the second part let $\ell$ be the length of $G$. The points of $G$ with $\sqrt{M} > s$ have at most the length $\ell$, and for $s > 0$ also at most $\frac{3m}{s^2}$. The integral of a function $u \ge 0$ is the integral of the length of $\{u > s\}$ over all $s > 0$. So
$$\int_G\sqrt M \le \int_0^1\ell\,ds + \int_1^\infty\frac{3m}{s^2}\,ds = \ell + 3m .$$
:::
