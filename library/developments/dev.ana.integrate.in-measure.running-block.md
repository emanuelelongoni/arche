---
id: dev.ana.integrate.in-measure.running-block
title: What fills the gaps between functions?
status: draft
commission: the reading "what-fills-gaps-between-functions" of the inquiry "limit-integral" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.integrate.in-measure.running-block/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A block of height $1$ [runs over the interval][^rounds] $[0, 1]$, again and again. In the first round it is as long as the whole interval. In the second round it is half as long and needs two steps, first left, then right. In the third round it is a quarter as long and needs four steps. And so on.

[^rounds]: ![rounds]
  Four rounds. In each of them the block passes over the marked point.

Its area is $1$, then twice $\frac12$, then four times $\frac14$, and it tends to $0$. The block fades away. Now stand at one point of the interval and wait.

:::pause
You write down $1$ if the block is over you, and $0$ if not. What does your list look like? Does it have a limit?
+++
In every round the block passes over each point. So your list contains the number $1$ again and again, for ever. From the third round on there is in each round also a step in which the block is not over you, so $0$ occurs for ever too. The list has no limit, *at no point of the interval*.
:::

The functions become small, and at no point do the values settle. So "to become small" has more than one meaning.

:::write guess line
Which meaning is the right one for functions, if one wants to calculate with limits? What do you think, and why?
:::

## Three ways to become small

Let $f_1, f_2, \dots$ be measurable functions on a space $X$ with a measure $\mu$, and let $f$ be measurable too. All values are real numbers. Here are three things that one can mean by "$f_n$ tends to $f$".

- *At almost every point.* The numbers $f_n(x)$ tend to $f(x)$, for all $x$ outside a set of size $0$.
- *In the mean.* The area between them, $\int|f_n - f|\,d\mu$, tends to $0$.
- *In measure.* For each $\varepsilon > 0$ the size of the set on which $f_n$ is wrong by more than $\varepsilon$ tends to $0$.

The running block tends to $0$ in the mean and in measure, and at no point. We know [other blocks][^blocks]. The block of height $n$ over $\left(0, \frac1n\right)$ tends to $0$ at every point and in measure, and its area is always $1$. On the line the block over $[n, n + 1]$ tends to $0$ at every point, and neither in the mean nor in measure.

[^blocks]: A block of area $1$ can escape upwards, to the side, or by becoming flat. [What are the three theorems?](/read/dev.ana.measure.dominated.moving-block)

:::pause
One of the three is weaker than the mean. Show that functions that tend to $f$ in the mean tend to $f$ in measure.
+++
On the set where $|f_n - f| > \varepsilon$ the area between the functions is at least $\varepsilon$ times the size of the set. So this size is at most $\frac1\varepsilon\int|f_n - f|\,d\mu$, and this tends to $0$.
:::

On a space of finite size, functions that tend to $f$ at almost every point [tend to $f$ in measure too][^late]. This is all. No other arrow between the three is true without a further condition.

[^late]: The points that are not yet good at the time $n$ form shrinking sets whose sizes tend to $0$. [How close is almost everywhere to everywhere?](/read/dev.ana.measure.egorov.stay-dry)

::drills senses

::live ana-integrate/own-block show=senses

## Jump from round to round

At no point do the values of the running block settle. That sounds hopeless. But why look at all steps? Look only at the first step of each round. There the block stands at the left end, over $[0, 1]$, $\left[0, \frac12\right]$, $\left[0, \frac14\right]$, and so on. At every point $x > 0$ it is gone after some time.

This was easy, since we know how the block moves. Suppose that somebody else moves it, and we only know that $f_n$ tends to $f$ in measure. Can one always leave out steps so that the rest settles at almost every point?

:::pause
You know how to make almost every point bad only finitely often: the sizes of the bad sets must have a finite sum. How do you choose the steps?
+++
Choose a step $n_1$ at which $f_{n_1}$ is wrong by more than $\frac12$ only on a set of size less than $\frac12$. Then choose a later step $n_2$ with an error of more than $\frac14$ only on a set of size less than $\frac14$, and so on. The sizes have a finite sum. So [almost every point][^bc] lies in only finitely many of these sets. From some $k$ on the error at this point is at most $\frac1{2^k}$, so it tends to $0$.
:::

[^bc]: If the sizes of sets have a finite sum, almost every point lies in only finitely many of them. [Late for ever?](/read/dev.ana.measure.egorov.stay-dry)

:::atom ana.integrate.in-measure | What the three have to do with each other
Let $f, f_1, f_2, \dots$ be measurable.

- If $\int|f_n - f|^p\,d\mu$ tends to $0$ for some $p$ with $1 \le p < \infty$, then $f_n$ tends to $f$ in measure.
- If $f_n$ tends to $f$ in measure, a part of the sequence tends to $f$ at almost every point.
- If $\mu(X)$ is finite and $f_n$ tends to $f$ at almost every point, then it does so in measure.
:::

So the running block is not an accident but the worst that can happen. If the functions tend to $f$ in the mean, then the values at the points may run about, but [a part of the sequence][^part] is calm.

[^part]: This is typical for analysis. A sequence of points in a bounded interval need not have a limit, but a part of it has. [What if points come closer and closer, and there is nothing where they should meet?](/read/dev.ana.near.nested.nowhere-to-meet)

## Gaps

Why should one work with the mean at all? Because it is a distance. For two continuous functions on $[0, 1]$ let the distance be the area between them,

$$\lVert f - g\rVert_1 = \int_0^1|f(x) - g(x)|\,dx .$$

With a distance one can ask for limits, and one would like the members of a sequence that come closer and closer *to each other* to have a limit. Do they?

:::pause
Let $r_n$ be $0$ on the left up to $\frac12$, then rise [on a ramp][^ramp] of width $\frac1{2n}$ to the height $1$, and stay there. How far apart are two of these functions? What could the limit be?
+++
Two of them differ only over the longer of the two ramps, by at most $1$. So $r_n$ and $r_m$ with $m \ge n$ have at most the distance $\frac1{2n}$. They come closer and closer to each other. In the mean they tend to the function that is $0$ up to $\frac12$ and $1$ after it. But this function jumps. No continuous function has the distance $0$ from it.
:::

[^ramp]: ![ramp]
  Steeper and steeper ramps. What they tend to is not continuous.

The continuous functions with this distance have gaps, just as the fractions have a gap where $\sqrt2$ should be. For the fractions one fills the gaps with new numbers. [One can always fill gaps][^complete], in an abstract way, with new points that nobody has seen. Here we would like to see them. What are the points between the functions?

[^complete]: Each space with a distance lies in one without gaps. [Can what is missing be added?](/read/dev.ana.near.completion.the-horizon)

They are functions, if one takes the integral that [cuts the values][^lebesgue]. Take all measurable functions $f$ on $X$ for which $\int|f|\,d\mu$ is finite.

[^lebesgue]: [What if one cuts the values and not the domain?](/read/dev.ana.measure.monotone.sorted-coins)

There is one flaw. Two such functions can have the distance $0$ without being the same: they may differ on a set of size $0$. So one has to [count them as one][^class].

[^class]: As with numbers that count as one if their difference is a multiple of $n$. The functions that are $0$ almost everywhere form a subspace, and one divides by it.

Nothing hinders us from taking a power as well. Instead of the area one can take

$$\lVert f\rVert_p = \left(\int|f|^p\,d\mu\right)^{1/p}, \quad 1 \le p < \infty .$$

For $p = 2$ this is the length that belongs to [a scalar product][^two]. The space of all measurable functions with $\lVert f\rVert_p < \infty$, where functions that are equal almost everywhere count as one, is called $L^p$.

[^two]: For real functions it is $\int fg\,d\mu$, a sum of products over all points. [When does a distance come from a length?](/read/dev.ana.near.unit-ball.no-dents)

## No gap is left

:::atom ana.measure.lp | The space without gaps
Let $1 \le p < \infty$. Then $\lVert\cdot\rVert_p$ is a norm on $L^p$, and each sequence in $L^p$ whose members come closer and closer to each other has a limit in $L^p$.
:::

That it is a norm needs only [one inequality][^triangle]. Let us see why there are no gaps. The members come close to each other, but as the running block shows, at the points there may be no limits. So first be quick.

[^triangle]: The norm of a sum is at most the sum of the norms. For $p = 1$ this is clear. In general it follows from $t^p$ being convex. [The proof](/atom/ana.measure.lp.proof)

*Proof.* Choose a part of the sequence that comes together so fast that the distance from $f_n$ to $f_{n+1}$ is at most $\frac1{2^n}$. Each point $x$ now makes a walk, from $f_1(x)$ to $f_2(x)$ to $f_3(x)$, and so on. How long is its way? Let

$$G(x) = |f_1(x)| + |f_2(x) - f_1(x)| + |f_3(x) - f_2(x)| + \cdots$$

It may be infinite for some points. But the first terms of this sum have together a norm of at most $\lVert f_1\rVert_p + \frac12 + \frac14 + \cdots$, by the triangle inequality. [The sums grow][^grow], so $\int G^p\,d\mu$ is finite too. A function with a finite integral is finite at almost every point. *Almost every point has a walk of finite length*, and so it arrives somewhere. Call the place $f(x)$.

[^grow]: For growing measurable functions $\ge 0$ the integral of the limit is the limit of the integrals.

:::pause
We have a limit at almost every point. We need one in the norm. Use $G$ once more.
+++
We have $|f_n| \le G$ and $|f| \le G$ at almost every point. So $|f_n - f|^p \le (2G)^p$, and this is one integrable function for all $n$. By the theorem with an integrable roof $\int|f_n - f|^p\,d\mu$ tends to $0$.
:::

And the whole sequence? A part of it tends to $f$ in the norm, and its members come close to each other. So the late members are close to a late member of the part, and that one is close to $f$. $\blacksquare$

Where the values themselves have no limit, one follows a part of the sequence that hurries. This is the thought to keep.

:::pause
So the gap in the middle of the ramps is filled by the function that jumps at $\frac12$. What is its value *at* the point $\frac12$?
+++
The question has no meaning. The function that is $0$ there and the one that is $1$ there count as the same. This is the price: a point of $L^p$ on the line has integrals over intervals, and it can be large or small, but it has no value at a single point.
:::

## Have we taken too much?

We wanted to fill gaps, and we took *all* measurable functions with a finite norm, wild ones too. Perhaps there are more of them than gaps?

:::atom ana.measure.continuous-dense | Continuous functions come close to all
Let $\mu$ be a finite measure on the Borel sets of a metric space, $1 \le p < \infty$, and let $f$ be in $L^p$. For every $\varepsilon > 0$ there is a bounded continuous function $g$ with $\lVert f - g\rVert_p < \varepsilon$.
:::

:::pause
It is enough to do it for the function that is $1$ on a Borel set $A$ and $0$ elsewhere, for by sums of such functions one comes close to all others. Between which two sets does $A$ lie? Where may the continuous function rise from $0$ to $1$?
+++
There are a closed set $F$ in $A$ and an open set $U$ around $A$, and [what lies between them][^between] is as small as one likes. Take a continuous function that is $1$ on $F$ and $0$ outside $U$, with values from $0$ to $1$. If neither $F$ nor the complement of $U$ is empty, the quotient of the distance to the complement of $U$ and the sum of this distance and the distance to $F$ does it. It differs from the other function only between $F$ and $U$, and by at most $1$.
:::

[^between]: ![between]
  The set $A$, here an interval, and a continuous function that is $1$ on $F$ and $0$ outside $U$. [Why such sets exist](/read/dev.ana.measure.generator.four-boxes)

So on $[0, 1]$ every element of $L^p$ is a limit of continuous functions. Not one point of the new space is superfluous: it is what the continuous functions become if one fills their gaps. On the whole line the continuous functions that are $0$ outside some bounded interval [do the same][^line].

[^line]: Choose $R$ so large that little of $f$ lies outside $[-R, R]$. Approximate $f$ on $[-R - 1, R + 1]$, and multiply by a continuous function that is $1$ on $[-R, R]$, falls to $0$ on both sides, and is $0$ from $R + 1$ and $-R - 1$ on.

This is also a tool. If you want to prove something about all functions in $L^p$, prove it for continuous ones, where it is often easy, and then check that it passes to limits in the norm.

:::recall guess
There is no single right meaning. The mean gives a distance and a space without gaps, and this is what one calculates with. The points come back in the end, along a part of the sequence.
:::

::drills spaces

## Exactly when

One question is still open. If the functions tend to $f$ in measure, what is missing for the mean? On a space of finite size a block of a fixed area can no longer escape to the side or become flat, for there is no room. Only the way up is left. So forbid it: *the part of the area that stands above large heights must be small, for all functions at once*.

:::atom ana.integrate.exactly-when | What is missing
(Vitali) Let $\mu(X)$ be finite, let $f_1, f_2, \dots$ be integrable, and let $f_n$ tend to the measurable function $f$ in measure. Then the following two are equivalent.

1. $f$ is integrable, and $\int|f_n - f|\,d\mu$ tends to $0$.
2. For every $\varepsilon > 0$ there is a height $M$ such that for *all* $n$ the integral of $|f_n|$ over the points with $|f_n| > M$ is less than $\varepsilon$.
:::

:::pause
Why is condition 2 enough? [Cut all functions off][^cap] at the height $M$, up and down. What do you know about the functions that were cut, and what about the caps?
+++
The caps have an area less than $\varepsilon$, for each $f_n$. One can choose $M$ so large that this holds for $f$ too, for by the theorem of Fatou along a part of the sequence $f$ is integrable. The cut functions lie between $-M$ and $M$, and they tend to the cut function of $f$ in measure. Where they are wrong by at most $\varepsilon$, the area between them is at most $\varepsilon\,\mu(X)$. The other points form a set whose size tends to $0$, and there they are wrong by at most $2M$. So this area tends to $0$. Together $\int|f_n - f|\,d\mu$ is in the end smaller than $\varepsilon\,(3 + \mu(X))$.
:::

[^cap]: ![cap]
  Cut at the height $M$. What is below behaves well, and the cap is small, for all functions at once.

[The other direction][^conv] says that the condition is not only useful but necessary. For the block of height $n$ over $\left(0, \frac1n\right)$ it fails: above each height $M$ stands the whole area $1$, as soon as $n > M$. For the running block it holds with $M = 1$, since nothing is above the height $1$.

[^conv]: If $\int|f_n - f|\,d\mu$ is small, the large values of $f_n$ carry little more than those of $f$. And one function carries little on small sets. [The whole proof](/atom/ana.integrate.exactly-when.proof)

One integrable roof over all $|f_n|$ [is enough to keep the large values small][^roof], but it is not needed.

[^roof]: If $|f_n| \le g$, the part above $M$ lies over the points with $g > M$, and there $g$ has little area if $M$ is large. [Functions without a common roof](/atom/ana.integrate.exactly-when.proof) whose large values nevertheless carry little together stand at the end of the proof.

::drills caps

::live ana-integrate/own-block show=caps

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Functions can become small at almost every point, in the mean or in measure. The running block becomes small in the mean and settles at no point.
- From smallness in the mean or in measure one gets a part of the sequence that settles at almost every point. Choose it so fast that the sizes of the errors have a finite sum.
- The measurable functions with $\int|f|^p\,d\mu < \infty$ form a space without gaps, if functions that are equal almost everywhere count as one. The proof adds up the ways of the points.
- On $[0, 1]$ they are what fills the gaps between the continuous functions. So prove things for continuous functions first.
- On a space of finite size convergence in measure gives convergence in the mean exactly if the large values of all functions together carry little.
:::

:::write proof proof | From memory
Let $f_1, f_2, \dots$ be integrable functions on a space with a measure, with $\int|f_{n+1} - f_n|\,d\mu \le \frac1{2^n}$ for all $n$. Show that there is an integrable $f$ such that $f_n$ tends to $f$ at almost every point and in the mean.
+++ hint
How long is the way of a point $x$ from $f_1(x)$ to $f_2(x)$ to $f_3(x)$ and so on?
+++
Let $G = |f_1| + |f_2 - f_1| + |f_3 - f_2| + \cdots$ The sums of the first terms grow to $G$, and their integrals are at most $\int|f_1|\,d\mu + 1$. So $\int G\,d\mu$ is finite, and $G$ is finite at almost every point. There the series $f_1 + (f_2 - f_1) + (f_3 - f_2) + \cdots$ converges absolutely. Its sum is the limit $f$ of the $f_n$. Put $f = 0$ at the other points. At almost every point $|f| \le G$, so $f$ is integrable, and $|f_n - f| \le 2G$. As $2G$ is integrable and $|f_n - f|$ tends to $0$ at almost every point, $\int|f_n - f|\,d\mu$ tends to $0$.
:::

## Problems

:::write squares proof | From squares to areas
1. Let $\mu(X)$ be finite, and let $\int|f_n - f|^2\,d\mu$ tend to $0$. Show that $\int|f_n - f|\,d\mu$ tends to $0$.
2. Find functions on the line for which this is false.
+++ hint
For a number $h \ge 0$ and $\varepsilon > 0$ compare $h$ with $\varepsilon + \frac{h^2}\varepsilon$.
+++
1. If $h \le \varepsilon$, then $h \le \varepsilon + \frac{h^2}\varepsilon$. If $h > \varepsilon$, then $h < \frac{h^2}\varepsilon$, so it holds too. So $\int|f_n - f|\,d\mu \le \varepsilon\,\mu(X) + \frac1\varepsilon\int|f_n - f|^2\,d\mu$. For fixed $\varepsilon$ the last term tends to $0$. So the integrals are in the end smaller than $\varepsilon\,(\mu(X) + 1)$, for each $\varepsilon > 0$.
2. Let $f = 0$ and let $f_n$ be $\frac1n$ on $[0, n]$ and $0$ elsewhere. The integral of the square is $\frac1n$, and the area is $1$.
:::

:::write shift proof | A small shift changes little
Let $f$ be a real measurable function on the line with $\int|f(x)|\,dx < \infty$. Show that $\int|f(x + t) - f(x)|\,dx$ tends to $0$ when $t$ tends to $0$.
+++ hint
Begin with a continuous function that is $0$ outside a bounded interval.
+++
Let $\varepsilon > 0$. Take a continuous $g$ that is $0$ outside some interval $[-R, R]$, with $\int|f - g|\,dx < \varepsilon$. For $|t| \le 1$ the function $g(x + t) - g(x)$ is $0$ outside $[-R - 1, R + 1]$. A continuous function that is $0$ outside a bounded interval is uniformly continuous, so for small $t$ the difference is everywhere at most $\frac\varepsilon{2R + 2}$, and its area is at most $\varepsilon$. A shift does not change an integral. So $\int|f(x + t) - g(x + t)|\,dx < \varepsilon$ too. Together $\int|f(x + t) - f(x)|\,dx < 3\varepsilon$ for all small $t$. For a function that is $1$ on a set of finite length and $0$ elsewhere this says that a small shift changes the set only a little.
:::
