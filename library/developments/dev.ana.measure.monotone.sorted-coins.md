---
id: dev.ana.measure.monotone.sorted-coins
title: What if one cuts the values and not the domain?
status: draft
commission: the reading "what-if-one-cuts-the-values" of the inquiry "limit-integral" in docs/proposals/levels, written in the lane "c2" of issue 1645
checks: dev.ana.measure.monotone.sorted-coins/checks/
mathematics: dev.ana.measure.monotone.sorted-coins/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Empty your purse on the table and count the money. One person takes the coins as they lie there, from left to right, and adds: two cents, ten, two, fifty, two, two, ten, and so on. Another person first sorts them. Seven coins of two cents, three of ten, one of fifty: $7 \cdot 2 + 3 \cdot 10 + 1 \cdot 50 = 94$.

Both find the same amount. For a purse it is a matter of taste. But an integral is also a sum of very many values, and there the first person can get lost, while the second one still finds the answer.

Here is a case. Take [the dust][^dust], and let the function $d$ have the value $1$ at every grain of dust and $0$ at all other points of $[0, 1]$.

[^dust]: From a stick of length $1$ one cuts the middle $\frac14$, then the middle $\frac1{16}$ of each of the two parts, then $\frac1{64}$ of each of the four, and so on. What remains contains no interval of positive length and has the length $\frac12$. [What is length for a complicated set?](/read/dev.ana.length.dust.half-a-stick)

:::write guess line
What should the area under the graph of $d$ be? And what becomes of it if one adds up narrow columns from left to right?
:::

## First sort, then add

Go from left to right, as we have [always done][^old]. Cut $[0, 1]$ into short pieces, and over each piece draw a column. In each piece there are points that are not dust. So the highest column under the graph has the height $0$, and all of them together give $0$. The lowest columns over the graph have the height $1$ wherever there is any dust. They cover the dust, and so they give at least $\frac12$. The lower and the upper sums never meet. This function has no integral.

[^old]: Lower sums from columns under the graph, upper sums from columns over it. If they come together at one number, this is the integral. [Why are area and slope inverse to each other?](/read/dev.ana.integral.fundamental-one.broken-milometer)

The fault is not with the function. Neighbouring points have values that have nothing to do with each other, and a column forces them together. So let us [sort][^ways]. The value $1$ occurs on a set of length $\frac12$, the value $0$ on the rest. So the area is $1 \cdot \frac12 + 0 \cdot \frac12 = \frac12$. That is all!

[^ways]: ![ways]
  Two ways to cut. On the left one cuts the domain and asks for the value. On the right one cuts the values and asks: on how large a set do they occur?

For this one only has to know how long a set is. We can do this for all sets that are measurable, and not only on the line. On any set $X$ let $\mu$ be [a measure][^measure]: for the points of a list it may count, for events it may be the chance.

[^measure]: A measure gives a size between $0$ and $\infty$ to certain subsets, the measurable ones. The whole of $X$ is measurable, and the empty set has the size $0$. If no two of the measurable sets $A_1, A_2, \dots$ have a common point, the size of their union is the sum of their sizes. And the measurable sets are closed under complements and under unions of sequences.

Let a function have finitely many different values $c_1, \dots, c_k \ge 0$, none of them infinite, and let the set $A_i$ of the points with the value $c_i$ be measurable for each $i$. Such a function is called *simple*. Its integral is

$$\int s\,d\mu = c_1\mu(A_1) + \cdots + c_k\mu(A_k) ,$$

where $0 \cdot \infty = 0$: a height of $0$ gives no area, however long the base.

::live ana-measure/purse

## Only from below

Most functions have infinitely many values. Let $f \ge 0$. By our experience with columns we would put simple functions under $f$ and over $f$ and hope that they meet.

:::pause
Try it with $f(x) = \frac1{\sqrt x}$ for $0 < x \le 1$. What simple functions lie over it?
+++
None. A simple function has a largest value, and $\frac1{\sqrt x}$ passes every bound close to $0$. But we would not like to give up this function. For $0 < a \le 1$ the part of the area to the right of $a$ is $2 - 2\sqrt a$. So the whole area should be $2$.
:::

So we give up the upper side and use [the lower one alone][^below].

[^below]: ![below]
  A simple function under $\frac1{\sqrt x}$. There is always one that fills more of the area.

:::atom ana.measure.space | The integral
Let $f$ be a function on $X$ with values from $0$ to $\infty$ such that for every number $t$ the set of the points with $f(x) > t$ is measurable. Then

$$\int f\,d\mu$$

is the least upper bound of the integrals $\int s\,d\mu$ of all simple functions $s$ with $s \le f$. It may be $\infty$. Such a function $f$ is called *measurable*.
:::

A function with values of both signs is called measurable by the same condition, for every number $t$. It is cut into its part over $0$ and its part under $0$, and one subtracts, if [neither is infinite][^signs].

[^signs]: So a measurable function $f$ with real or complex values is called *integrable* if $\int|f|\,d\mu$ is finite. For complex values one takes the real and the imaginary part.

Is the condition with $f(x) > t$ a heavy one? In practice, no. One hardly gets out of the measurable functions.

:::atom ana.integrate.measurable | What stays measurable
Sums, products and maxima of two measurable functions with real values are measurable. The least upper bound and the greatest lower bound of a sequence of measurable functions are measurable, and so is the limit, if there is one at every point.

For every measurable $f \ge 0$ there are simple functions $s_1 \le s_2 \le s_3 \le \cdots$ that tend to $f$ at every point.
:::

:::pause
When is $f(x) + g(x) > t$? This speaks about two values at once. Say it with countably many conditions, each about one value.
+++
It is the case if there is a fraction $q$ with $f(x) > q$ and $g(x) > t - q$. For if $f(x) > t - g(x)$, a fraction lies between the two numbers. There are only countably many fractions, so the set is a union of a sequence of measurable sets.
:::

And here are simple functions that [grow up to $f$][^digits]: round $f(x)$ down to $n$ binary places, and if $f(x)$ is $n$ or more, write $n$. In each step the rounding gets finer and the cap higher.

[^digits]: For $f(x) = 2.71\dots$ this gives $1$, $2$, $2.625$, and so on: $\frac12, \frac14, \frac18, \dots$ is the size of the steps. If $f$ has a bound, the error is at most $\frac1{2^n}$ everywhere as soon as $n$ has passed it.

::drills sort

## A sum that does not come by itself

We have paid a price. Let $f$ and $g$ be measurable and nowhere negative. Everybody expects that $\int(f + g)\,d\mu = \int f\,d\mu + \int g\,d\mu$. If $s$ lies under $f$ and $s'$ under $g$, then $s + s'$ lies under $f + g$. So the left side is at least the right side. And the converse?

:::pause
On $[0, 1]$ let $f(x) = x$ and $g(x) = 1 - x$. The sum is $1$ everywhere, and this is a simple function itself. Can it be written as $s + s'$, with simple functions $s \le f$ and $s' \le g$?
+++
No. If $s(x) \le x$ and $s'(x) \le 1 - x$ and the sum is $1$, then both must be equalities. So $s(x) = x$, and this function has infinitely many values.
:::

A simple function under the sum need not come from simple functions under the parts. One has to go to a limit. And for that we need to know how our integral behaves in limits, at least in the friendliest case: when the functions only grow.

:::atom ana.measure.monotone | Growing functions
Let $0 \le f_1 \le f_2 \le f_3 \le \cdots$ be measurable, and let $f(x)$ be the limit of $f_n(x)$, which may be $\infty$. Then

$$\int f\,d\mu = \lim_{n \to \infty}\int f_n\,d\mu .$$
:::

*Proof.* The integrals grow, so they have a limit $L$, which may be $\infty$. As $f_n \le f$, we have $L \le \int f\,d\mu$. The other half is the interesting one. The integral of $f$ is made of simple functions $s \le f$. So we must show for each of them that $\int s\,d\mu \le L$.

It would be nice if some $f_n$ had already grown over $s$. But this need not happen. Let $f_n = 1 - \frac1n$ and $s = 1$. No $f_n$ ever reaches $s$, at any point!

So give in a little. Take a number $c$ with $0 < c < 1$ and try with $cs$. Now at *every* point $x$ we have $f_n(x) \ge c\,s(x)$ from some time on. Where $s(x) = 0$ this is clear from the beginning. Where $s(x) > 0$, the limit of $f_n(x)$ is at least $s(x)$, and this is more than $c\,s(x)$. It need not happen at all points at the same time. So let $E_n$ be the set of the points [where $f_n(x) \ge c\,s(x)$][^over]. It is measurable, for on each of the finitely many sets where $s$ has one value we only compare $f_n$ with one number. These sets grow, and together they are all of $X$.

[^over]: ![over]
  The function $f_n$ and the simple function $cs$. The set $E_n$, where $f_n \ge cs$, is marked on the line. With $n$ it grows to everything.

On $E_n$ the function $f_n$ is at least $cs$. If $s$ has the value $c_i$ on $A_i$, then

$$\begin{aligned}\int f_n\,d\mu \ge {}&c\,c_1\mu(A_1 \cap E_n) + \cdots \\ &+ c\,c_k\mu(A_k \cap E_n) .\end{aligned}$$

The sets $A_i \cap E_n$ grow to $A_i$, so [their sizes grow][^sets] to $\mu(A_i)$. In the limit $L \ge c\int s\,d\mu$. This is true for every $c$ between $0$ and $1$. So $L \ge \int s\,d\mu$. $\blacksquare$

[^sets]: For a growing sequence of measurable sets the size of the union is the limit of the sizes. It is the same theorem for functions that have only the values $0$ and $1$.

::live ana-measure/give-in

:::pause
Now get the sum back. Let $f$ and $g$ be measurable and not negative.
+++
Take simple functions $s_n$ that grow to $f$ and $s'_n$ that grow to $g$. For simple functions the sum is clear: cut $X$ into the finitely many sets on which both are constant. So $\int(s_n + s'_n)\,d\mu = \int s_n\,d\mu + \int s'_n\,d\mu$. The functions $s_n + s'_n$ grow to $f + g$. Use the theorem three times.
:::

:::atom ana.integrate.linear | Sums, even endless ones
For measurable functions that are not negative

$$\int(f + g)\,d\mu = \int f\,d\mu + \int g\,d\mu ,$$

$$\begin{aligned}&\int(f_1 + f_2 + \cdots)\,d\mu \\ &\quad= \int f_1\,d\mu + \int f_2\,d\mu + \cdots .\end{aligned}$$

For integrable functions $\int(af + bg)\,d\mu = a\int f\,d\mu + b\int g\,d\mu$ with any numbers $a$ and $b$, and $\bigl|\int f\,d\mu\bigr| \le \int|f|\,d\mu$.
:::

The endless sum comes for nothing, since its partial sums grow. For the old integral we had one way to integrate a series member by member on an interval $[a, b]$: each member must have an old integral, and one must show that the partial sums [converge everywhere at the same speed][^speed]. Here no such question is asked, as long as nothing is negative.

[^speed]: Then [the integrals of the partial sums tend to the integral of the sum](/atom/ana.integral.uniform-limit). [Does it matter which limit is taken first?](/read/dev.ana.exchange.limits.syrup-and-water)

::drills grow

## Is it the same integral?

A new word for an old thing is only allowed if both say the same.

:::atom ana.integrate.riemann | The old integral is kept
If a bounded function on $[a, b]$ has an integral by lower and upper sums, then it is measurable, and the new integral, for the length on $[a, b]$, is the old one.
:::

The reason is short. For each $n$ cut $[a, b]$ into columns for which the upper and the lower sum differ by less than $\frac1n$, and keep all earlier cuts. The lower sum is the integral of a function $l_n \le f$ with finitely many values, and the upper sum that of a function $u_n \ge f$. At the cuts themselves let both have the value of $f$.

With $n$ the functions $l_n$ grow to a limit $l$, the $u_n$ fall to a limit $u$, and $l \le f \le u$. If $|f| \le M$, use the theorem on growing functions for $l_n + M$ and for $M - u_n$. It says that $l$ and $u$ have the same integral, the common limit of the sums. So [they differ only][^null] on a set of length $0$, and $f$ lies between.

[^null]: If $h \ge 0$ and $\int h\,d\mu = 0$, then the set where $h > \frac1m$ has the size $0$ for every $m$, for otherwise there would be a simple function under $h$ with a positive integral. The union of these sets has size $0$ too. Here $h = u - l$. For the length that comes from covers every part of a set of length $0$ is measurable. So $f$, which is equal to $l$ outside such a set, is measurable too.

So we may go on calculating with slopes. For $\frac1{\sqrt x}$ take the functions that are $\frac1{\sqrt x}$ from $\frac1n$ to $1$ and $0$ to the left. They grow to the whole function, and their integrals are $2 - \frac2{\sqrt n}$. So the area is $2$, now by a theorem.

:::recall guess
The area under $d$ is $\frac12$, the length of the dust. Columns from left to right give no answer: from below $0$, from above at least $\frac12$.
:::

Which functions did the old integral reach? One can say it exactly, in the language of length: a bounded function on $[a, b]$ has an integral by lower and upper sums if and only if the points where it is not continuous form a set of [length $0$][^criterion]. The function $d$ fails at each grain of dust, and this is too much.

[^criterion]: [The theorem and its proof](/atom/ana.second-proofs.lebesgue-criterion)

## Turned by a quarter

Sorting has one more consequence. Pile the area up in thin [horizontal layers][^layers]. At the height $t$ the layer is as long as the set where $f$ is larger than $t$.

[^layers]: ![layers]
  A function with the values $1$, $2$ and $3$. The layer at the height $t$ has the size of the set where $f(x) > t$.

:::atom ana.integrate.layers | The integral from layers
For every measurable $f \ge 0$

$$\int f\,d\mu = \int_0^\infty\mu(f > t)\,dt ,$$

where $\mu(f > t)$ is the size of the set of all $x$ with $f(x) > t$.
:::

::live ana-measure/purse show=layers

:::pause
How would you prove this? Three words are enough: simple, growing, twice.
+++
For a simple function both sides are the same finite sum: the value $c_i$ on $A_i$ adds $\mu(A_i)$ to every layer from $0$ up to $c_i$. For any $f$ take simple functions that grow to $f$. At each height the sets grow, and so do their sizes. So on both sides one may go to the limit, by the theorem on growing functions, once for $\mu$ and once for the length on the line of heights.
:::

This is the way in which nearly everything is proved about integrals: first for a set, then for finite sums, then for growing limits.

Let the measure be a chance and let $f$ count something, with the values $0, 1, 2, \dots$ and perhaps $\infty$. Then each layer between two whole numbers is the same, and the average is

$$P(f \ge 1) + P(f \ge 2) + P(f \ge 3) + \cdots .$$

How often must one throw a fair die on average until the first six comes, if each throw is independent of all the throws before it? At least $n$ throws are needed if the first $n - 1$ show no six, and this has the chance $\left(\frac56\right)^{n - 1}$. (If no six ever comes, the number of throws is $\infty$. The chance of this is not larger than any of these numbers, so it is $0$.) So the average is $1 + \frac56 + \left(\frac56\right)^2 + \cdots = 6$. No table of cases is needed. [Averages][^average] are integrals, and one may add them layer by layer.

[^average]: The chance is a measure on the set of all endless sequences of throws. [The integral from layers](/atom/ana.integrate.layers)

::drills layers

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Do not cut the domain into columns. Ask on how large a set the values lie near a given number.
- Approximate a function that is not negative from below only, by functions with finitely many values.
- If measurable functions that are not negative grow, the integral of the limit is the limit of the integrals. The trick is to give away a factor $c$ with $0 < c < 1$.
- A claim about integrals: show it for the function that is $1$ on a set, then for finite sums, then let the functions grow.
- The average of a count, with values $0, 1, 2, \dots$, is the sum of its chances to be at least $1$, at least $2$, at least $3$, and so on.
:::

:::write proof proof | From memory
Let $0 \le f_1 \le f_2 \le \cdots$ be measurable and grow to $f$ at every point. Show that $\int f_n\,d\mu$ tends to $\int f\,d\mu$. You may use that the size of a growing sequence of sets tends to the size of the union.
+++ hint
Take a simple $s \le f$. Why is $s$ itself too much to ask for? Where is $f_n \ge cs$?
+++
The integrals grow to some $L \le \int f\,d\mu$, for $f_n \le f$. Let $s \le f$ be simple, with the values $c_i$ on the sets $A_i$, and let $0 < c < 1$. Let $E_n$ be the set where $f_n \ge cs$. The sets $E_n$ grow. Each point lies in one of them: if $s(x) = 0$, in the first, and if $s(x) > 0$, then the limit $f(x) \ge s(x)$ is larger than $c\,s(x)$. Now $\int f_n\,d\mu \ge c\sum c_i\mu(A_i \cap E_n)$, and the right side tends to $c\int s\,d\mu$. So $L \ge c\int s\,d\mu$ for all these $c$, and $L \ge \int s\,d\mu$. The least upper bound over all $s$ gives $L \ge \int f\,d\mu$.
:::

## Problems

:::write squares short | A sum in an area
For $0 < x < 1$ we have $\ln\frac1{1 - x} = x + \frac{x^2}2 + \frac{x^3}3 + \cdots$. Which sum is

$$\int_0^1\frac1x\ln\frac1{1 - x}\,dx\ ?$$

Near $1$ the function has no bound. Do you have to worry?
+++ hint
Divide the series by $x$, and integrate each member.
+++
The members $\frac{x^{n - 1}}n$ are not negative, so one may integrate one by one: $\int_0^1\frac{x^{n - 1}}n\,dx = \frac1{n^2}$. So the integral is $1 + \frac14 + \frac19 + \frac1{16} + \cdots$. There is nothing to worry about. The theorem allows infinite values of the function, and even an infinite result. (The sum is $\frac{\pi^2}6$.)
:::

:::write falling short | And if they fall?
Let $f_1 \ge f_2 \ge f_3 \ge \cdots \ge 0$ be measurable and tend to $f$ at every point.

1. Find an example where $\int f_n\,d\mu$ does not tend to $\int f\,d\mu$.
2. Show that it does if $\int f_1\,d\mu$ is finite.
+++ hint
In the second part, which functions grow?
+++
1. On the whole line let $f_n = \frac1n$ everywhere. The integrals are all infinite, and the limit is $0$.
2. The functions $f_1 - f_n$ are not negative and grow to $f_1 - f$. (At the points where $f_1$ is infinite let all of them be $0$. These points form a set of size $0$, for otherwise the integral of $f_1$ would be infinite.) So $\int f_1\,d\mu - \int f_n\,d\mu$ tends to $\int f_1\,d\mu - \int f\,d\mu$, and all numbers are finite.
:::
