---
id: dev.prob.statistics.two-means.flat-hills
title: Why does it take three?
status: draft
commission: the reading "why-does-it-take-three" of the inquiry "statistics" in docs/proposals/levels, for docs/commissions/trust-2026-12/22-statistics.md
checks: dev.prob.statistics.two-means.flat-hills/checks/
mathematics: dev.prob.statistics.two-means.flat-hills/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

The weight of a cat, the length of a bridge and the price of a book have been measured, each of them once. The errors are independent and normal, with the mean $0$ and the variance $1$. Charles Stein and Willard James found [a way to correct the three results][^stein] that makes the mean of the total squared error smaller, whatever the three true numbers are.

[^stein]: Report $\left(1 - \frac{1}{\|X\|^2}\right)X$ in place of the vector $X$ of the three results. See [Can three unrelated guesses help each other?](/read/dev.prob.statistics.stein-paradox.cat-bridge-book)

Now somebody has lost the book. The cat and the bridge are still there. With two numbers there is less to correct, so the task seems easier.

:::write guess line | Only two numbers
Is there a rule for two numbers that is better than reporting the two results, whatever the true numbers are? If you think that there is none, how could one be sure? There are more rules than anybody can try.
:::

## A rule is a wind

Put the results into a vector $X = \theta + \varepsilon$ in $\mathbb{R}^d$, where $\theta$ holds the true numbers and $\varepsilon$ the errors. A rule looks at the result $x$ and reports another vector. Call the difference $w(x)$, so that the rule reports $x + w(x)$. Then $w$ is [a wind on $\mathbb{R}^d$][^wind]: at each point it says how far, and in which direction, a result is blown before it is reported. Where there is no wind, one reports what one has seen.

[^wind]: ![wind]
  A wind on the plane that blows towards $0$. The dark point is a result, and the light one is what the rule reports.

Without wind the total squared error has the mean $d$. For a rule with the wind $w$ let $G(\theta)$ be what it saves: $d$ minus the mean of its total squared error, if $\theta$ is the truth. Call it the *gain* at $\theta$. We are looking for a wind whose gain is never negative, and positive somewhere.

A wind towards $0$ helps if $\theta$ is near $0$. To do no harm it should be weak far away, and near $0$ it should be gentle too. So try, with two numbers $a > 0$ and $b > 0$,

$$w(x) = -\frac{a\,x}{b + \|x\|^2} .$$

:::pause
By an integration by parts the gain at $\theta$ is the mean of $-2\operatorname{div}w(X) - \|w(X)\|^2$, where $\operatorname{div}w$ is the sum of the derivatives $\frac{\partial w_i}{\partial x_i}$. Calculate this expression for the wind above. What is its sign far away from $0$?
+++
With $s = \|x\|^2$ the divergence is $-a\left(\frac{d}{b+s} - \frac{2s}{(b+s)^2}\right)$. So
$$-2\operatorname{div}w - \|w\|^2 = \frac{2abd - a\left(a - 2(d-2)\right)s}{(b+s)^2} .$$
For large $s$ the term with $s$ decides. For $d = 1$ and $d = 2$ the number $a - 2(d-2)$ is positive for every $a > 0$, so far away the expression is negative. For $d = 3$ it is never negative if $a \le 2$.
:::

In space such a wind can be weak enough to gain everywhere. On the line and in the plane each of these winds [loses far away from $0$][^far], however weak it is.

[^far]: If $\|\theta\|$ is large, then $X$ is almost surely far away from $0$ too. The small chance that it is not falls much faster than the loss.

::live prob-statistics/own-wind

::drills winds

## Weigh the truths

So much for one family of winds. Others turn round in circles, or change with a jump, or follow no formula at all. We need an argument that does not look at the wind.

It is hard to say something about $G(\theta)$ for a single $\theta$. But if a gain is never negative and really there, one must see it on average. So choose a function $u$ on the space of the truths, with continuous derivatives, and equal to $0$ outside some big ball. Give each truth $\theta$ the weight $u(\theta)^2$, and look at the integral of $G(\theta)\,u(\theta)^2$.

The error of the rule is $\varepsilon + w(X)$. Its squared length has the mean $d$, plus the mean of $\|w(X)\|^2$, plus twice the mean of $\varepsilon \cdot w(X)$. In the last term stands $\varepsilon = X - \theta$, which nobody knows. Let $\varphi(x - \theta)$ be the density of $X$. Then

$$(x - \theta)\,\varphi(x - \theta)$$

is a derivative of the density: its gradient *for* $\theta$. Hold the result $x$ fixed and integrate over all truths. By parts the derivative moves from the density to the weight, and it comes with the opposite sign:

$$\begin{aligned}
&\int u(\theta)^2\,(x-\theta)\,\varphi(x-\theta)\,d\theta \\
&\quad= -\int 2u(\theta)\,\nabla u(\theta)\,\varphi(x-\theta)\,d\theta .
\end{aligned}$$

:::note
*The other side of the same trick.* Stein took the derivative for $x$ and moved it to the rule. Here it is taken for $\theta$ and moves to the weights. So the wind is not differentiated, and it may be as wild as it likes, if only its mean error is bounded where $u$ is not $0$.
:::

So the integral of $G\,u^2$ is the integral, over all truths and all results, of

$$-u^2\,\|w\|^2 + 4\,u\,\nabla u \cdot w ,$$

weighted with the density. Here $w$ is taken at the result $x$, and $u$ and $\nabla u$ at the truth $\theta$.

:::pause
The wind is unknown. Find a bound for this expression in which $w$ does not occur.
+++
Complete the square: it is $4\|\nabla u\|^2 - \|u\,w - 2\nabla u\|^2$, and so it is at most $4\|\nabla u\|^2$.
:::

For each truth the density has the integral $1$ over all results. What remains is a bound with no rule in it.

:::atom prob.statistics.gain | What a rule can gain is bounded by an energy
Let $X$ have $d \ge 1$ independent normal coordinates with the variance $1$ and the unknown means $\theta$. Let $u$ have continuous partial derivatives and be $0$ outside a bounded set. Let the mean of the total squared error of a (measurable) rule be bounded on this set. Then its gain $G$ satisfies
$$\int G(\theta)\,u(\theta)^2\,d\theta \le 4\int \|\nabla u(\theta)\|^2\,d\theta .$$
:::

On the right stands the *energy* of $u$, the integral of the squared slope. Think of $u$ as a hill over the space of the truths. *Whoever wants to forbid a gain has to build a hill that is high and yet nowhere steep.*

## A hill that costs nothing

Build a hill with the height $1$ over the ball of radius $1$, and let it come down to $0$ farther out. How cheap can it be?

On the line this is easy. Let it fall evenly over the length $n$ on both sides. The slope is $\frac1n$, and the energy is $2n \cdot \frac{1}{n^2} = \frac2n$. A long hill costs almost nothing.

Try the same in the plane, with a cone that falls from its top at $0$ to the height $0$ on the circle of radius $n$. The slope is again $\frac1n$. But the ground on which it stands has the area $\pi n^2$. So the energy is $\pi$, *for every $n$*. What one saves by the gentle slope one pays for the larger ground.

:::pause
A cone is not the best shape in the plane. Divide the ground into [rings][^rings] from the radius $1$ to $2$, from $2$ to $4$, from $4$ to $8$ and so on, $k$ rings in all. Let the hill fall by $\frac1k$ on each ring, evenly in every ring. What is the energy?
+++
The ring from $t$ to $2t$ has the area $3\pi t^2$, and the slope on it is $\frac{1}{kt}$. So its energy is $\frac{3\pi}{k^2}$, whatever $t$ is. All $k$ rings together have the energy $\frac{3\pi}{k}$. This is as small as one likes.
:::

[^rings]: ![rings]
  Each ring is twice as wide as the one inside it. A hill that falls by the same height on each of them pays the same on each of them.

The hill steps down where the ground is small, and takes its time where it is large. In space the shell from $t$ to $2t$ has the volume $\frac{28\pi}{3}t^3$. With the slope $\frac{1}{kt}$ it costs $\frac{28\pi}{3k^2}\,t$, and now the outer shells are the dear ones. A better division helps only up to a limit. [Every ray from $0$ has its price][^ray], and there are too many rays.

[^ray]: On a ray the hill has to come from $1$ to $0$. By the inequality of Cauchy and Schwarz $1 \le \int_1^\infty |g'|^2t^2\,dt \cdot \int_1^\infty \frac{dt}{t^2}$ for its height $g$, and the last integral is $1$. Sum over all directions: the sphere has the area $4\pi$.

::live prob-statistics/own-hill

:::atom ana.potential.cheap-fences | Flat hills cost nothing on the line and in the plane
Let $u$ have continuous partial derivatives on $\mathbb{R}^d$, and let it be $1$ on the ball of radius $r$ around $0$ and $0$ outside some larger ball.

- For $d = 1$ and $d = 2$ the energy of such a function can be smaller than any given positive number, even with $0 \le u \le 1$.
- For $d \ge 3$ it is at least $(d-2)A_dr^{d-2}$, where $A_d$ is the area of the unit sphere in $\mathbb{R}^d$.
:::

The hills that we have built have corners, but one can round them off. The energy still becomes as small as one likes.

::drills hills

## Nothing for two

Now let $d = 1$ or $d = 2$, and take a rule that is never worse than reporting $X$. Its gain $G$ is nowhere negative. Take hills that are $1$ on the unit disc and cost less and less. Since $u^2 = 1$ on the disc,

$$\begin{aligned}\int_{\|\theta\| \le 1} G(\theta)\,d\theta &\le \int G(\theta)\,u(\theta)^2\,d\theta\\ &\le 4\int\|\nabla u(\theta)\|^2\,d\theta ,\end{aligned}$$

and the right side is as small as one likes. So the integral on the left is $0$, and the gain is $0$ at almost every point of the disc. The same holds for every other disc.

This is nearly the end. A gain at single points has not been excluded yet, nor another rule that is exactly as good as $X$. Both are settled by [meeting halfway][^half].

[^half]: ![half]
  Two answers and the truth $\theta$. The squared distance of the middle is the average of the two squared distances, minus the square of half the distance between the answers.

:::pause
Let the rule with the wind $w$ be never worse than $X$. Consider the rule with half the wind, $x + \frac12w(x)$. What can you say about its gain?
+++
For all vectors $p$ and $q$ we have $\left\|\frac{p+q}2\right\|^2 = \frac12\|p\|^2 + \frac12\|q\|^2 - \frac14\|p-q\|^2$. Take the errors $p = \varepsilon$ and $q = \varepsilon + w(X)$ of the two rules. So the gain of the middle is at least $\frac14$ of the mean of $\|w(X)\|^2$. If there is any wind on a set of positive area, this is positive at *every* $\theta$, because the density of $X$ is positive everywhere.
:::

But we have just seen that the gain of a rule that is never worse is $0$ at almost every point of the disc. So there is no wind at all, except on a set of area $0$, where no result ever falls.

:::atom prob.statistics.two-means | With one or two means nothing beats the observation
Let $d = 1$ or $d = 2$. Let $X$ have independent normal coordinates with the variance $1$ and the unknown means $\theta$. If the mean of the total squared error of a (measurable) rule is at most $d$ for every $\theta$, then the rule reports $x$ for almost every result $x$. So no rule is better than reporting $X$.
:::

:::recall guess
This was your answer about the cat and the bridge:
:::

[For one number][^history] this has been known since 1951, and for two since 1956.

[^history]: Joseph Hodges and Erich Lehmann proved it for one number in 1951. Stein proved it for two in 1956, in the paper in which he showed that it is false for three and more.

:::pause
Where does the argument stop for the cat, the bridge *and* the book?
+++
Only at the price of the hill. The bound for the gain holds for every $d$, and so does the trick with the middle. But in space a hill that is $1$ on the unit ball has at least the energy $4\pi$. So the integral of $G$ over the ball may be positive, up to $16\pi$. The argument leaves room for a gain, and the rule of James and Stein uses this room.
:::

::drills reach

## How much three can hope for

There is room in space, but not much. Suppose that a rule gains at least $c$ at every point of a ball of radius $r$. Take a hill of the width of this ball. If one makes a hill $r$ times as wide, its slopes become $r$ times smaller. So the integral of $\|\nabla u\|^2$, divided by the integral of $u^2$, is a number that depends only on the shape and on $d$, divided by $r^2$. The bound for the gain then says that $c$ is at most a constant times $\frac{1}{r^2}$.

:::atom prob.statistics.worst-case | No rule gains a fixed amount everywhere
Let $d \ge 1$, let $X$ have independent normal coordinates with the variance $1$, and take any (measurable) rule. In every closed ball of radius $r > 0$ there is a truth $\theta$ at which its gain is at most $\frac{4d(d+8)}{3r^2}$. So in no dimension is there a rule whose mean total squared error stays below some number that is less than $d$.
:::

This fits what the rule of James and Stein does. For $d = 3$ it gains [about $\frac{1}{\|\theta\|^2}$][^tail] if the truth is far from $0$: always something, and less and less.

[^tail]: Its gain is the mean of $\frac{1}{\|X\|^2}$. The product of this mean with $\|\theta\|^2$ tends to $1$ for $\|\theta\| \to \infty$.

## A walker and a guesser

Three is also the number at which walkers get lost. Take [a city whose streets form a square grid][^city] without end. A walker chooses at each crossing one of the streets, all equally likely. George Pólya proved that they come back to their starting point with the chance $1$. In a grid in space, with six ways at each crossing, they may never come back.

[^city]: ![city]
  A walk of $400$ steps in the plane. The ring marks its start.

This is not a coincidence of small numbers. Give each crossing $x$ a height $f(x)$, with the height $1$ at the start $a$ and $0$ outside some finite part of the city. The energy of such a hill is the sum of $(f(x) - f(y))^2$ over all streets, one term for each street between two neighbouring crossings $x$ and $y$.

:::atom prob.walks.fewer-streets | The chance to get lost is the price of a hill
Let the city be an infinite connected network in which only finitely many streets meet at each crossing. The number of streets at the start, multiplied by the chance never to come back there, is the greatest lower bound of the energies of all such hills.
:::

So a walker surely comes back exactly if there are hills that cost as little as one likes. In the plane there are, and the reason is the same: let the hill fall slower and slower, by equal steps on rings that double their width. [In a grid in space there are none.][^none]

[^none]: If there were hills of arbitrarily small energy, the walker would come back with the chance $1$. By the theorem of Pólya this is false.

*A walker cannot escape, and a guesser cannot gain, for one and the same reason: on flat ground a hill can be let down for nothing.* Lawrence Brown went much further in 1971. [For a large class of rules][^brown] he connected the question whether a rule can be improved everywhere with the question whether a random motion that belongs to this rule returns again and again.

[^brown]: L. D. Brown, *Admissible estimators, recurrent diffusions, and insoluble boundary value problems*, Annals of Mathematical Statistics 42 (1971), 855–903.

:::write whole-proof proof | The case of the plane
Two unknown numbers $\theta = (\theta_1, \theta_2)$ are measured with independent standard normal errors. A rule reports $x + w(x)$, and the mean of its total squared error is at most $2$ for every $\theta$. You may use the bound $\int G\,u^2 \le 4\int\|\nabla u\|^2$ for the gain of each rule whose mean error is bounded. Prove without looking back:

(a) The rule $x + \frac12w(x)$ has at every $\theta$ a gain of at least $\frac14$ of the mean of $\|w(X)\|^2$.

(b) For each $k \ge 1$ there is a hill with the height $1$ on the unit disc, the height $0$ outside the disc of radius $2^k$, and the energy $\frac{3\pi}{k}$. (Corners are allowed here.)

(c) $w(x) = 0$ for almost every $x$.
+++ hint
For (a) compare the squared length of the middle of two vectors with the squared lengths of both. For (b) let the hill fall by the same height on each ring from the radius $2^{j}$ to $2^{j+1}$.
+++
(a) The errors of the two rules $x$ and $x + w(x)$ are $\varepsilon$ and $\varepsilon + w(X)$, and the middle has the error $\varepsilon + \frac12w(X)$. Its squared length is $\frac12\|\varepsilon\|^2 + \frac12\|\varepsilon + w(X)\|^2 - \frac14\|w(X)\|^2$. The first two terms have together a mean of at most $1 + 1 = 2$. So the gain is at least $\frac14$ of the mean of $\|w(X)\|^2$.

(b) On the ring from $2^j$ to $2^{j+1}$ let the height fall evenly from $1 - \frac jk$ to $1 - \frac{j+1}k$, for $j = 0, \dots, k-1$. The slope is $\frac{1}{k2^j}$ and the area is $\pi(4^{j+1} - 4^j) = 3\pi 4^j$. The energy is $\frac{3\pi}{k^2}$ for each ring, and $\frac{3\pi}{k}$ for all.

(c) Use the bound for the middle rule with these hills. (Rounding the corners changes the energies by as little as one likes.) Its gain is nowhere negative, so its integral over the unit disc is at most $\frac{12\pi}{k}$ for every $k$, and hence $0$. By (a) the mean of $\|w(X)\|^2$ is $0$ for almost every $\theta$ in the disc. Take one such $\theta$. The density of $X$ is positive everywhere. So $w = 0$ almost everywhere.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that no rule is better, average the gain over the truths with weights. The rule disappears from the bound, and what remains is a question about the weights.
- A factor $x - \theta$ beside a normal density is a derivative, for $x$ and up to the sign also for $\theta$. One can choose where to move it.
- A hill that falls by the same height each time the distance doubles costs almost nothing in the plane. On the line a long even slope is enough. In space every hill over a fixed ball has a least price.
- If two answers are equally good and different, the middle between them is better.
- "Better for every truth" is a strong demand. That nothing is better than $X$ in this sense does not make $X$ the best rule at a given truth: at $\theta = 0$ the rule that always reports $0$ makes no error at all.
:::

## Problems

::problem x.prob.statistics.one-mean

::problem x.prob.statistics.no-overshoot

::problem x.prob.statistics.fenced-mean

::problem x.prob.statistics.hardy
