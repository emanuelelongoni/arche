---
id: dev.ana.cont.injective-monotone.first-arrivals
title: When can a function be undone?
status: draft
commission: the reading "when-undone" of the inquiry "continuity" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.ana.cont.injective-monotone.first-arrivals/checks/
mathematics: dev.ana.cont.injective-monotone.first-arrivals/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: [dev.ana.cont.universal-chord.kilometre-nobody-ran]
---

Two kilometres in ten minutes. She runs steadily, four and a half minutes for each kilometre, and in the middle she rests for one minute at a lamp post. Along the way somebody notes the moments when she *arrives*.

From the start to the lamp post it takes four and a half minutes. From any other point to the point one kilometre further on it takes five and a half, because the rest is in between. So no kilometre takes five minutes, although five is the average.

Now look at the clock instead of the way. In the first five minutes she runs for four and a half minutes and rests for half a minute, and she covers exactly one kilometre. So there *are* five minutes in which she covers one kilometre.

Two people tell the story of the same run. One says at each moment where she is. The other says at each place when she arrives there. The first story has no jump, and the second skips a minute.

:::write guess line
How can one story be continuous and the other not, when they tell the same run? Which other runs have this property?
:::

## The picture, turned over

Let $s(t)$ be her place at the time $t$, and let $T(x)$ be the time when she first arrives at the place $x$. [Draw $s$][^turn], with the time to the right and the place upwards. For $T$ the place goes to the right and the time upwards. So reflect the first picture in the diagonal, and over each place keep only the lowest point, the time of the first arrival. This is the second picture.

[^turn]: ![turn]
  Left, the place at each time. The rest is a level piece. Right, the time of arrival at each place. The level piece has become a jump.

The rest is a level piece of $s$: the time goes on and the place does not change. Turned over it becomes a piece that goes straight up, and there a function can only [jump][^arrive].

[^arrive]: At the lamp post itself $T$ has the lower value, since we note the arrival. Just behind the lamp post the value is more than a minute larger. A rest at the finish gives no jump, because there is nothing behind it.

:::pause
Go to a place $x$ in the second story, and then ask the first story. What is $s(T(x))$? And what is $T(s(t))$?
+++
$s(T(x)) = x$ always: at the time of her arrival at $x$ she is at $x$. But $T(s(t))$ is the time when she arrived at the place where she is at the time $t$. During the rest this is always the beginning of the rest. It is $t$ only at this first moment, and from then on until she runs again it is less than $t$. So $s$ undoes $T$, and $T$ does not undo $s$ completely.
:::

::live ana-cont/two-stories

A function can be undone if one can find out from the value where it was taken. This means that *no value is taken twice*. The place at the lamp post is taken for a whole minute, so $s$ cannot be undone. But $T$ can. She arrives later at places that are further on, so $T$ goes strictly up. And what undoes it is $s$, looked at only at the moments of arrival.

## Two barriers

Something is remarkable here. The function $T$ jumps, and what undoes it is continuous. Is this always so? Let $f$ be a function on an interval $I$ of the line, with or without its ends, bounded or not. Suppose that $f$ goes strictly up: if $x < y$, then $f(x) < f(y)$. Whether it is continuous is left *open*. For each value $t$ of $f$ let $f^{-1}(t)$ be the only point $x$ with $f(x) = t$.

Take a point $x_0$, and let $t_0 = f(x_0)$. Somebody demands that $f^{-1}(t)$ differs from $x_0$ by at most $\varepsilon$. How close must the value $t$ be to $t_0$?

Look at the [two points][^barriers] $x_0 - \varepsilon$ and $x_0 + \varepsilon$. If they are in $I$, then

$$f(x_0 - \varepsilon) < t_0 < f(x_0 + \varepsilon) .$$

These two values are barriers. If a value $t$ lies between them, then $f^{-1}(t)$ lies between $x_0 - \varepsilon$ and $x_0 + \varepsilon$, since $f$ keeps the order. And the barriers are not at $t_0$. Each has a positive distance from it, and the smaller distance is our $\delta$. If $x_0 - \varepsilon$ is not in $I$, then all points of $I$ to the left of $x_0$ are [closer to it than $\varepsilon$][^interval] anyway, and no barrier is needed on this side. The same holds on the right. If only one barrier is needed, its distance is our $\delta$, and if none is needed, every positive $\delta$ will do.

[^barriers]: ![barriers]
  A function with a jump. Values between the two barriers, in the shaded band, come only from points close to $x_0$. The jump does no harm: there are just no values in it.

[^interval]: Here we use that $I$ is an interval. If a point of $I$ were to the left of $x_0 - \varepsilon$, then $x_0 - \varepsilon$ would lie between two points of $I$, and would belong to $I$ as well.

> Let a function go strictly up on an interval. Then the function that undoes it is continuous on the set of its values, whether the function itself is continuous or not.

The proof uses the order, and nothing else. If the function goes strictly down, the same is true.

:::pause
The word *interval* seems harmless. Let $f$ live on two pieces: $f(x) = x$ for $0 \le x < 1$, and $f(x) = x - 1$ for $2 \le x \le 3$. Is $f$ continuous? Does it go strictly up? Is $f^{-1}$ continuous?
+++
$f$ is continuous, since each point has points of only one piece near it. It goes strictly up, from $0$ towards $1$ on the first piece and from $1$ to $2$ on the second. Its values are all numbers from $0$ to $2$. But $f^{-1}$ jumps at $1$: just below $1$ it is close to $1$, and at $1$ it is $2$. So a continuous function can be undone and the way back can tear. It tears where the domain has a gap.
:::

**Roots.** Let $n \ge 1$ be a whole number. The function $x^n$ goes strictly up for $x \ge 0$. Is every number $a \ge 0$ one of its values? It is $0$ at $0$, and at $1 + a$ it is at least $1 + a$, which is more than $a$. Since $x^n$ is continuous, [it skips no value][^ivt]. So there is exactly one $x \ge 0$ with $x^n = a$, the *$n$th root* of $a$. And we get for nothing that the $n$th root is a continuous function of $a$.

[^ivt]: A continuous function on an interval that takes two values [takes every number between them](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran). This is the intermediate value theorem.

This is how most functions of school are undone: the exponential function gives the logarithm, and the sine, on the interval $[-\frac{\pi}{2}, \frac{\pi}{2}]$, where it goes up, gives the arcsine. In each case one checks that the function goes up and is continuous on an interval, and the rest is free.

::drills undo

## Up or down, nothing else

We needed that $f$ goes strictly up, or strictly down. A function can be undone already if it takes no value twice. Is this less? For functions in general it is much less: let $f(x) = x$, but exchange the values at $0$ and at $1$. No value is taken twice, and the function goes neither up nor down. For a *continuous* function on an interval it is the same. Why?

Take a pair of points $x < y$. Either it goes *up*, $f(x) < f(y)$, or it goes *down*, $f(x) > f(y)$, for $f(x) = f(y)$ is excluded. We want that all pairs do the same. One could take three or four points and look at all the ways in which they can lie. But there is a better idea.

[Move the pair.][^pair] Let $x < y$ be one pair and $x' < y'$ another. Let the first point walk steadily from $x$ to $x'$ while the second walks from $y$ to $y'$, both in the same time from $0$ to $1$:

$$\begin{aligned} x_t &= (1 - t)\,x + t\,x', \\ y_t &= (1 - t)\,y + t\,y' . \end{aligned}$$

[^pair]: ![pair]
  Time goes upwards. The two points walk to their new places, and the distance between them never becomes $0$.

On the way they never meet, since $y_t - x_t = (1 - t)(y - x) + t\,(y' - x')$ is positive. So their values never agree. Now watch the difference $h(t) = f(y_t) - f(x_t)$. It is continuous, and it is never $0$. If it were positive at the beginning and negative at the end, it would have to be $0$ in between. So it keeps its sign: if the first pair goes up, the second does too.

:::atom ana.cont.injective-monotone | No value twice
Let $a < b$, and let $f$ be continuous on $[a, b]$ and take no value twice. Then $f$ goes strictly up or strictly down. Its values form the closed interval between $f(a)$ and $f(b)$, and the function $f^{-1}$ on this interval is continuous.
:::

::live ana-cont/pair-walk

(The values: by the first part all of them lie between $f(a)$ and $f(b)$, and nothing in between is skipped. The last part is the theorem with the two barriers.)

:::pause
Where did the proof use that the domain is an interval? What happens on a circle?
+++
The two points must be able to walk. On an interval the points between $x$ and $x'$ all belong to the domain, and the pair can always be moved so that the left one stays on the left.

On a circle two points [can change places without meeting][^circle]: let them stay opposite to each other and make half a turn. Then the difference of the two values has the opposite sign at the end. If $f$ is continuous, the difference was $0$ on the way. So no continuous function from the circle to the line is without a repeated value.
:::

[^circle]: ![siding]
  Two points change places on a circle, and on three segments that meet in one point, where the third arm serves as a siding. On an interval this is not possible. [More about this](/atom/ana.cont.changing-places).

::drills pairs

## How many rests?

Back to the runner. If a function goes up, it can fail to be continuous only by jumping. Let us see how it looks at a point $x$ inside the interval. (At an end only one side counts, and for the missing side take $f(x)$ itself.) All values to the left are below $f(x)$ or equal to it, so they have a least upper bound, which is at most $f(x)$. All values to the right have a greatest lower bound, which is at least $f(x)$. If the two bounds are equal, $f$ is continuous at $x$. If not, there is a gap of positive length between them, and inside this gap there is at most one value, $f(x)$ itself. For the runner the gap is the time of a rest.

How many rests can a run have? As many as she likes, one might say, but not infinitely many, since time would run out. But think of [rests of half a minute, a quarter, an eighth][^halves], and so on. All of them together last one minute.

[^halves]: $\frac12 + \frac14 + \cdots + \frac1{2^N} = 1 - \frac1{2^N}$. The sums rise and stay below $1$, and what comes after the $N$th rest is $\frac1{2^N}$ in all.

So infinitely many rests are possible. Can we put them in a row? Let us say that the first jump is followed by a next one, and so on. It sounds as if this were always possible. But the fractions between $0$ and $1$ [can be put in a list][^list] $r_1, r_2, r_3, \dots$, in which each occurs once. Let the way be one kilometre, let her run at a steady pace of one minute for a kilometre, which is fast, and let her rest for $\frac1{2^n}$ minutes at the place $r_n$. Then she arrives at $x$ at the time

$$T(x) = x + \text{the sum of all } \tfrac1{2^n} \text{ with } r_n < x .$$

[^list]: $\frac12, \frac13, \frac23, \frac14, \frac34, \frac15, \dots$, by the size of the denominator, and leave out what has occurred before. Here they are [listed by a path](/read/dev.top.base.construct.countable-lists).

She is at the finish after two minutes, and she has rested *at every fraction between start and finish*. There is no first rest after the start, and after no rest is there a next one.

:::pause
During which part of the time does she run without a rest?
+++
Never for any length of time, however short. To run without a rest for a while would mean to pass from one place to another without passing a fraction. And yet of the two minutes she rests only one.
:::

Where does $T$ jump? At each fraction $r_n$: every later place is reached more than $\frac1{2^n}$ minutes later. And at a place $x$ that is not in the list, a number that is no fraction, or the start or the finish? Let $\varepsilon > 0$. Choose $N$ so large that $\frac1{2^N} < \frac\varepsilon2$. Go so close to $x$ that none of the places $r_1, \dots, r_N$ is in between, and closer than $\frac\varepsilon2$. Then between here and $x$ only [the short rests][^stairs] count, together less than $\frac\varepsilon2$, and the running takes less than $\frac\varepsilon2$. So $T$ is continuous there. This function jumps at every fraction strictly between $0$ and $1$, and nowhere else.

[^stairs]: ![stairs]
  The time $T$ with the rests at $\tfrac12, \tfrac13, \tfrac23, \tfrac14, \tfrac34, \dots$ The first jumps can be seen. The others are there, too, between any two points.

And her place, as a function of the time? She never goes faster than one kilometre in a minute. So in a short time she gets only a short way, and [$s$ is continuous][^place]. The worst of these functions is turned over, and nothing bad is left.

[^place]: For every time $t$ from $0$ to $2$ let $s(t)$ be the least upper bound of all $x$ with $T(x) \le t$. For places $x < y$ we have $T(y) - T(x) \ge y - x$. From this one gets $0 \le s(t') - s(t) \le t' - t$ for $t < t'$.

Could she rest at *every* point? No, and the reason is short. Each rest before the finish is a gap in the values of $T$, and at the finish there is at most one more. The gaps of different rests do not overlap. [In each gap there is a fraction][^gapfraction], and different gaps have different fractions. But the fractions can be put in a list.

[^gapfraction]: Between any two real numbers [there is a fraction](/read/dev.ana.line.supremum.the-missing-border). Here it is a moment, measured in minutes, during the rest.

:::atom ana.cont.monotone-jumps | The jumps can be listed
Let $f$ be a function on the whole line with $f(x) \le f(y)$ for all $x \le y$. Then the points at which $f$ is not continuous can be put in a list, finite or infinite.
:::

(For a function on $[a, b]$, continue it by $f(a)$ on the left and by $f(b)$ on the right.) So a function that goes up may be bad at infinitely many places, and even between any two points. But most points are good. Without the order [nothing like this is true](/read/dev.ana.cont.continuous-at-irrationals.marks-everywhere).

::drills jumps

## From memory

:::recall guess
A rest before the finish is a level piece of one story and a jump of the other. Whoever goes strictly up on an interval, with or without jumps, can be undone continuously.
:::

:::note
*Barriers once more.* This time they stand on the other side. Which values can you be sure to find, and at which points?
:::

:::write whole-proof proof | No value skipped
Let $f$ go strictly up on an interval $I$, and suppose that it skips no value: for $x < y$ in $I$ every number between $f(x)$ and $f(y)$ is a value of $f$ at some point between $x$ and $y$. Show that $f$ is continuous.
+++ hint
Let $x_0$ be a point and $\varepsilon > 0$. Look for a point $z > x_0$ with $f(z) < f(x_0) + \varepsilon$.
+++
Let $x_0$ be in $I$ and $\varepsilon > 0$. If $x_0$ is not the right end, there is a point $y > x_0$ in $I$, and $f(y) > f(x_0)$. Choose a number $c$ with $f(x_0) < c < f(x_0) + \varepsilon$ and $c < f(y)$. It is a value, $c = f(z)$ with $x_0 < z < y$. For all $x$ with $x_0 \le x \le z$ we have $f(x_0) \le f(x) \le c < f(x_0) + \varepsilon$.

In the same way, if $x_0$ is not the left end, there is a $z' < x_0$ such that $f(x_0) - \varepsilon < f(x) \le f(x_0)$ for $z' \le x \le x_0$. Let $\delta$ be the smaller one of the distances from $x_0$ to $z$ and to $z'$, or the only one if $x_0$ is an end. Then $|f(x) - f(x_0)| < \varepsilon$ for all $x$ in $I$ with $|x - x_0| < \delta$. (If $I$ has only one point, there is nothing to show.)
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To undo a function is to turn its graph over. A rest before the finish becomes a jump of the time of arrival. In the other direction a jump leaves out some moments, and one gets the level piece back by filling them with the place of the rest.
- A function that goes strictly up on an interval has a continuous inverse, even if it jumps itself. On each side of a point where one is needed, a value serves as a barrier.
- For a continuous function on an interval *no value twice* is the same as *strictly up or strictly down*. To see it, move one pair of points to another.
- A function that goes up can fail to be continuous only by jumping. There can be a jump between any two points, and still all the jumps can be put in a list.
- Infinitely many things need not have a first one or a next one.
:::

## Problems

:::write neither proof | Skipping nothing, repeating nothing
A function $f$ on the interval $[a, b]$, with $a < b$, takes no value twice. For any two points $x < y$ of the interval every number between $f(x)$ and $f(y)$ is a value of $f$ at a point between them. We do not suppose that $f$ is continuous. Show that it is. Why is it not enough that the values of $f$ fill an interval?
+++ hint
The moving pair cannot be used, for it needs continuity. Take three points $x < y < z$. Can $f(y)$ be the largest of the three values?
+++ hint
Show that $f$ goes strictly up or strictly down. Then use the proof from memory above.
+++
Let $x < y < z$, and suppose that $f(y)$ is larger than $f(x)$ and $f(z)$. Choose a number $c$ below $f(y)$ and above the two others. It is a value at a point between $x$ and $y$, and also at one between $y$ and $z$. So it is taken twice, which is excluded. In the same way $f(y)$ is not the smallest. Hence $f(y)$ always lies between $f(x)$ and $f(z)$.

Suppose $f(a) < f(b)$; otherwise consider $-f$. For $a < y < b$ we get $f(a) < f(y) < f(b)$. For $a < x < y < b$ the value $f(x)$ is below $f(b)$, and $f(y)$ lies between $f(x)$ and $f(b)$, so $f(x) < f(y)$. So $f$ goes strictly up. As it skips no value, it is continuous.

It is not enough that the values fill an interval. On $[0, 1]$ let $f(x) = x$, but exchange the values at $\frac13$ and $\frac23$. Each number from $0$ to $1$ is a value exactly once, and $f$ is not continuous at $\frac13$. Between $0$ and $\frac13$ it skips the numbers from $\frac13$ to $\frac23$.
:::

:::write train proof | Two trains
Two trains stand on a straight track, one at each end. There is no siding. Can they be moved so that they change places? Now a track in the form of the letter Y is given, and each train is shorter than each of the three arms. Give the moves. What has this to do with continuous functions that take no value twice?
+++ hint
Think of the trains as points. On the straight track let $h$ be the place of the second minus the place of the first.
+++
On the straight track the places are numbers that change continuously. The difference $h$ is positive at the beginning and would be negative at the end, so it would be $0$ on the way, and there the trains meet. So it is impossible.

On the Y let the first train stand on arm $A$ and the second on arm $B$. The first goes to the end of $C$. The second goes to $A$. Then the first goes from $C$ to $B$. The moving train never enters the arm on which the other one stands.

If a continuous function $f$ from the Y to the line took no value twice, the difference of the values at the two trains would never be $0$ during these moves. But at the end it has the opposite sign. So there is no such function. The Y cannot be laid out on a line without two of its points falling on the same place.
:::
