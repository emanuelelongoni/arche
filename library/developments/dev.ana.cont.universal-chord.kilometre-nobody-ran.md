---
id: dev.ana.cont.universal-chord.kilometre-nobody-ran
title: Why is no value skipped?
status: draft
commission: the reading "why-no-value-skipped" of the inquiry "continuity" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.ana.cont.universal-chord.kilometre-nobody-ran/checks/
mathematics: dev.ana.cont.universal-chord.kilometre-nobody-ran/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

She runs three kilometres in fifteen minutes. She never stops and never turns back, but she does not keep one speed: sometimes she is fast, and sometimes she is slow. On average a kilometre takes her five minutes. Is there somewhere on the way a stretch of exactly one kilometre that takes her *exactly* five minutes? It may begin anywhere, not only at a marker.

And on another day, when she runs two and a half kilometres in twelve and a half minutes? The average is the same.

:::write guess line
What do you think? Must there be such a kilometre in the race of three? And in the race of two and a half?
:::

## Three kilometres

Let $T(x)$ be the time, in minutes, at which she passes the point $x$, where $x$ is measured in kilometres from the start. So $T(0) = 0$ and $T(3) = 15$. She never turns back, so she passes each point once. The kilometre that begins at $x$ takes her

$$w(x) = T(x + 1) - T(x)$$

minutes. Here $x$ goes from $0$ to $2$. Think of a window that is one kilometre wide. It slides along the way, and $w(x)$ is the time that it shows.

:::aloud
$w(x) = T(x + 1) - T(x)$ | w of x equals T of x plus one, minus T of x
:::

First let us cut the way into three kilometres. They take $w(0)$, $w(1)$ and $w(2)$, and

$$w(0) + w(1) + w(2) = T(3) - T(0) = 15 .$$

If one of the three is $5$, we are done. If not, they cannot all be above $5$, and they cannot all be below. So one is above and one is below. For example, they could be $4$, $5\tfrac12$ and $5\tfrac12$.

Have we found a kilometre of five minutes? No. All three miss it. But [the window can slide][^slide] from the first to the second. At the beginning it shows $4$, and at the end $5\tfrac12$. On the way it must show $5$. Must it?

[^slide]: ![slide]
  Above, the time $T$ at each place, with the window at two places. The red heights are the times that it shows. Below, these times for every place where the window can begin. The light dot is a kilometre of five minutes.

It is hard to doubt. If she starts to run a little slower, the window does not jump from $4.9$ to $5.1$. It takes on everything between. But "it is hard to doubt" is not a proof, and the example of the other day will teach us to be careful.

## Two and a half kilometres

She runs the first half kilometre in $2$ minutes and $54$ seconds, the second in $1{:}54$, and so on in turn: $2{:}54$, $1{:}54$, $2{:}54$, $1{:}54$, $2{:}54$. In each half kilometre she keeps a steady speed. Together these are $12{:}30$, as we wanted.

:::pause
How long does the kilometre take that begins at $0$? The one that begins at $\tfrac12$? The one that begins at $\tfrac14$? And any other?
+++
The first two take $2{:}54 + 1{:}54 = 4{:}48$. The one that begins at $\tfrac14$ consists of half of a slow piece, a whole fast piece and half of a slow piece. This is $4{:}48$ again. When the window slides on, it loses a bit at the back and gains a bit in front, and these two bits are always of the same kind, since they are one kilometre apart. So *every* kilometre takes $4{:}48$.
:::

There is no kilometre of five minutes. [Every kilometre][^pattern] of the race is faster than the average kilometre! How can that be? The race is longer than two kilometres, and shorter than three. Two windows leave half a kilometre over, and this one is slow.

[^pattern]: ![pattern]
  Slow halves are dark, fast halves are light. A window of one kilometre always contains one half of each kind in all.

So what was different with three kilometres? There the windows, laid side by side, filled the way without a rest. That gave a window with exactly the average, or one above and one below. The slide is the same on both days. On the second day there is nothing to slide from, because no window is above.

::live ana-cont/window

The argument therefore has two parts: an *account*, which finds two values on different sides if it does not hit the average at once, and the *slide* between them. Let us now prove the slide.

::drills account

## What does "no jump" mean?

Why can the window not jump from $4.9$ to $5.1$? Because a small step of the window changes the time only a little. Let us say this so exactly that one can calculate with it. Somebody demands that the value changes by less than $\varepsilon$. Then we must be able to say how small the step has to be.

:::atom ana.cont.continuous | Continuity
Let $f$ be a function on a set $D$ of real numbers, and let $x$ be a point of $D$. The function is *continuous at* $x$ if for every $\varepsilon > 0$ there is a $\delta > 0$ such that $|f(y) - f(x)| < \varepsilon$ for all $y$ in $D$ with $|y - x| < \delta$. It is *continuous* if it is continuous at every point of $D$.
:::

:::aloud
$\varepsilon$ | epsilon
$\delta$ | delta
$|f(y) - f(x)| < \varepsilon$ | the absolute value of f of y minus f of x is less than epsilon
:::

This says something about $x$ and [its near surroundings][^sequences], and nothing about points far away. For the runner we need an assumption. She never stops, and we take this to mean that she has some slowest pace, say $M$ minutes for a kilometre. Then $|T(y) - T(x)| \le M\,|y - x|$. If $\varepsilon$ is demanded, $\delta = \frac\varepsilon M$ is good enough, at every point. So $T$ is continuous. And [then $w$ is continuous too][^sums].

[^sequences]: One can say the same with sequences: whenever points $x_n$ of $D$ converge to $x$, the values $f(x_n)$ converge to $f(x)$. For distances of any kind this is in [Distances alone](/read/dev.ana.near.limits.distances-alone).

[^sums]: Sums, differences and products of continuous functions are continuous, and so are quotients where the denominator is never $0$, and compositions, where the value of one is put into the next. So all polynomials are continuous.

One consequence we shall use again and again. *If a continuous function is above $c$ at a point, it is above $c$ at all points of its domain that are close enough.* For let $f(x) > c$. Take $\varepsilon = f(x) - c$. Closer than $\delta$ to $x$ the value changes by less than $\varepsilon$, so it stays above $c$. In the same way it stays below $c$ nearby, if it is below $c$ at a point.

## The last point that is not above

Let $f$ be continuous on the interval $[a, b]$, which includes its ends. Let $f(a) < c < f(b)$. We look for a point $s$ with $f(s) = c$. There may be many. How can one lay one's finger on one of them?

Walk from the right end back to the left, and stop at the first point where the function is no longer above $c$. In other words, take the *last* point that is not above. But is there a last one? We know [what to do about such a doubt][^sup]: take the least upper bound. Let $S$ be the set of all $x$ in $[a, b]$ with $f(x) \le c$. It contains $a$, and $b$ is an upper bound. So there is $s = \sup S$, and it lies in $[a, b]$.

[^sup]: A least upper bound makes two promises. Nothing in $S$ is above $s$. And whoever goes below $s$, even a little, has something of $S$ above them. In the real numbers every set that is not empty and has an upper bound [has a least one](/read/dev.ana.line.supremum.the-missing-border).

:::aloud
$\sup S$ | the supremum of S, or: the least upper bound of S
:::

Now ask how $f(s)$ and $c$ compare.

- *Can $f(s) > c$ be?* Then $f$ is above $c$ at all points near $s$. So just below $s$ there is nothing of $S$, and $s$ itself is not in $S$. Then a smaller number would be an upper bound too. But $s$ is the least.
- *Can $f(s) < c$ be?* Then $s$ is not $b$, and $f$ is below $c$ at all points near $s$. [Some of these lie to the right of $s$][^stay], and they are in $S$. But nothing in $S$ is above $s$.

So $f(s) = c$.

[^stay]: ![stay]
  If the value at a point is below $c$, or above $c$, it is so for all points nearby, marked red. So $s$ cannot be the last point of $S$ if the value there is below $c$, and not the least bound if it is above $c$.

:::atom ana.cont.intermediate | No value is skipped
Let $a < b$, let $f$ be continuous on $[a, b]$, and let $c$ be a number between $f(a)$ and $f(b)$. Then there is an $x$ in $[a, b]$ with $f(x) = c$.
:::

(If $f(a) > c > f(b)$, look at $-f$ and $-c$. If $c$ is $f(a)$ or $f(b)$, there is nothing to do.) This is the *intermediate value theorem*.

What did the proof use? Twice that a continuous function stays on its side for a while. And once that there is a least upper bound. The line without gaps is really needed. Among the fractions the function $x^2 - 2$ goes from $-1$ at $1$ to $2$ at $2$, without any jump, and [is never $0$][^gap].

[^gap]: No fraction has the square $2$. The function slips through a gap in the line, not through a jump of its own.

:::pause
Can one *find* a point where the value is $c$, for example to three decimal places?
+++
Let $f(a) \le c \le f(b)$; otherwise look at $-f$ and $-c$. Look at the middle $m$ of the interval. If $f(m) \le c$, go on with the right half, and otherwise with the left. In both cases the new interval has a value that is at most $c$ at its left end and a value that is at least $c$ at its right end. Ten steps make the interval $1024$ times shorter, and more steps are more exact. The intervals lie inside each other and shrink to one point, and since $f$ is continuous, [the value there is $c$](/atom/ana.cont.intermediate.proof-by-bisection). This is a proof as well, and one that a machine can follow, provided it can decide at each middle whether $f(m) \le c$. If it knows $f(m)$ only up to an error, and this error allows values on both sides of $c$, then it cannot tell from this which half to keep. If there are several solutions, it need not lead to the $s$ of the first proof.
:::

::proofs three-ways

::drills slide

## Any race

Now both parts are there, and the race of three kilometres is settled. Nothing in the argument needed the number three.

> Let her run $n$ kilometres, where $n \ge 1$ is a whole number, in $n \cdot m$ minutes, and let $T$ be continuous. Then some kilometre takes exactly $m$ minutes.

For the kilometres that begin at $0, 1, \dots, n - 1$ take together $n \cdot m$ minutes. So either one of them takes $m$ minutes, or one takes more and one takes less, and the window slides from the one to the other.

And if the length is not a whole number? We have seen one race of two and a half kilometres. Was it a lucky find?

:::pause
Let the length be $L = k + r$ with a whole number $k \ge 1$ and $0 < r < 1$. How can she run so that all kilometres take the same time, and not the average time?
+++
Give each kilometre [the same pattern][^family]: the first part, of length $r$, slow, and the rest fast. The pattern repeats after one kilometre, so the window gains in front what it loses behind, and all kilometres take the same time. But the race contains $k + 1$ slow parts and only $k$ fast ones. Something slow is left over at the end. So the average for a kilometre is above the time of every single one.
:::

[^family]: In numbers: let the slow pace be $m + d$ and the fast one $m - \frac{r\,d\,(1 + \frac1k)}{1 - r}$, where $d > 0$ is so small that this is positive. Then the race takes exactly $m L$ minutes, and every kilometre takes $m - \frac{r\,d}{k}$. For $k = 2$, $r = \frac12$, $m = 300$ seconds and $d = 48$ seconds this is the race of the other day.

So the whole numbers are the only lengths of one kilometre and more for which one can be sure. If we take the whole way as the unit, and the window as a part of it, this is an old theorem about curves that begin and end at the same height:

:::atom ana.cont.universal-chord | Level chords
Let $f$ be continuous on $[0, 1]$ with $f(0) = f(1)$. For every whole number $n \ge 1$ there is an $x$ from $0$ to $1 - \frac1n$ with $f(x) = f(x + \frac1n)$. If $0 < \ell < 1$ and $\ell$ is not one of the numbers $\frac1n$, there is such a function with $f(x) \ne f(x + \ell)$ for all $x$ from $0$ to $1 - \ell$.
:::

(For the race take $f(x) = T(nx) - m n x$. That is by how many minutes she is behind a runner with a steady pace. A *chord* joins two points of the curve. It is level if they have the same height. For the second part take a race of $L = \frac1\ell$ kilometres as above, and $f(x) = T(Lx) - m L x$.)

::drills lengths

We have assumed that she never stops. What if she does? Let her run three kilometres steadily, each in $4$ minutes and $40$ seconds, and rest for one minute at a lamp post in the middle, after one and a half. Again she needs fifteen minutes in all. A window without the lamp post shows $4{:}40$, and one with the lamp post inside shows $5{:}40$. The window that ends at the lamp post shows $4{:}40$, for it stops the clock when she arrives there, and the window that begins there shows $5{:}40$. So no kilometre takes five minutes, although the race is three kilometres long. The account is right, and this time the slide fails: $T$ jumps by a minute at the lamp post, and the window [jumps over the five][^rest].

::live ana-cont/window show=rest

[^rest]: Take $T(x)$ as the time when she arrives at $x$. And yet there are five minutes in which she gets exactly one kilometre further. One of the problems below is about this, and [a page of its own](/read/dev.ana.cont.injective-monotone.first-arrivals) tells the run by the clock.

## Choose the function

The theorem itself is seldom the difficult part. The art is to find a function to which one can apply it. Often it is a difference, and one shows that it cannot have the same sign everywhere.

**A point that stays.** Let $f$ be a continuous map from the interval $[a, b]$ to itself. Then some point is not moved. For look at $f(x) - x$, which says how far the point $x$ is moved, and in which direction. The left end cannot be moved to the left, so the difference is not negative there. The right end cannot be moved to the right, so there it is not positive. If it is $0$ at one of the ends, this end stays. If not, it is positive at the left end and negative at the right end, and in between it is $0$ somewhere. (If $a = b$, there is only one point, and it stays.)

:::atom ana.cont.fixed-point | A fixed point
Let $a \le b$, and let $f$ be a continuous map from $[a, b]$ to $[a, b]$. Then there is an $x$ with $f(x) = x$.
:::

There can be [many such points][^many], and nothing is said about how to find them quickly.

[^many]: The map $x \mapsto x$ moves nobody. If a map of $[a, b]$ to itself shortens all distances at least by one factor below $1$, there is exactly one fixed point, and [one gets to it by repeating the map](/read/dev.ana.contract.banach.repeating-a-step).

**Far out.** Has the equation $x^5 - 40x^3 + 7x + 1000 = 0$ a real solution? Nobody wants to calculate it. But if $x$ is very large, $x^5$ is larger than all the rest together, and the sum is positive. If $x$ is very far on the negative side, it is negative. In between there is a zero. With an even degree this fails, since both ends go to the same side: $x^2 + 1$ is never $0$.

:::atom ana.cont.odd-degree | Odd degree
Every polynomial $a_n x^n + \cdots + a_1 x + a_0$ with real coefficients, $a_n \ne 0$ and an odd number $n$ has a real root.
:::

*Proof.* Divide by $a_n$, so that the polynomial begins with $x^n$. Let $M = 1 + |a_0| + \cdots + |a_{n-1}|$ with the new coefficients. If $|x| \ge M$, then $|x| \ge 1$, and the lower terms together are at most $(M - 1)\,|x|^{n-1}$ in size. This is less than $|x|^n$. So at $M$ the polynomial is positive, and at $-M$ it is negative, because $n$ is odd. [In between it is zero][^algebra].

[^algebra]: Together with square roots of positive numbers this is all that one proof of the [fundamental theorem of algebra](/atom/ana.complex.fundamental-algebra.proof-by-galois-theory) needs to know about the real numbers. (Then complex numbers have square roots too.) The rest is done with groups.

::drills choose

## Is it the same as being continuous?

A continuous function skips no value. Is a function that skips no value continuous? Many people have thought of continuity in this way.

:::atom ana.cont.false-converse | Skipping nothing
Let $f$ be a function on the real line such that for all $a < b$ every number between $f(a)$ and $f(b)$ is a value $f(x)$ with $a \le x \le b$. Then $f$ is continuous.
:::

This is false. Let $f(0) = 0$, and for $x \ne 0$ let $f(x) = \sin\frac1x$. On the way to $0$ this wave goes up and down between $-1$ and $1$, [faster and faster][^wave], infinitely often. Every interval that contains $0$ and is longer than a point contains whole waves, and so all values from $-1$ to $1$. On the other intervals the function is continuous. Nothing is skipped. But as close to $0$ as you like the value is $1$ again and again, while $f(0) = 0$. For $\varepsilon = \frac12$ there is no good $\delta$.

[^wave]: ![wave]
  The wave near $0$. In the pale band it cannot be drawn any more. The wave has the height $1$ at the points $\frac{1}{2\pi n + \pi/2}$ with $n = 0, 1, 2, \dots$, and these come as close to $0$ as one likes.

## From memory

:::recall guess
For three kilometres it must exist, and for two and a half it need not.
:::

:::note
*The same proof, another picture.* Do not look back. Say first what the function is, then why it has two signs.
:::

:::write whole-proof proof | Up and down the mountain
A walker starts at the foot of a mountain at eight in the morning and reaches the hut on the top at four in the afternoon. On the next day she starts at the hut at eight and is down at the foot at four, by the same path. She may stop, and even turn back for a while. Show that there is a place on the path at which she is at the same time of the day on both days. Prove also the fact about continuous functions that you use, with a least upper bound.
+++ hint
Let $u(t)$ and $v(t)$ be her distances from the foot, measured along the path, at the time $t$ on the first and on the second day. What do you know about $u - v$ at eight and at four?
+++ hint
A picture without calculation: let both walks take place on the same day.
+++
Let the path have the length $p > 0$. We assume that $u$ and $v$ are continuous functions of the time, for she cannot be suddenly somewhere else. Let $h = u - v$. At eight $h = 0 - p < 0$, and at four $h = p - 0 > 0$.

Let $S$ be the set of all times $t$ from eight to four with $h(t) \le 0$. It is not empty, and four is an upper bound. Let $s$ be its least upper bound. If $h(s) > 0$, then $h > 0$ at all times near $s$, so a smaller time would be an upper bound of $S$ as well. If $h(s) < 0$, then $s$ is not four, and $h < 0$ at some times after $s$, which then belong to $S$. Both are impossible. So $h(s) = 0$, that is, $u(s) = v(s)$.

(In the picture two walkers are on the path on the same day, one from below and one from above. They must meet.)
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that something happens somewhere, find a continuous function on an interval that is on one side at one place and on the other side at another.
- Such a proof has two parts. The account shows that there are two sides, or hits the value at once, and the slide goes from one to the other. When the claim is false, ask which part fails.
- Continuity speaks of a point and what is near it: if the value is above $c$, it stays above $c$ for a while. From this alone, and from a line without gaps, comes a statement about the whole interval.
- An average over the whole need not occur in any part of a given length.
- To skip no value is less than to be continuous.
:::

A runner who never stops has a fastest kilometre. That sounds even simpler than what we have proved. The next page asks why it is true, and when it is not.

## Problems

::problem x.ana.cont.opposite-points

:::write minutes proof | Look at the clock
On another run she starts at the marker $0$ and is at the marker $n$ after $5n$ minutes, for a whole number $n \ge 1$. This time she may stop as often as she likes, and even turn back on the way. Show that there are five minutes in a row between whose beginning and end she gets exactly one kilometre further. Why does it not matter now that she stops?
+++ hint
Use the place as a function of the time.
+++
Let $s(t)$ be the place at the time $t$, for $0 \le t \le 5n$, with $s(0) = 0$ and $s(5n) = n$. Let $h(t) = s(t + 5) - s(t)$ for $0 \le t \le 5(n - 1)$. Then
$$h(0) + h(5) + \cdots + h(5(n - 1)) = n ,$$
because this is $s(5n) - s(0)$. These are $n$ numbers with the sum $n$. Either one of them is $1$, or one is larger than $1$ and one is smaller. The function $h$ is continuous, since she cannot be suddenly somewhere else. So it takes the value $1$.

If she stops, the place stays the same for a while, and this is no jump. The *time of arrival as a function of the place* can jump when she stops, and here it is not used.
:::

:::write table proof | A cut through two cakes
Two cakes lie on a table. For every direction there is a straight cut in this direction that halves the first cake. Assume that there is only one, and that the area that it leaves of the second cake on either side changes continuously when the direction is turned. Show that one straight cut halves both cakes.
+++ hint
Give the cut an arrow. How much of the second cake lies to the left of it? What happens after half a turn?
+++
For the angle $\theta$ let $\ell_\theta$ be the cut in the direction $\theta$ that halves the first cake, with an arrow in this direction. Let $h(\theta)$ be the area of the second cake to the left of $\ell_\theta$, minus the area to the right. By the assumption $h$ is continuous.

After half a turn the direction is the opposite one. The cut is the same line, since it is unique, and only its arrow is reversed. So left and right are exchanged, and $h(\theta + 180°) = -h(\theta)$. So $h(0)$ and $h(180°)$ have different signs or are both $0$. In each case $h$ is $0$ for some angle, and this cut halves both cakes.
:::
