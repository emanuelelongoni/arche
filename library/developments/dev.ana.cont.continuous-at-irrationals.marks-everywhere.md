---
id: dev.ana.cont.continuous-at-irrationals.marks-everywhere
title: How bad can a function be?
status: draft
commission: the reading "how-bad-can-function" of the inquiry "continuity" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.ana.cont.continuous-at-irrationals.marks-everywhere/checks/
mathematics: dev.ana.cont.continuous-at-irrationals.marks-everywhere/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: [dev.ana.cont.universal-chord.kilometre-nobody-ran]
---

On a ruler the marks for whole numbers are long. Those for halves are shorter, and those for tenths are shorter still. One can tell from the length of a mark what sort of number it stands for.

Let us go on without end and give every fraction a mark. Over $\frac pq$, in lowest terms and with $q \ge 1$, stands a mark of height $\frac1q$. So the marks over whole numbers have height $1$, over $\frac12$ stands one of height $\frac12$, and over $\frac{37}{100}$ one of height $\frac1{100}$. A number that is no fraction, such as $\sqrt2$, gets no mark. There the height is $0$.

Between any two places there are marks, and between any two places there are places without a mark. Walk along the ruler and look at the [height][^ruler]. It goes up and down without a moment of rest.

[^ruler]: ![ruler]
  The marks up to the denominator $40$, between $0$ and $1$. The line is at the height $\frac16$, and only eleven marks strictly between $0$ and $1$ reach it.

:::write guess line
Is the height continuous anywhere? At which places? Guess before you calculate.
:::

## Few marks are high

Take a place without a mark, say $\sqrt2$, and suppose that somebody allows heights up to $\frac1{100}$. Which marks are higher? Only those of the fractions with denominators below $100$. Between $1$ and $2$ there are only finitely many of these, and none of them is $\sqrt2$. So one of them is nearest to $\sqrt2$, and closer to $\sqrt2$ than this one there is no mark higher than $\frac1{100}$.

The same works for every place without a mark and for every positive height. So near a place without a mark the heights sink to $0$, and this is the height at the place itself. *The height is continuous there.*

And at a fraction $\frac pq$? There the height is $\frac1q$, but as close as one likes there are places without a mark, where it is $0$. So it is not continuous.

:::atom ana.cont.continuous-at-irrationals | Marks everywhere
(a) The height of the marks is continuous exactly at the numbers that are not fractions.

(b) There is no function on the line that is continuous exactly at the fractions.
:::

We have proved the first part. The second is a surprise. Both sorts of numbers lie everywhere, between any two places. Why should they not be able to exchange their roles?

:::pause
The obvious attempt: let $g(x) = 0$ if $x$ is a fraction, and let $g(x)$ be something small if it is not. What goes wrong with "something small"?
+++
Try to copy the ruler: every number that is no fraction gets a positive height, and on a bounded stretch only finitely many heights are above $\frac12$, only finitely many above $\frac13$, and so on. Then the numbers between $0$ and $1$ that are not fractions could be put in a list: first those with a height above $\frac12$, then the new ones above $\frac13$, and so on. But they [cannot be listed](/atom/top.trace.interval-uncountable), since the fractions can, and all numbers between $0$ and $1$ together cannot. So a copy of the ruler is impossible. Some other function might still do it, for a function can be continuous at every fraction without this rule about high places.
:::

## One number for the trouble

To see why every attempt fails, let us measure how bad a function is at a point. Let $f$ be any function on the line. Around the point $x$ put a window, all points closer to $x$ than some $\delta > 0$. In the window look at how far apart the values are: take the least upper bound of all differences $|f(y) - f(z)|$ for $y$ and $z$ in the window. Call it the *spread* in this window. It may be infinite.

Make the window smaller. Then there are fewer values to compare, and the spread can only sink. What it sinks to, the greatest lower bound of the spreads in all the windows around $x$, is called the *oscillation* of $f$ at $x$, and we write $\omega(x)$.

If $\omega(x) = 0$, then in a small window all values are close to each other, and so close to $f(x)$. This says that $f$ is continuous at $x$. In the other direction, if all values in a window differ from $f(x)$ by at most $\varepsilon$, then they differ from each other by at most $2\varepsilon$. So

$$f \text{ is continuous at } x \iff \omega(x) = 0 .$$

:::aloud
$\omega(x)$ | omega of x
$\iff$ | if and only if
:::

We shall call a point *calm* if its oscillation is $0$.

:::pause
What is the oscillation of the height of the marks at $\frac12$? At $\frac pq$? At $\sqrt2$?
+++
In a small window around $\frac12$ there is the mark of height $\frac12$, all others are as low as we like, and there are places with height $0$. So the spread is $\frac12$. In general $\omega\!\left(\frac pq\right) = \frac1q$: marks at least as high as this one stand at finitely many places nearby, so a small window contains no other. And $\omega(\sqrt2) = 0$. So for this function the oscillation *is* the height, at every place. The ruler shows how bad it is.
:::

::live ana-cont/closer

## Catching a calm point

Suppose now that a function $f$ is calm at every fraction. We want to find a calm point that is not a fraction. Then it is clear that no function is calm exactly at the fractions.

One cannot just take a point and hope. We must *catch* it. Put the fractions in a list, $r_1, r_2, r_3, \dots$, and build [a nest of intervals][^nest].

[^nest]: ![nest]
  Each interval lies inside the one before. On $I_n$ the values of $f$ differ by at most $\frac1n$, and $r_1, \dots, r_n$ are all outside.

Begin with an open interval that is not empty. In it there is a fraction other than $r_1$. This fraction is calm, so there is a small window around it in which the values of $f$ differ by at most $1$. Inside this window choose a closed interval around the fraction, longer than a point and so short that it does not contain $r_1$. Call it $I_1$.

Inside $I_1$, away from the ends, there is a fraction other than $r_2$. It is calm, so in the same way there is a closed interval $I_2$ around it, longer than a point, on which the values differ by at most $\frac12$, and which does not contain $r_2$. We take it so short that it lies in the inside of $I_1$, away from the ends. Go on like this. On $I_n$ the values differ by at most $\frac1n$, and $r_n$ is not in it.

The intervals are closed and each contains the next. So there is a point $c$ [in all of them][^nested]. It is not $r_1$, because it is in $I_1$. It is not $r_2$, because it is in $I_2$. It is no fraction at all. And it is calm. For $c$ lies inside $I_n$ and not at an end, because it is in $I_{n+1}$. So a window around $c$ fits into $I_n$, and there the spread is at most $\frac1n$. This holds for every $n$, and so $\omega(c) = 0$.

[^nested]: This is the principle of [nested intervals](/atom/ana.line.nested). It needs closed intervals, with their ends, and it needs a line without gaps.

> A function that is calm at every fraction is calm at some other point as well.

:::pause
Where does this proof break if we exchange the roles again? The height of the marks is calm at all places without a mark, and at no fraction. Try to catch a calm fraction.
+++
Every open interval that is not empty contains a calm point, and around this point there is a closed interval inside it, longer than a point, with a small spread. So a nest can be built, and it catches a calm point. But is this point a fraction? Our argument made sure of what $c$ is not by avoiding one number at each step. To repeat it we would have to avoid all numbers that are not fractions in this way. They cannot be listed, so one never gets through.
:::

We have used only that the fractions can be listed and lie everywhere. For any such set of points the same is true. It is [the simplest case][^baire] of a principle that finds points in large spaces.

[^baire]: The principle is Baire's theorem: in a complete space, countably many closed sets without inner points do not fill any ball. Here one takes the sets of points with $\omega(x) \ge \frac1n$, and each fraction as a set of its own. The first are closed by the problem *Trouble does not stop suddenly* below, and they have no inner points because every open interval that is not empty contains a calm fraction.

::drills calm

## A law makes it all or nothing

So a function can be calm at some points and not at others, in complicated ways. Now let us suppose that the function obeys a law. In a shop the price of any two amounts together is the sum of their prices:

$$f(x + y) = f(x) + f(y)$$

for all real numbers $x$ and $y$. An amount may be negative, if one brings something back. We suppose nothing else, not that $f$ is continuous, and not that a larger amount costs more. Is $f(x)$ just $x$ times the price of one unit?

For fractions it is. First, $f(0) = f(0) + f(0)$, so $f(0) = 0$, and then $f(-x) = -f(x)$. Three times the amount costs three times as much, and in the same way $f(nx) = n f(x)$ for every whole number $n$. So $q$ pieces of the amount $\frac pq$ cost $f(p) = p f(1)$, and one of them costs $\frac pq f(1)$. But what does $\sqrt2$ cost? No number of pieces of this size gives a whole number.

Look at the oscillation. If we go from the point $x$ to $x + h$, the price changes by $f(h)$, wherever we are. So all differences in a window around $x$ are the same as in [the window of the same size around $0$][^shift]. Then *the oscillation is the same at every point*. If one point is calm, all are.

[^shift]: For $y = x + h$ and $z = x + k$ we get $f(y) - f(z) = f(h) - f(k)$, and $x$ does not occur any more.

And which values can it have? Suppose that it is not infinite. Then there is a window around $0$, of half-width $\delta$, with a finite spread $S$. For $|h| < \delta$ we have $|f(h)| = |f(h) - f(0)| \le S$. Now go to the window that is $n$ times smaller. For $|h| < \frac\delta n$ the point $nh$ is in the first window, so $n\,|f(h)| = |f(nh)| \le S$, and $|f(h)| \le \frac Sn$. So the spread in the smaller window is at most $\frac{2S}n$. It sinks to $0$.

> If a function respects addition, its oscillation is $0$ everywhere or infinite everywhere.

There is nothing in between. In the first case the function is continuous, and then everything is decided: $f(x) - x f(1)$ is a continuous function of $x$ that is $0$ at every fraction, and near each $x$ there are fractions, so it is $0$ at $x$ as well.

:::atom ana.cont.additive | One calm point is enough
Let $f(x + y) = f(x) + f(y)$ for all $x$ and $y$. Suppose that $f$ is continuous at one point, or that $f(x) \le f(y)$ for all $x \le y$, or that $f$ is bounded above on some interval that is longer than a point. Then $f(x) = x f(1)$ for all $x$.
:::

(The first condition we have done. For the second: near $0$ the values lie between $-f(1)$ and $f(1)$, so the oscillation at $0$ is finite. The third is a problem below.)

## The wild shop

And if there is no calm point? Then the oscillation is infinite everywhere. In every window, however small, the prices are not bounded. Even more is true. Suppose that $f(a) \ne a f(1)$ for some amount $a$. In the plane take the two arrows from the origin to $(1, f(1))$ and to $(a, f(a))$. They do not point along the same line. With fractions $r$ and $s$ each combination of these arrows

$$\begin{aligned} & r\,(1, f(1)) + s\,(a, f(a)) \\ &\qquad = (r + sa,\; f(r + sa)) \end{aligned}$$

is a point of the graph. With arbitrary numbers $r$ and $s$ the combinations would be all points of the plane. With fractions one comes [as close as one likes to every point of the plane][^dust].

[^dust]: ![dust]
  Some points of one such graph, with $f(1) = 1$ and $f(\sqrt2) = 0$, and the line that a calm function with $f(1) = 1$ would have.

::live ana-cont/wild

Is there such a function? We need prices for all real numbers at once that fit together. Give the amount $1$ the price $1$ and the amount $\sqrt2$ the price $0$. These choices do not disturb each other, since no fraction times $1$ is $\sqrt2$. Then all numbers $r + s\sqrt2$ with fractions $r$ and $s$ have a price, $r$. Take a number that has none yet, give it any price, and go on. That one can come to an end with this is [a theorem][^choice], and it uses the axiom of choice. Its proof tells us that there is such a function, and it does not tell us how to find the price of a given number.

[^choice]: Over the fractions the real numbers form a vector space, and $1$ and $\sqrt2$ [belong to a basis of it](/read/dev.lin.bases.existence.always-a-basis). The prices of the basis can be chosen freely, and then the law decides all the others. For example, let the price of $x$ be the coefficient of $1$ when $x$ is written in the basis.

:::pause
Somebody plots a wild function on a screen. What will be seen?
+++
A black screen, if every point of the graph is drawn as a small dot: in every little square there is a point of the graph. And yet over each place there is exactly one point.
:::

::drills law

## Calm is not smooth

Can a function be bad if it is calm *everywhere*? For a long time it was common to think of a continuous function as a curve that has a direction at most points. But there are continuous functions that have no slope at any point. And they are not rare: [as close as one likes to every continuous function][^most] on $[0, 1]$ there is one. We do not prove it here.

[^most]: [The statement and a proof](/atom/ana.second-proofs.nowhere). The distance of two functions $f$ and $g$ is the largest value of $|f(x) - g(x)|$. The proof uses a nest once more, this time of balls in the space of all continuous functions.

## From memory

:::recall guess
A place without a mark is a calm place: whatever positive height you name, only finitely many marks nearby are as high as this or higher, and a small window contains none of them.
:::

:::note
*One price is enough?* This time you know the price of one unit and that the shop is calm at one single amount, perhaps far away.
:::

:::write whole-proof proof | From one amount to all
Let $f(x + y) = f(x) + f(y)$ for all real $x$ and $y$, and let $f$ be continuous at the point $7$. Show that $f(x) = x f(1)$ for all $x$.
+++ hint
How does $f(x + h) - f(x)$ depend on $x$?
+++
First $f(0) = 0$, since $f(0) = f(0) + f(0)$. For each $x$ and $h$ we have $f(x + h) - f(x) = f(h) = f(7 + h) - f(7)$. If $h$ goes to $0$, the right side goes to $0$, because $f$ is continuous at $7$. So $f$ is continuous at every $x$.

For a whole number $n \ge 1$ we get $f(nx) = n f(x)$ by adding, and $f(-x) = -f(x)$ from $f(x) + f(-x) = f(0) = 0$. For a fraction $\frac pq$ with $q \ge 1$ this gives $q f\!\left(\frac pq\right) = f(p) = p f(1)$, so $f\!\left(\frac pq\right) = \frac pq f(1)$.

For any $x$ choose fractions $x_n$ that converge to $x$. Then $f(x_n)$ converges to $f(x)$, since $f$ is continuous at $x$. But $f(x_n) = x_n f(1)$ converges to $x f(1)$. So $f(x) = x f(1)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The oscillation says how bad a function is at a point: how far apart the values remain in smaller and smaller windows. It is $0$ exactly where the function is continuous.
- A function can be calm exactly at the numbers that are not fractions. The other way round is impossible.
- To catch a point with infinitely many properties, build a nest and take care of one property at each step. This works if the properties can be listed, and if inside every open interval that is not empty there is a closed one, longer than a point, on which the next property holds.
- If the function obeys a law, the law may carry what happens at one point to all others. A function that respects addition is calm everywhere or wild everywhere.
:::

## Problems

:::write closed proof | Trouble does not stop suddenly
Let $f$ be a function on the line and $\varepsilon > 0$. Let $x_1, x_2, x_3, \dots$ be points with $\omega(x_n) \ge \varepsilon$ that converge to $x$. Show that $\omega(x) \ge \varepsilon$. Is it true as well that a limit of points that are not calm is not calm?
+++ hint
Take any window around $x$. Does a window around some $x_n$ fit into it?
+++
Take a window around $x$. For a large $n$ the point $x_n$ lies in it, and a small window around $x_n$ fits into it. In this smaller window the spread is at least $\omega(x_n) \ge \varepsilon$. So in the window around $x$ it is at least $\varepsilon$ too. This holds for all windows around $x$, so $\omega(x) \ge \varepsilon$.

The second is false. For the height of the marks no fraction is calm, and fractions converge to $\sqrt2$, which is calm. This does not contradict the first part: the marks that come close to $\sqrt2$ become lower and lower, so their oscillations do not stay above one $\varepsilon$.
:::

:::write ceiling proof | A ceiling on a short stretch
Let $f$ respect addition, as above. Suppose that there are $a < b$ and a number $M$ such that $f(x) \le M$ for all $x$ from $a$ to $b$. Show that $f(x) = x f(1)$ for all $x$. There is no floor in the assumption. Where does the proof get one?
+++ hint
Move the stretch so that its middle is $0$.
+++ hint
If $h$ is in a window around $0$, so is $-h$.
+++
Let $m = \frac{a + b}2$ and $\delta = \frac{b - a}2$. For $|h| \le \delta$ the point $m + h$ lies between $a$ and $b$, or is one of them, so $f(h) = f(m + h) - f(m) \le M - f(m)$. Call this number $K$. Now $-h$ is also in the window, so $-f(h) = f(-h) \le K$. So $|f(h)| \le K$ for all $|h| \le \delta$.

So the floor comes from the ceiling, because the window around $0$ is the same when it is reflected, and the law turns the sign.

The spread in the window is therefore at most $2K$, so the oscillation at $0$ is not infinite. Then it is $0$ everywhere, $f$ is continuous, and $f(x) = x f(1)$.
:::

:::write growth proof | Interest without jumps
Let $g(x + y) = g(x)\,g(y)$ for all real $x$ and $y$. Suppose that $g$ is continuous at one point and that $g$ is not $0$ everywhere. Show that $g(x) = a^x$ with $a = g(1) > 0$. You may use the logarithm.
+++ hint
Show first that $g(x)$ is never $0$ and never negative.
+++
If $g(c) = 0$ for some $c$, then $g(x) = g(x - c)\,g(c) = 0$ for every $x$, which is excluded. And $g(x) = g\!\left(\frac x2\right)^2$ is a square, so $g(x) > 0$ for every $x$.

Let $f(x) = \ln g(x)$. Then $f(x + y) = f(x) + f(y)$. The logarithm is continuous on the positive numbers, so $f$ is continuous at the point where $g$ is. Hence $f(x) = x f(1)$, and $g(x) = e^{x \ln g(1)} = a^x$ with $a = g(1)$.
:::
