---
id: dev.ana.deriv.sign.under-your-feet
title: What does the sign of a slope say?
status: draft
commission: the reading "what-sign-say" of the inquiry "derivative-first" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.deriv.sign.under-your-feet/checks/
mathematics: dev.ana.deriv.sign.under-your-feet/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You walk over a hill in thick fog. You do not see where you are going. But at every step your feet tell you whether the path goes up, goes down or is level.

After an hour you stop. All the time the path was level under your feet, at every single point. Are you as high as at the start?

You will say yes. But why? Your feet told you something about each point, and at each point only about this point. Nobody told you anything about the hour.

:::write guess line
Could there be a path that is level at every point, and still ends higher than it began? What would it have to look like? One line.
:::

## A path with a hole that nobody sees

Let us try to build such a path. Take a world in which the only numbers are the fractions. For a fraction $x$ with $0 \le x \le 2$ let

$$f(x) = 0 \ \text{ if } x^2 < 2, \qquad f(x) = 1 \ \text{ if } x^2 > 2 .$$

There is no fraction with $x^2 = 2$, so nothing is missing. Go to any point $x$ of this path. A little to the left and a little to the right $f$ has the same value as at $x$. So the slope at $x$ is $0$. [The path is level at every point, and it climbs from $0$ to $1$.][^step]

[^step]: ![step]
  Below the value $0$, above the value $1$. Between the two parts there is no point at which the step could be noticed. The path is even continuous at every fraction.

So your certainty about the hour in the fog does not come from the slopes alone. It comes from the line, which [has no gaps][^gaps]. And we know [a theorem that uses this][^mvt]: the average slope between two points is the slope at some point between them.

[^gaps]: [What is missing between the fractions?](/read/dev.ana.line.supremum.the-missing-border)

[^mvt]: The mean value theorem: if $f$ is continuous for $a \le x \le b$ and has a slope at every point between $a$ and $b$, then $\frac{f(b) - f(a)}{b - a} = f'(t)$ for some $t$ between $a$ and $b$. We found it [between two cameras](/read/dev.ana.deriv.mean-value.two-cameras).

:::pause
Use it. What can you say about the heights at two points of a path if the slope is $0$ at every point? And if it is nowhere negative?
+++
Let $x < y$ be two points. Then $f(y) - f(x) = f'(t)(y - x)$ for some $t$ between them. If all slopes are $0$, then $f(y) = f(x)$. If no slope is negative, then $f(y) \ge f(x)$. If all are positive, then $f(y) > f(x)$.

The second has a way back. If $f$ never falls, no average slope is negative, and so no limit of average slopes is.
:::

:::atom ana.deriv.sign | From every point to the whole way
Let $f$ be continuous on an interval, with a slope at every inner point.

- If the slope is $0$ at every inner point, $f$ is constant.
- The slope is nowhere negative at the inner points if and only if $f(x) \le f(y)$ for all $x < y$.
- If the slope is positive at every inner point, then $f(x) < f(y)$ for all $x < y$.
:::

In the third case we say that $f$ *rises*. The word *interval* matters. On two pieces with a gap between them a function with the slope $0$ can have two different values. And the third line has no way back: $x^3$ rises all the way, but at $0$ it is level.

## Three things for nothing

What looks like a small remark is a tool. If two functions on an interval should be equal, or one larger than the other, ask for the slope of their difference or of their quotient.

*Functions that are their own slope.* $e^x$ is [its own slope][^exp]. So is $5e^x$. Is there a function of quite another kind that grows at each moment as fast as it is large?

[^exp]: The description as a [sum without end](/read/dev.ana.series.e.the-generous-bank), $1 + x + \frac{x^2}2 + \frac{x^3}6 + \cdots$, makes this plausible: the first term has the slope $0$, and each later one has the term before it as its slope. That one may take the slopes term by term needs [a proof](/atom/ana.exchange.derivative).

:::pause
Let $f' = f$ on the whole line. Look at the quotient $\frac{f(x)}{e^x} = f(x)\,e^{-x}$.
+++
By the chain rule $e^{-x}$ has the slope $-e^{-x}$. So by the product rule the slope of the quotient is $f'(x)\,e^{-x} - f(x)\,e^{-x} = 0$. So the quotient is a constant $c$, and $f(x) = c\,e^x$. There is no other kind.
:::

The equation $f' = f$ is a [law of change][^law] with exactly one future for each start, and the whole proof is one line.

[^law]: For other laws one needs more: [When does a law of change fix the future?](/read/dev.ana.contract.picard.one-future)

*Inequalities.* We want to see that $e^x \ge 1 + x$ for every $x$. Let $d(x) = e^x - 1 - x$. Its slope is $e^x - 1$. As $e^x$ rises and $e^0 = 1$, this is positive for $x > 0$ and negative for $x < 0$. So $d$ falls until $0$ and rises from there. Its smallest value is $d(0) = 0$.

*Bending.* The tangent of $e^x$ at $0$ is $1 + x$, and we have just seen that the curve lies nowhere below it. What did we use? Only that the slope grows. This is true in general, and there are [four ways][^bend] to say it.

[^bend]: ![bend]
  A curve that bends upwards, one of its chords, and one of its tangents.

:::atom ana.deriv.convex | Four ways to bend upwards
Let $f$ have a slope $f'$ at every point of an open interval, and let $f'$ have a slope $f''$ there. The following say the same.

- Each chord lies nowhere below the graph between its two ends.
- Each tangent lies nowhere above the graph.
- The slope never falls: $f'(x) \le f'(y)$ for $x < y$.
- $f''(x) \ge 0$ for every $x$.

Such an $f$ is called *convex*.
:::

:::pause
Go round. Why does the third follow from the second? (Take the tangents at two points $x < y$.) And why does the first follow from the third?
+++
The graph lies over the tangent at $x$, so $f(y) \ge f(x) + f'(x)(y - x)$. It lies over the tangent at $y$, so $f(x) \ge f(y) + f'(y)(x - y)$. Add the two. What remains is $(f'(y) - f'(x))(y - x) \ge 0$.

Let $z$ lie between $x$ and $y$. The average slope from $x$ to $z$ is a slope at a point before $z$, and the average slope from $z$ to $y$ is one at a point after $z$. So the first is not larger than the second. A path that climbs first with the smaller and then with the larger average slope passes $z$ on or below the straight way from $x$ to $y$, because the average slope from $x$ to $y$ lies between the two.
:::

The third and the fourth say the same by the theorem on signs, used for $f'$. [The step from the first to the second](/atom/ana.deriv.convex.proof) lets a chord become a tangent. The first form speaks about [points between two points][^between], and needs no slope at all.

[^between]: It says that the region above the graph contains with two points the whole way between them. Such sets are the subject of [What lies between two points, and between many?](/read/dev.geo.between.hull.the-dog-is-home)

::drills sign

## One point alone

Your feet say "up" at one point. Only at this one. Does the path rise around it?

:::atom ana.deriv.false-local-increase | Is a rise at a point a rise around it?
If $f$ has a slope at every point and $f'(0) > 0$, then $f$ rises on some small interval around $0$.
:::

:::pause
What does $f'(0) = 1$ really say about the values near $0$? Where could the function still go down?
+++
It says that $f(h) = f(0) + h + r(h)$ with an error that is small compared with $h$. So $f(h)$ is larger than $f(0)$ for small $h > 0$, and smaller for small $h < 0$. But two points $h$ and $k$ that are both on the right are only compared with $0$, and not with each other. Between them the error may win.
:::

[Here is a function that does it][^wobble]: $f(x) = x + 2x^2\sin\frac1x$, and $f(0) = 0$. The error is at most $2x^2$, so $f'(0) = 1$. For $x \ne 0$ the slope is $1 + 4x\sin\frac1x - 2\cos\frac1x$. At the points $\frac1{2\pi}, \frac1{4\pi}, \frac1{6\pi}, \dots$ it is $1 + 0 - 2 = -1$. So the function goes down again and again, as close to $0$ as you like. The claim is false.

[^wobble]: ![wobble]
  The graph runs between two parabolas that touch each other at $0$. In between it goes up and down without end.

::live ana-deriv/falls

This function has a slope everywhere, and the slope is not continuous at $0$. Near $0$ it goes to and fro between about $-1$ and about $3$. So could a slope be *any* function? Could it, for example, jump from $0$ to $1$ and leave out everything between?

:::atom ana.deriv.darboux | A slope skips no value
Let $a < b$, let $f$ have a slope at every point from $a$ to $b$, and let $c$ lie between $f'(a)$ and $f'(b)$. Then there is a point from $a$ to $b$ at which the slope is $c$.
:::

There are two proofs, and they show two different reasons.

*Tilt the ground.* Let $f'(a) < c < f'(b)$. Look at $g(x) = f(x) - c\,x$. Its slope at $a$ is negative, so just to the right of $a$ it has values smaller than $g(a)$. Its slope at $b$ is positive, so just to the left of $b$ it has values smaller than $g(b)$. Hence neither end is the lowest point. There is a lowest point, because $g$ is continuous. It lies inside, and there the slope of $g$ is $0$. This means $f' = c$. (If $f'(a) > c > f'(b)$, take the highest point. If $c$ is $f'(a)$ or $f'(b)$, there is nothing to show.)

*Turn the chord.* Begin with the tangent at $a$. [Let it become a chord][^chord] from $a$ to $x$, and move $x$ to $b$. Then hold the end at $b$ fast and move the other end from $a$ to $b$, until the chord becomes the tangent at $b$. The slope of the chord changed continuously all the way, from $f'(a)$ to $f'(b)$. So at some moment it was $c$. And the slope of a chord is a slope of $f$ somewhere between its ends.

[^chord]: ![chord]
  The tangent at the left end, some chords from there, some chords to the right end, and the tangent there.

:::pause
In the second proof, what must be continuous, and why is it? Did we use that $f'$ is continuous?
+++
The slope of the chord, as a function of its moving end. For $x \ne a$ it is $\frac{f(x) - f(a)}{x - a}$, and $f$ is continuous. For $x \to a$ it goes to $f'(a)$, because this is what a slope is. For the chords to $b$ it is the same. The two motions meet in the chord from $a$ to $b$. We did not use that $f'$ is continuous. A continuous function skips no value on an interval, and here this is used for the chords.
:::

::live ana-deriv/turn

[The two proofs compared](/atom/ana.deriv.darboux.comparison): the first needs a lowest point. The second explains why the theorem is true although $f'$ may be wild. The slopes of the chords change without a jump, and they are slopes of $f$.

::drills point

## Without up and down

So far a slope was a number, and numbers are positive or negative. Now let the walker move in the plane or in space. At each moment they have a velocity, which is an arrow. What is left?

There is no "up" any more. There need not even be a moment with the average velocity:

:::atom ana.deriv.false-vector | A moment with the average velocity?
Let a point move in the plane from the time $a$ to the time $b$, with a velocity at every moment. Then at some moment between them the velocity is the average velocity.
:::

Go once round a circle with constant speed. The average velocity is $0$, and there is no moment of rest. [The claim is false.](/atom/ana.deriv.false-vector.witness) But everybody would sign this: *who is never faster than* $M$ *does not get farther than* $M$ *times the time.*

:::atom ana.deriv.mean-inequality | A bound for the speed bounds the way
Let $a \le b$, and let $f(t)$ be a point of the plane, of space, or of any space with [lengths][^norm]. Let $f$ be continuous for $a \le t \le b$, with a velocity at every moment between $a$ and $b$, of length at most $M$. Then

$$\|f(b) - f(a)\| \le M\,(b - a) .$$
:::

[^norm]: Here $\|v\|$ is [the length of a vector](/read/dev.ana.near.unit-ball.no-dents).

::live ana-deriv/arrows

:::aloud
$\|f(b) - f(a)\|$ | the length of f of b minus f of a
:::

How can one prove this without the mean value theorem? Go along with the walker and check. Allow them a little more, the speed $M + \varepsilon$, and a head start $\varepsilon$. Say that the time $t$ is *good* if up to $t$ everything was in order: for all $s$ from $a$ to $t$

$$\|f(s) - f(a)\| \le (M + \varepsilon)(s - a) + \varepsilon .$$

Let $a < b$. (For $a = b$ there is nothing to show.) Just after $a$ all is well: $f$ is continuous at $a$, so for a short time $\|f(s) - f(a)\| \le \varepsilon$, and the head start covers this. Let $t$ be the least upper bound of the good times. So $t > a$, and by continuity $t$ itself is good.

:::pause
Suppose that $t < b$. Use the velocity at $t$ to go a little farther.
+++
For small $h > 0$ we have $f(t + h) = f(t) + h\,v + r(h)$, where $v$ is the velocity at $t$ (there is one, because $a < t < b$), and $\|r(h)\| \le \varepsilon h$. So in the time $h$ the walker gets at most $(M + \varepsilon)\,h$ farther. Added to the bound at $t$, this gives the bound at $t + h$. So a little later than $t$ all times are still good, and $t$ is not an upper bound.
:::

So $t = b$, and $\|f(b) - f(a)\| \le (M + \varepsilon)(b - a) + \varepsilon$. This holds for every $\varepsilon > 0$, and so the bound holds without $\varepsilon$. $\blacksquare$

Look back at the fog. With $M = 0$ this proof says again that a path which is level at every point stays where it is. But now one sees how the single points work together: each carries the bound *a little farther*, and the line has no gap at which this could stop. The same creeping proves that if open intervals cover all numbers from $a$ to $b$, then [finitely many of them are enough][^creep].

[^creep]: [In how many ways can one say that the line has no gaps?](/read/dev.ana.line.equivalent-forms.six-promises)

:::recall guess
Among the fractions there is such a path: it has its step where no point is. On a line without gaps there is none.
:::

::drills speed

:::write zero-by-zero proof | Zero over zero
Let $b > 0$, and let $f$ and $g$ be continuous for $0 \le x \le b$, with slopes at every point between $0$ and $b$, and $f(0) = g(0) = 0$. Suppose that $g'(x)$ is never $0$, and that $\frac{f'(x)}{g'(x)}$ goes to $L$ if $x$ goes to $0$ from the right.

1. Show that $g(x) \ne 0$ for $0 < x \le b$.
2. Show that $\frac{f(x)}{g(x)}$ goes to $L$ too. You may use the [mean value theorem for two functions](/atom/ana.deriv.mean-value): as $f(0) = g(0) = 0$, at some $t$ between $0$ and $x$ we have $f(x)\,g'(t) = g(x)\,f'(t)$.
3. Find the limit of $\frac{e^x - 1 - x}{x^2}$ for $x \to 0$ from the right.
4. Let $f(x) = x^2\sin\frac1x$ with $f(0) = 0$, and $g(x) = x$. Does $\frac fg$ have a limit for $x \to 0$ from the right? Does $\frac{f'}{g'}$? What does this say about the rule?
+++ hint
For the first part: what would be true if $g(x) = 0 = g(0)$?
+++
1. If $g(x) = 0 = g(0)$ for some $x > 0$, there would be a point between them with the slope $0$.
2. By the first part and the equation $\frac{f(x)}{g(x)} = \frac{f'(t)}{g'(t)}$ with some $t$ between $0$ and $x$. If $x$ goes to $0$, so does $t$, and the right side goes to $L$. This is [the rule of L'Hôpital](/atom/ana.deriv.lhopital).
3. Use the rule twice. The slopes are $e^x - 1$ and $2x$, both $0$ at $0$. Their slopes are $e^x$ and $2$. So the limit is $\frac12$.
4. $\frac{f(x)}{g(x)} = x\sin\frac1x$ goes to $0$. But $f'(x) = 2x\sin\frac1x - \cos\frac1x$ has no limit. So the rule goes only one way: if the quotient of the slopes has no limit, it says nothing.
:::

## How it hangs together

::proofs carry

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the slope is $0$ at every point of an interval, the function is constant. This needs a line without gaps.
- To compare two functions, look at the slope of their difference or quotient.
- If a function with a slope everywhere bends upwards, its slope never falls. The graph lies nowhere below its tangents and nowhere above its chords.
- A positive slope at one point compares the values near this point only with the value at it. The function need not rise around it.
- A slope need not be continuous, but on an interval it skips no value.
- For arrows the mean value theorem fails: it holds for each coordinate, but perhaps at different moments. For the whole arrow a bound remains: the speed bounds the way.
:::

## Problems

:::write only-exponential proof | Two laws
1. Let $f$ be a function on the whole line with slopes everywhere and $f'(x) = 2x\,f(x)$. Find all such $f$.
2. Let $s$ and $c$ be functions on the whole line with $s' = c$, $c' = -s$, $s(0) = 0$ and $c(0) = 1$. Show that $s^2 + c^2 = 1$ everywhere.
3. Show that there is only one such pair, the sine and the cosine.
+++ hint
For the first look for one solution of the form $e^{\text{something}}$ and divide by it. For the third let $S, C$ be a second pair and look at $(s - S)^2 + (c - C)^2$.
+++
1. $e^{x^2}$ has the slope $2x\,e^{x^2}$. The slope of $f(x)\,e^{-x^2}$ is $2x f(x)e^{-x^2} - 2x f(x)e^{-x^2} = 0$. So $f(x) = c\,e^{x^2}$ with a constant $c$, and all these are solutions.
2. The slope of $s^2 + c^2$ is $2s\,c - 2c\,s = 0$. So it is constant, and at $0$ it is $1$.
3. The differences $u = s - S$ and $v = c - C$ also have $u' = v$ and $v' = -u$. So $u^2 + v^2$ is constant. At $0$ it is $0$. A sum of two squares is $0$ only if both are. The sine and the cosine are one such pair.
:::

:::write speed-camera proof | The shortest time
A car stands at the start of a road of length $1$ and must stand at its end. Its engine and brakes allow a slope of the speed, an *acceleration*, of size at most $1$. Which time does it need at least? The speed has a slope at every moment between start and end, and it is continuous.

1. Show that after the time $t$ the speed is at most $t$, and the way at most $\frac{t^2}2$.
2. Look at the same journey backwards. How far from the end is the car, at most, when the time $t$ is left?
3. Find a bound for the total time $T$. Can it be reached by such a car?
+++ hint
Split the time in the middle.
+++
1. The speed $v$ has $v(0) = 0$ and slopes at most $1$, so $v(t) \le t$. Let $w(t)$ be the way. The slope of $\frac{t^2}2 - w(t)$ is $t - v(t) \ge 0$, and at $0$ it is $0$. So $w(t) \le \frac{t^2}2$.
2. Backwards it is the same: at most $\frac{t^2}2$.
3. In the middle, at $\frac T2$, the car has made at most $\frac{T^2}8$, and at most $\frac{T^2}8$ is left. So $1 \le \frac{T^2}4$, and $T \ge 2$. With $T = 2$ all this would have to be exact. The difference $\frac{t^2}2 - w(t)$ never falls, and it would be $0$ at $0$ and at $1$. So it would be $0$ all the time between, and so would its slope $t - v(t)$. Hence $v(t) = t$ up to the time $1$, and backwards in the same way $v(t) = 2 - t$ after it. At the time $1$ this speed has a kink and no slope. So such a car needs more than $2$. But one can round off the kink in a very short time, and so come as close to $2$ as one likes.
:::
