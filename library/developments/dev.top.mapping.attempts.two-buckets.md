---
id: dev.top.mapping.attempts.two-buckets
title: What are attempts worth that do not settle?
status: draft
commission: the reading "what-limits-of-attempts-solve" of the inquiry "function-spaces" in docs/proposals/levels
mathematics: dev.top.mapping.attempts.two-buckets/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

Play the film of an emptying bucket backwards. Water comes in through the hole, and at the height $x$ the level rises [with the speed][^units] $2 \sqrt x$. The film begins with an empty bucket, but you know this only up to a small error. So you make attempts, one after the other. For even $k$ the $k$th attempt begins at the height $\frac1{k^2}$ and then follows the law exactly. The height at the time $t$ is

$$x_k(t) = \left( t + \tfrac1k \right)^2 .$$

[^units]: If one measures time and height in suitable units. The law was compared with [that of a cooling cup of tea](/read/dev.ana.contract.picard.one-future).

For odd $k$ the $k$th attempt begins at $0$, stays there, and also follows the law. At the time $1$ you read $1.21$, then $0$, then about $1.174$, then $0$, for $k = 10, 11, 12, 13$. *The errors go to $0$, and the results go nowhere.*

::live top-mapping/attempts

:::write guess line | What are they worth?
Which half of the attempts is wrong? And what can one still learn from attempts that do not settle, if one does not see such halves at a glance?
:::

## Neither half is wrong

The function $t^2$ begins at $0$, and its speed $2t$ is $2 \sqrt{t^2}$. So it is a solution. The function $0$ is one too. For each $c$ between $0$ and $1$ the bucket may stay empty until the time $c$ and fill then, with the height $(t - c)^2$. These are [all the solutions][^fan] from the start $0$.

[^fan]: ![fan]
  The solutions from the start $0$, for the times from $0$ to $1$. The even attempts come down to the upper edge of the fan. The odd ones lie on the lower edge.

:::pause
Why are there no others? Look at $\sqrt x$ after the last moment $c$ at which the bucket is empty.
+++
The speed is never negative, so the height never decreases. After $c$ it is positive, and there $\sqrt x$ has the derivative $\frac{x'}{2 \sqrt x} = 1$. It begins at $0$ at the time $c$. So $\sqrt{x(t)} = t - c$.
:::

So the attempts are not to blame. The law allows more than one future, and the attempts jump between two edges of the fan. In this example we could see it. In general we have a law, some method that makes attempts, and a proof that the errors tend to $0$. What follows from this alone?

## What is an attempt?

Let $J$ be the interval from $t_0$ to $t_0 + h$ with $h > 0$, let $B$ be a closed ball in $\mathbb R^n$ with the centre $x_0$, and let $F(t, x)$ be a continuous law with values in $\mathbb R^n$, for $t \in J$ and $x \in B$. A *solution* is a function $x$ on $J$ with values in $B$, with $x(t_0) = x_0$ and $x'(t) = F(t, x(t))$, where at the two ends of $J$ the derivative is taken from one side. This is the same as a continuous function that satisfies [an equation without a derivative](/read/dev.ana.contract.picard.one-future),

$$x(t) = x_0 + \int_{t_0}^t F(s, x(s)) \, ds.$$

*Measure an attempt by this equation.* For a continuous function $x_k$ from $J$ to $B$ let the *error* $\varepsilon_k$ be the greatest distance of the two sides on $J$. To show that the errors tend to $0$, it is enough to find larger numbers that do. We do not ask how well $x_k'$ agrees with the law. Many methods produce polygons, and a polygon can have corners, at which it has no derivative.

The law must be given on the whole ball, also where a height is negative. So for the bucket that fills we take $2 \sqrt{|x|}$, and for a bucket that runs out $-2 \sqrt{\max(x, 0)}$. The second law has the speed $0$ at all heights $x \le 0$.

- A solution with a slightly wrong start $a$ has the error $|a - x_0|$.
- *Euler's polygon* with $k$ equal steps begins at $x_0$, and it keeps the speed $F$ of the beginning of each step until its end. (For the bucket that runs out it may cross the height $0$ within a step. Then it finishes this step with the old speed, and it stands still from the next step on.) Suppose that $|F| \le M$ and that $Mh$ is at most the radius of $B$. Then the polygons stay in $B$, and their errors tend to $0$ for $k \to \infty$. This is a problem at the end.

## Do not compare, choose

The usual plan is to show that each attempt is near the next one, with differences that shrink by a fixed factor. One gets this for the usual iteration, on a short time, if the speeds at two places differ by at most $L$ times the distance. At the height $0$ the law $2 \sqrt{|x|}$ is not of this kind. And we know that the whole sequence need not converge. *So give up the sequence and keep a subsequence.*

[For this we need](/read/dev.top.mapping.ascoli.notes-in-a-grid) values in a compact set and common margins. The values lie in the ball $B$. And the margins come for nothing. The set of all $(t, x)$ is compact, so the speed is bounded, $|F| \le M$. For two times $s$ and $t$ the integrals differ by at most $M |t - s|$, and the way $x_k(t) - x_0$ differs from its integral by at most $\varepsilon_k$. So

$$|x_k(t) - x_k(s)| \le M |t - s| + 2 \varepsilon_k.$$

:::pause
This is not quite a common margin. Let an error $\varepsilon$ be given. For which $k$ is the right side less than $\varepsilon$ if $t$ is near $s$? What do you do with the others?
+++
From some number $N$ on we have $2 \varepsilon_k < \frac\varepsilon2$, and then all $t$ with $M |t - s| < \frac\varepsilon2$ will do. *The others are finitely many*, and each of them is continuous. Take the common part of finitely many more margins.
:::

So a subsequence converges uniformly to a continuous function $x$ with values in $B$. What do we know about $x$? Put the attempts of this subsequence into the equation and let $k$ tend to infinity. The law is uniformly continuous on the compact set of all $(t, x)$, so $F(s, x_k(s))$ tends to $F(s, x(s))$, uniformly in $s$. The integrals converge, and the errors disappear. *The limit satisfies the equation exactly.*

:::atom top.mapping.attempts | Limits of attempts are solutions
Let $x_1, x_2, \dots$ be attempts for a continuous law, with values in the closed ball $B$ of $\mathbb R^n$ and with errors that tend to $0$.

(a) A subsequence converges uniformly.

(b) If a subsequence converges uniformly, its limit is a solution.

(c) If there is only one solution, the whole sequence converges uniformly to it.

(d) The set of all solutions is compact for the greatest distance. So for each time $t$ the values $x(t)$ of all solutions form a compact set.
:::

:::recall guess
No half is wrong. Attempts that do not settle still tell the truth: *each limit of a part of them is a solution.* That they do not settle proves something too, namely that there is more than one solution.
:::

::drills what-attempts-tell

## If there is only one place to go

Look at part (c). Suppose that $x$ is the only solution, but the attempts do not converge to it. Then infinitely many of them keep a distance of at least some $\eta > 0$ from $x$. These are attempts too, with errors that tend to $0$. So a part of them converges, and the limit is a solution. It has at least the distance $\eta$ from $x$. This would be a second solution.

*Nobody has estimated how far an attempt is from the solution.* The proof says that the attempts arrive, and it does not say when.

Is there a law where this helps? There should be only one solution, although for no $L$ do the speeds at two places always differ by at most $L$ times the distance. Play the film forwards. The bucket runs out with the speed $-2 \sqrt x$. Suppose that two buckets with this law begin at the same height. If one were ever higher than the other, it would fall faster.

:::pause
Make this a proof. Let $x$ and $y$ be two solutions for the law $-2 \sqrt x$ with the same start. Look at the derivative of $(x - y)^2$.
+++
It is $2 (x - y)(x' - y') = -4 (x - y) \left( \sqrt x - \sqrt y \right)$. The two brackets have the same sign or are both $0$. So the derivative is never positive, and $(x - y)^2$ does not increase. It begins at $0$ and is never negative. So it stays $0$.
:::

Attempts may also come below $0$, so we need the same for the law $-2 \sqrt{\max(x, 0)}$ at all real heights. The proof stays the same. The derivative of $(x - y)^2$ is now $-4 (x - y) \left( \sqrt{\max(x, 0)} - \sqrt{\max(y, 0)} \right)$. The last bracket is $0$ or has the sign of $x - y$, since $\sqrt{\max(x, 0)}$ never decreases when $x$ grows.

So for the bucket that runs out, *every* method converges whose errors tend to $0$. The slope of $-2 \sqrt x$ near $0$ has no bound, and it does not matter.

## A law that is only continuous

Now we use attempts to prove that something exists. Suppose only that the law is continuous. Is there a solution at all? By the theorem it is enough to find *any* attempts whose errors tend to $0$.

Here is a simple method. *Act on old news.* At the time $t$ use the speed that was right at the time $t - \frac1k$. Until the time $t_0 + \frac1k$ there is no news, so $x_k$ stands still at $x_0$. After that let

$$x_k(t) = x_0 + \int_{t_0}^{t - 1/k} F(s, x_k(s)) \, ds.$$

On the right side there are only values that are already known. So one computes $x_k$ on [one short interval after the other][^delay], without solving any equation. What is missing in the integral is a piece of length at most $\frac1k$, so the error is at most $\frac Mk$. We only have to make sure that the motion does not leave the ball. With a speed of at most $M$, a ball of radius $r$ is safe for the time $\frac rM$.

[^delay]: ![delay]
  The law $x' = x$ from the start $1$, with delays of $\frac12$, $\frac14$ and $\frac18$. The thick line is the solution.

:::atom ana.contract.peano | Peano: some future there is
Let $B$ be the closed ball in $\mathbb R^n$ with the centre $x_0$ and the radius $r > 0$. Let $F(t, x)$ be continuous for $t_0 \le t \le t_0 + c$ and $x$ in $B$, with $c > 0$ and $|F| \le M$ for some $M > 0$. Let $h$ be the smaller of $c$ and $\frac rM$. Then there is a solution on $[t_0, t_0 + h]$ with $x(t_0) = x_0$ and with values in $B$.
:::

::drills old-news

## What can be reached?

Part (d) follows from (a) and (b). A solution is an attempt with the error $0$. So by (a) each sequence of solutions has a subsequence that converges uniformly, and by (b) the limit is a solution. Hence the set of solutions is compact. The value at the time $t$ depends continuously on the solution, for $|x(t) - y(t)|$ is at most the greatest distance of $x$ and $y$. So the values at the time $t$ form a compact set too. For the bucket that fills from the start $0$ the heights that can be reached at the time $1$ are all numbers $(1 - c)^2$ with $0 \le c \le 1$. They fill the interval $[0, 1]$, with both its ends. *There is a greatest height that can be reached.* It is not a limit that is only approached.

## Infinitely many buckets

The ball $B$ in $\mathbb R^n$ was compact. In infinite dimension it is not. Is the compact ball only a convenience of the proof?

:::atom top.mapping.false-everywhere | Is it true?
"Let $E$ be a normed space in which every Cauchy sequence converges, and let the law $F : E \to E$ be continuous. Then from each start there is a solution for a short time."
:::

:::pause
Put infinitely many buckets side by side. The state is the list $x = (x_1, x_2, \dots)$ of their heights. All lists of real numbers that tend to $0$ are allowed, with the greatest $|x_n|$ as the norm. The $n$th bucket has the speed $\sqrt{|x_n|} + \frac1n$, and all begin empty. How high is the $n$th bucket at least at the time $t$?
+++
Since the inflow $\frac1n$ is positive, the height $x_n$ is positive for $t > 0$. There $\sqrt{x_n}$ has a derivative greater than $\frac12$. So $x_n(t) \ge \frac{t^2}4$, *for every* $n$. This list does not tend to $0$. So at no time $t > 0$ is there a state that a solution could have.
:::

In this space every Cauchy sequence converges. It converges in each place of the list, uniformly for all places, and a uniform limit of lists that tend to $0$ tends to $0$ too. The law itself is harmless. The list of the speeds tends to $0$ if the list of the heights does. And if two states differ by at most $\delta$, their speeds differ by at most $\sqrt \delta$. So it is even uniformly continuous, and it is bounded on each ball. Attempts can be made as before, by acting on old news. On each short interval one integrates a known continuous function whose values are lists that tend to $0$. Take Riemann sums for which the longest piece becomes as short as one likes. Two such sums differ by at most the length of the interval times the greatest difference between values of the function at two times whose distance is at most the sum of the two longest pieces. The function is uniformly continuous, so this is small for late sums. Hence the sums are a Cauchy sequence, and their limit is such a list again.

*Only one step breaks:* the values do not lie in a compact set. At no time $t > 0$ does any part of the states $x_k(t)$ converge. Suppose that a part converges to a list $a$, and look at the $n$th bucket alone. Its heights are attempts for a law on the line, with errors that tend to $0$. So by the theorem a part of this part converges to a solution for the $n$th bucket, and $a_n \ge \frac{t^2}4$. This holds for every $n$, and so $a$ does not tend to $0$. In infinite dimension the claim is false.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Measure an attempt by the integral equation. Then methods with corners and delays can be treated together.
- Let the law be continuous and let the attempts lie in one closed ball of $\mathbb R^n$. If their errors tend to $0$, a subsequence converges uniformly, and each such limit is a solution. The common margin comes from a bound for the speed.
- If moreover there is only one solution, the whole sequence converges to it. No estimate of the distance is needed.
- A law that is only continuous still has a solution for a short time, in finite dimension. In infinite dimension this can fail.
:::

## Problems

:::write memory proof | From memory
Let $F$ be a continuous real function on the set of all $(t, x)$ with $0 \le t \le 1$ and $|x| \le 1$. Let $x_1, x_2, \dots$ be continuous functions from $[0, 1]$ to $[-1, 1]$ with
$$\left| x_k(t) - \int_0^t F(s, x_k(s)) \, ds \right| \le \frac1k \quad \text{for all } t.$$
Prove that some subsequence converges uniformly to a function $x$ with $x(0) = 0$ and $x'(t) = F(t, x(t))$. Suppose then that there is only one such function $x$, and prove that the whole sequence converges to it.
+++ hint
A bound for $|F|$ gives the common margin.
+++
$F$ is continuous on a compact set, so $|F| \le M$ for some $M$. For all $s, t$ and $k$ we have $|x_k(t) - x_k(s)| \le M |t - s| + \frac2k$. Let $\varepsilon > 0$ and $s$ be given. For $k > \frac4\varepsilon$ the right side is less than $\varepsilon$ if $M|t - s| < \frac\varepsilon2$. The finitely many other $x_k$ are continuous at $s$. So there is a common margin at $s$, and all values lie in $[-1, 1]$. By the theorem of Arzelà and Ascoli a subsequence converges uniformly to a continuous $x$.

$F$ is uniformly continuous, so along the subsequence $F(s, x_k(s)) \to F(s, x(s))$ uniformly in $s$, and the integrals converge. Hence $x(t) = \int_0^t F(s, x(s)) \, ds$ for all $t$. So $x(0) = 0$, and $x'(t) = F(t, x(t))$, since the integrand is continuous.

If the whole sequence did not converge to the only solution $x$, there would be $\eta > 0$ and infinitely many $k$ for which $x_k$ has at least the distance $\eta$ from $x$. By what we have proved, a part of these would converge uniformly to a solution. It would have at least the distance $\eta$ from $x$, and there is no other solution.
:::

:::write polygons proof | Euler's polygons
Let $F(t, x)$ be continuous for $t \in J = [t_0, t_0 + h]$ and $x$ in the closed ball $B$ with the centre $x_0$ and the radius $r$, with $|F| \le M$ and $Mh \le r$. Divide $J$ into $k$ equal parts. Euler's polygon $x_k$ begins at $x_0$, and on each part it moves with the constant speed that $F$ has at the beginning of this part.

(a) Show that $x_k$ stays in $B$, and that the errors $\varepsilon_k$ of the polygons tend to $0$.

(b) What follows for the bucket that runs out, with the law $-2 \sqrt{\max(x, 0)}$, from the start $1$ and for the times from $0$ to $2$?

(c) Which solution do the polygons find for the bucket that fills, with the law $2 \sqrt{|x|}$, from the start $0$?
+++ hint
In (a) compare $F$ at the time $s$ with $F$ at the beginning of the part to which $s$ belongs. How far apart are these times, and these places?
+++ hint
In (b) you need a large ball. With $r = 20$ one may take $M = 10$.
+++
(a) The speed is at most $M$, so $|x_k(t) - x_0| \le Mh \le r$ as long as the polygon is defined, and it never leaves $B$. For $s \in J$ let $\sigma$ be the beginning of its part. Then $|s - \sigma| \le \frac hk$ and $|x_k(s) - x_k(\sigma)| \le \frac{Mh}k$. The law is uniformly continuous. So the greatest difference $\eta_k$ of its values at two points with such distances in time and place tends to $0$. The polygon is $x_0$ plus the integral of $F(\sigma, x_k(\sigma))$ over $s$ from $t_0$ to $t$. So its error is at most $h \eta_k$.

(b) For the ball from $-19$ to $21$ we have $|F| \le 2 \sqrt{21} < 10$, and $10 \cdot 2 \le 20$. So the polygons are attempts. The law does not increase with $x$, and as on this page there is only one solution. It is $(1 - t)^2$ for $t \le 1$ and $0$ after that. So the polygons converge uniformly to it. *They also find the moment at which the bucket is empty*, although the law is not tame there. This does not follow from uniform convergence alone. Let $\tau_k$ be the first time at which $x_k$ is $0$. On a step that begins at the height $a > 0$ the square root of $x_k$ has the derivative $-\frac{\sqrt a}{\sqrt{x_k}} \le -1$ as long as $x_k > 0$, since $x_k \le a$. It begins at $1$, so $\tau_k \le 1$. And for each $\delta$ with $0 < \delta < 1$ the solution is at least $\delta^2$ up to the time $1 - \delta$, so late polygons are positive until then. Hence $\tau_k \to 1$.

(c) At the height $0$ the speed is $0$. So every polygon stands still for ever, and they find the solution $0$. That a method converges does not mean that it has found all solutions.
:::

:::write between proof | What lies between can be reached too
Let $F$ be a bounded continuous real function of $t$ and $x$, for $0 \le t \le 1$ and all real $x$. Let $x$ and $y$ be two solutions on $[0, 1]$ with $x(0) = y(0) = 0$ and $x(1) < y(1)$, and let $c$ be a number between $x(1)$ and $y(1)$. Show that there is a solution $z$ with $z(0) = 0$ and $z(1) = c$.
+++ hint
Go backwards in time from the height $c$. The solution must not leave the region between $x$ and $y$. Change the law outside of this region.
+++ hint
Let $s$ be the last time at which $x$ and $y$ meet. For a time $t \ge s$ and a height $p$ above $y(t)$ use the speed $F(t, y(t))$, and below $x(t)$ use $F(t, x(t))$.
+++
If $c = x(1)$ or $c = y(1)$, take $z = x$ or $z = y$. So let $x(1) < c < y(1)$.

Let $s$ be the last time with $x(s) = y(s)$. Then $x < y$ on $(s, 1]$, for $x(1) < y(1)$. For $s \le t \le 1$ let $G(t, p) = F(t, q)$, where $q$ is the number between $x(t)$ and $y(t)$ that is nearest to $p$. This $G$ is continuous and bounded. By Peano's theorem, used backwards in time and with a large ball, there is a function $z$ on $[s, 1]$ with $z' = G(t, z)$ and $z(1) = c$.

*It stays between.* Suppose that $z(t) > y(t)$ for some $t$. Let $t'$ be the first time after $t$ with $z(t') = y(t')$. It exists, since $z(1) = c < y(1)$. Between $t$ and $t'$ we have $z > y$, so $z' = F(t, y(t)) = y'$ there, and $z - y$ is constant. But it is $0$ at $t'$ and positive at $t$, a contradiction. In the same way $z$ is never below $x$.

So $z' = F(t, z)$ on $[s, 1]$, and $z(s) = x(s) = y(s)$. If $s = 0$, then $z(0) = 0$, and we are done. If $s > 0$, let $z = x$ before $s$. At $s$ the derivatives from both sides are $F(s, x(s))$. So $z$ is a solution on $[0, 1]$ with $z(0) = 0$ and $z(1) = c$.

The same holds for any other common start $a$. Use the law $F(t, a + u)$ for the start $u = 0$, and add $a$ to its solutions. By Peano's theorem with a large ball there is at least one solution on $[0, 1]$. So the heights that can be reached at the time $1$ always form an interval, which may be a single point.
:::
