---
id: dev.top.most.pointwise-limit.with-more-patience
title: How discontinuous can a limit of continuous functions be?
status: draft
commission: the reading "how-broken-can-a-limit-be" of the inquiry "baire" in docs/proposals/levels
checks: dev.top.most.pointwise-limit.with-more-patience/checks/
mathematics: dev.top.most.pointwise-limit.with-more-patience/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Let $D(x)$ be $1$ if $x$ is a fraction, and $0$ if not. Nobody can draw this function. All the same it can be made from smooth waves. Take

$$\bigl(\cos(m!\,\pi x)\bigr)^{2n}$$

and let first $n$ go to infinity, then $m$. If $m!\,x$ is a whole number, the cosine is $1$ or $-1$, and all the powers are $1$. If not, the powers tend to $0$. And for a fraction $x$ the number $m!\,x$ is whole from some $m$ on, for any other $x$ never.

So $D$ is a limit of limits of continuous functions. Two limits, one after the other. Could a cleverer choice do it with one?

A single limit can already break something. The powers $x^n$ are continuous on $[0, 1]$, and their limit is $0$ up to the end and [$1$ at the end][^powers]. It jumps at one point.

[^powers]: ![powers]
  The curves $x$, $x^2$, $x^4$, $x^{10}$ and $x^{40}$. The limit is $0$ for all $x < 1$ and $1$ for $x = 1$.

:::write guess line
Suppose that continuous functions $f_1, f_2, \dots$ on the line converge at each single point. Can the limit jump at two points? At every fraction? At every point?
:::

## Too many large jumps

Let us first see about $D$ alone. Suppose that there were continuous functions $f_1, f_2, \dots$ with $f_n(x) \to D(x)$ for each $x$. (By an interval we always mean one of positive length.)

Take a fraction. There the values tend to $1$, so some $f_{n}$ is larger than $\frac23$ at this point. As it is continuous, it is still larger than $\frac23$ on a small closed interval around it. Inside this interval there is a number that is not a fraction. There the values tend to $0$, so [some later $f_n$][^swing] is smaller than $\frac13$ on a small closed interval around it. In this one take a fraction again, and so on.

[^swing]: ![swing]
  An early stage is above the upper line on the first interval, a later one below the lower line on an interval inside it, and so on.

These intervals lie in each other, so they have a common point $x$. At $x$ infinitely many of the $f_n$ are larger than $\frac23$ and infinitely many smaller than $\frac13$. So there the $f_n$ do not converge at all, against what we had supposed. One limit is not enough for $D$.

:::pause
The argument used two fixed numbers, $\frac13$ and $\frac23$: in every interval $D$ has values below the one and above the other. Now take a function that swings less and less around the fractions. We put the fractions on a list, and around the $n$th one there is an interval on which any two values differ by at most $\varepsilon_n$, where the numbers $\varepsilon_n$ tend to $0$. Can there still be two fixed numbers $a < b$ with values below $a$ and above $b$ in every interval?
+++
No. Then in every interval around every fraction there would be two values that differ by more than $b - a$. But as soon as $\varepsilon_n < b - a$, there is an interval around the $n$th fraction without two such values. So we cannot count on finding the next interval as before. This does not show yet that such a function is a limit. The argument can still work on a smaller closed set, and [for some functions of this kind it does][^moved].
:::

[^moved]: Let $C$ and $e$ be the set and the function of the last part. A fraction $q$ lies in the moved set $t + C$ exactly if $t$ lies in $q - C$. These are countably many closed sets, and none of them contains an interval. So by Baire's theorem some $t$ lies in none of them, and then $t + C$ contains no fraction. Move $e$ along with $C$, and let it be $0$ elsewhere. This function is $0$ near every fraction. But on the closed set $t + C$ it takes the values $0$ and $1$ near every point, and so it is no limit of continuous functions.

## With more patience

So try small jumps. Put the fractions on a list $r_1, r_2, r_3, \dots$, each of them once. At $r_1$ build a steep ramp of height $\frac12$, at $r_2$ one of height $\frac14$, at $r_3$ one of height $\frac18$, and add them up. [The first function][^ramps] has one ramp. At each further stage we add one ramp and make each of the earlier ones steeper. In the $k$th function each of the $k$ ramps begins at its fraction and is $\frac1k$ wide. Each of these functions is continuous.

[^ramps]: ![ramps]
  Four ramps, and below them the four steps to which these ramps lead. At each jump the lower value counts, for the step begins only to the right of the fraction. The sum of all the steps increases on every interval, and that cannot be drawn.

What do they converge to? As the widths tend to $0$, the ramp at $r_n$ ends up as a step: $0$ up to and at $r_n$, and $\frac1{2^n}$ after it. So [the limit is][^tail]

$$f(x) = \text{the sum of all } \tfrac1{2^n} \text{ with } r_n < x .$$

[^tail]: Take a point $x$ and a number $M$. From some $k$ on the first $M$ ramps have at $x$ exactly the values of their steps. All the other ramps together have a height of at most $\frac1{2^{M+1}} + \frac1{2^{M+2}} + \cdots = \frac1{2^M}$, and so have all the other steps. So the $k$th function differs from $f$ at $x$ by at most $\frac1{2^M}$. In the same way one sees where $f$ jumps: near $x$ the first $M$ steps change only at $x$ itself, if at all, and the others change $f$ by at most $\frac1{2^M}$.

This function jumps at every single fraction, by $\frac1{2^n}$ at $r_n$, and nowhere else. Nothing seems to stop us now. The fractions were only the beginning, and with more patience and smaller ramps one will get a jump at every point.

That is wrong, and no patience helps. To see why, we must look more closely at how a limit breaks.

## How long must one wait?

Look at the powers $x^n$ on $[0, 1]$ and allow an error of $\frac1{10}$. Say that the stage $N$ is *good enough* at a point $x$ if from there on nothing much happens any more at $x$:

$$|f_m(x) - f_n(x)| \le \tfrac1{10} \quad \text{for all } m, n \ge N .$$

For the powers this says $x^N \le \frac1{10}$, or $x = 1$. So the stage $10$ is good enough from $0$ to about $0.79$, the stage $100$ from $0$ to about $0.98$. And both are good enough at $1$, where nothing happens at all. *Every point has its stage.* But around the point $1$ there is no interval in which one stage would serve for all points. There, and only there, the limit breaks.

::live top-most/waiting

Two things can be seen from this. First, where one stage serves for a whole neighbourhood, the limit cannot jump by much. For then $f$ is close to the single function $f_N$ there, and $f_N$ is continuous. Second, it is not enough that the stage serves *at* the point.

And the definition was made with care. It does not mention the limit $f$, only the stages. That is why the points where the stage $N$ is good enough form a *closed* set: for each pair $m, n$ the condition $|f_m(x) - f_n(x)| \le \frac1{10}$ describes a closed set, because $f_m$ and $f_n$ are continuous, and we take the intersection over all pairs.

::drills wait

## Most points are spared

Now let $f_1, f_2, \dots$ be continuous functions on any complete metric space $X$, not empty, that converge at each point to some $f(x)$. For each error $\frac1k$ and each stage $N$ let $F_{k,N}$ be the set of all points at which the stage $N$ is good enough for this error.

*For one error.* Keep $k$ fixed. The sets $F_{k,1}, F_{k,2}, F_{k,3}, \dots$ are closed, and they fill $X$, since at each point the values converge. So by [Baire's theorem][^backwards] every ball contains a smaller ball that lies in one of them. On this ball one stage serves. Let $G_k$ be the union of all balls that lie in one of the sets $F_{k,1}, F_{k,2}, \dots$ It is open, and we have just seen that it is dense.

[^backwards]: If countably many closed sets fill a complete metric space, then [every ball contains a smaller one that lies in one of the sets](/read/dev.top.most.baire.keep-some-room). The other way to say it: countably many open dense sets have a common point in every ball.

*For all errors.* For another error it may be another ball. But a point that lies in *all* $G_k$ is good for every error, and by the same theorem in its other form there is such a point in every ball. In fact most points are of this kind: the others lie in countably many closed sets without a ball.

*What is good about such a point $x$?* For each $k$ there are a ball $V$ around $x$ and a stage $N$ with $|f_m(y) - f_N(y)| \le \frac1k$ for all $y$ in $V$ and all $m \ge N$. Let $m$ go to infinity, and $|f(y) - f_N(y)| \le \frac1k$. Now go from $f(y)$ to $f(x)$ by the detour over $f_N$:

$$\begin{aligned} |f(y) - f(x)| \le{}& |f(y) - f_N(y)| + |f_N(y) - f_N(x)| \\ &+ |f_N(x) - f(x)| . \end{aligned}$$

The first and the last part are at most $\frac1k$, and so is the middle one if $y$ is close enough to $x$, since $f_N$ is continuous. So near $x$ the sum is at most $\frac3k$. As $k$ was arbitrary, $f$ is continuous at $x$.

:::atom top.most.pointwise-limit | A limit of continuous functions
Let $X$ be a complete metric space, and let continuous functions $f_n : X \to \mathbb R$ converge to $f(x)$ at each point $x$. Then $f$ is continuous at most points of $X$. If $X$ is not empty, there is such a point in every ball.
:::

It is [uniform convergence](/read/dev.ana.exchange.limits.syrup-and-water) that keeps a limit continuous. Nobody has promised it here. But a little of it is always there: up to a given error, on some small ball inside every ball.

So the staircase with a jump at every fraction was already close to the worst. The points where a limit breaks can be everywhere dense. They cannot fill an interval, however small.

:::pause
Did we use that the space is complete, or only that one would like it to be? Let the space consist of the fractions alone, with a list $r_1, r_2, \dots$ of them, and let $f$ be *any* function on it. Find continuous functions that converge to $f$ at each point.
+++
Put the first $k$ fractions of the list in the order of their size. Let $f_k$ take the right values at them, join neighbouring points of the graph by straight pieces, and go on constantly to the left and to the right. Each $f_k$ is continuous, and at the point $r_n$ all of them from the $n$th on have the value $f(r_n)$. So among the fractions every function is a limit of continuous functions, also one that is continuous nowhere, such as the function that is $1$ if the denominator in lowest terms is a power of $2$, and $0$ if not. (If $\frac1{2^j}$ is smaller than the length of an interval, there are integers $m$ and $n$ such that $\frac m{2^j}$ and $\frac13 + \frac n{2^j}$ lie in it. The denominator of the second number keeps its factor $3$.) Without completeness there need not be a single point at which the limit is continuous. The word *most* survives. For the sets $F_{k,N}$ are still closed, and for each $k$ they fill the space. So a point outside $G_k$ lies in some $F_{k,N}$, but no ball around it does. For fixed $k$ and $N$ the points of $F_{k,N}$ without such a ball form a closed set that contains no ball. So the exceptions still lie in countably many closed sets without a ball. But among the fractions it says nothing, since there all points together are such an exception.
:::

::drills spared

## Derivatives

Here is a family of limits that everybody has met. Let $g$ be a function on the line with a derivative at each point. The slope over a step of length $\frac1n$ is

$$n\bigl(g(x + \tfrac1n) - g(x)\bigr),$$

and for a fixed $n$ this is a continuous function of $x$, since $g$ is continuous. For $n \to \infty$ it tends to $g'(x)$. So *a derivative is a limit of continuous functions*, and by the theorem it is continuous at most points of the line and at some point of every interval.

It need not be continuous at all points. Take [$g(x) = x^2\sin\frac1x$][^wave] with $g(0) = 0$. At $0$ the slope of the chord to $x$ is $x\sin\frac1x$, which tends to $0$. So $g'(0) = 0$. But for $x \ne 0$

$$g'(x) = 2x\sin\tfrac1x - \cos\tfrac1x ,$$

and close to $0$ this swings again and again between numbers near $1$ and near $-1$.

[^wave]: ![wave]
  The curve $x^2\sin\frac1x$ lies between two parabolas that touch the axis, so its slope at $0$ is $0$. On the way there it goes up and down without end. For $0 < |x| < 0.02$ the swings are too small to be drawn. The point marks the value $0$ at $0$.

::drills slopes

## Can one read the theorem backwards?

Suppose that a function is continuous at most points. Is it then a limit of continuous functions? One would like it to be, for that would settle everything.

:::note
![ends]
*The ends of the gaps.* The first gaps of Cantor's set. Between the gaps that are drawn there are infinitely many more.
:::

Take [Cantor's set $C$](/read/dev.ana.length.dust.half-a-stick): remove from $[0, 1]$ the open middle third, from each of the two pieces the open middle third, and so on. What is left is closed and contains no interval. Let $e(x)$ be $1$ if $x$ is an end of one of the gaps, and $0$ otherwise. Every point outside $C$ has an interval around it where $e$ is $0$. So $e$ is continuous at all points outside $C$, and these are most points of $[0, 1]$.

And yet $e$ is not a limit of continuous functions. For forget the interval and look at $C$ alone. As a closed set it is a complete space of its own. If continuous functions converged to $e$ on $[0, 1]$, they would do so on $C$, and by the theorem $e$ would be continuous at some point *of the space $C$*. But close to every point of $C$ there are [ends of gaps, and also points of $C$ that are no ends][^both]. On $C$ the function $e$ is as bad as $D$ is on the line.

[^both]: After $n$ steps the point lies in a piece of length $\frac1{3^n}$. The next gap is cut out of this piece, so its two ends are in the piece, and in $C$. Now choose in this piece again and again a third that is kept, in turn the left one and the right one. This leads to a point of $C$. It is no end of a gap, for at an end one chooses from some step on always the left third or always the right one.

The theorem can be used for every closed subset. That is worth remembering: *when you have found what is good at most points, look for a closed set among the bad points, not empty, and begin again on it*. In this way one can even find out that [a function is a polynomial](/read/dev.top.most.vanishing-derivative.name-a-point).

:::recall guess
This was your guess. Compare:
:::

Two jumps are easy, and a jump at every fraction is possible, with smaller and smaller ramps. A jump at every point is not. If you guessed that the fractions are already too many, look at the staircase again and say which line of the theorem it obeys.

:::write whole-proof proof | The theorem, with nothing in front of you
Let $X$ be a complete metric space, not empty, and let continuous functions $f_n : X \to \mathbb R$ converge to $f(x)$ at each $x$. Prove that $f$ is continuous at some point of $X$. Say where Baire's theorem is used, and in which form.
+++ hint
For which points is the stage $N$ good enough for the error $\frac1k$? Say it without the limit $f$.
+++ hint
One point must serve for all errors $\frac1k$ at once.
+++
For $k, N \ge 1$ let $F_{k,N}$ be the set of all $x$ with $|f_m(x) - f_n(x)| \le \frac1k$ for all $m, n \ge N$. It is an intersection of closed sets, so it is closed. For fixed $k$ these sets fill $X$, because the $f_n(x)$ converge. Let $G_k$ be the union of all open balls that lie in some $F_{k,N}$. It is open. **By Baire's theorem for closed sets** every ball contains a ball that lies in some $F_{k,N}$, so $G_k$ is dense. **By Baire's theorem for open dense sets** there is a point $x$ in all $G_k$.

Let $k \ge 1$. Around $x$ there is a ball $V$ inside some $F_{k,N}$. Letting $m \to \infty$ we get $|f(y) - f_N(y)| \le \frac1k$ for all $y \in V$. Since $f_N$ is continuous, $|f_N(y) - f_N(x)| \le \frac1k$ for all $y$ close enough to $x$. For these $y$ we have $|f(y) - f(x)| \le \frac3k$. So $f$ is continuous at $x$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something happens at each point sooner or later, ask how long one has to wait, and collect the points that need not wait longer than $N$.
- Describe these points by comparing the stages with each other, without the limit, and with the sign $\le$. As the stages are continuous, the set is closed.
- A stage that serves at a point says little. A stage that serves around the point says, up to its error, nearly everything.
- For infinitely many errors one needs a point that is good for all of them, and *most points* are.
- What cannot be seen on the whole space may show on a closed subset, which is a complete space too.
:::

## Problems

:::write each-alone proof | Continuous in each variable alone
Let $f(x, y)$ be a function on the plane that is continuous in $x$ for each fixed $y$, and continuous in $y$ for each fixed $x$. It need not be continuous. Show that it is continuous at most points of the plane.
+++ hint
Find continuous functions $f_n$ on the plane that converge to $f$ at each point. Use $f$ only on the lines $x = \frac in$.
+++
For $n \ge 1$ let $f_n(x, y) = f(x, y)$ if $x = \frac in$ with an integer $i$, and between two such lines let $f_n$ be straight in $x$: for $x = \frac{i + t}n$ with $0 \le t \le 1$ let

$$f_n(x, y) = (1 - t)\,f\bigl(\tfrac in, y\bigr) + t\,f\bigl(\tfrac{i+1}n, y\bigr) .$$

On each strip $\frac in \le x \le \frac{i+1}n$ this is continuous, since $f(\frac in, y)$ and $f(\frac{i+1}n, y)$ are continuous in $y$. On the common lines the formulas agree. So $f_n$ is continuous on the plane.

Fix $(x, y)$. The value $f_n(x, y)$ lies between two values $f(x', y)$ and $f(x'', y)$ with $x'$ and $x''$ at most $\frac1n$ away from $x$. As $f$ is continuous in the first variable, both tend to $f(x, y)$. So $f_n \to f$ at each point, and the theorem applies, because the plane is complete. (An example that is not continuous at $(0, 0)$ is $\frac{xy}{x^2 + y^2}$ with the value $0$ there.)
:::

:::write above-zero proof | Where a limit is positive
Let continuous functions $f_n$ on the line converge to $f(x)$ at each $x$. Show that the set of all $x$ with $f(x) > 0$ is a union of countably many closed sets. Conclude in a second way that the function which is $1$ at the fractions and $0$ elsewhere is no limit of continuous functions.
+++ hint
$f(x) > 0$ exactly if there are $k$ and $N$ such that $f_n(x) \ge \frac1k$ for all $n \ge N$.
+++
If $f(x) > 0$, choose $k$ with $\frac1k < f(x)$. Then $f_n(x) \ge \frac1k$ from some $N$ on. Conversely, if $f_n(x) \ge \frac1k$ for all $n \ge N$, then $f(x) \ge \frac1k > 0$. For fixed $k$ and $N$ the set of all $x$ with $f_n(x) \ge \frac1k$ for all $n \ge N$ is closed. There are countably many pairs $(k, N)$.

Let $D$ be the function of the question, and suppose that $f_n \to D$. Then $1 - f_n \to 1 - D$, and $1 - D$ is positive exactly at the numbers that are not fractions. So these would be a union of countably many closed sets. None of them contains an interval of positive length, since every such interval contains fractions. Together with the single fractions they would fill the line, against Baire's theorem.
:::

::problem x.top.most.breaks
