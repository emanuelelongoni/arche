---
id: dev.ana.operators.bounded.hairs-breadth
title: When is a linear map continuous?
status: draft
commission: the reading "which-linear-maps-continuous" of the inquiry "operators" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.operators.bounded.hairs-breadth/checks/
mathematics: dev.ana.operators.bounded.hairs-breadth/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Three instruments read a curve that you have drawn over the interval from $0$ to $1$. The first shows the height at the right end. The second shows the area under the curve, and what lies below the axis counts as negative. The third shows the slope at the right end.

At night somebody exchanges your curve for another one. It is nowhere further from yours than a hair's breadth. You do not see the difference. Do the instruments see it?

:::write guess line
By how much can each of the three numbers change? Answer in one line for each instrument.
:::

The height changes by a hair's breadth at most, and so does the area, because the interval has the length $1$. But [the slope can be anything][^hair]. Whoever adds $\tfrac{x^n}{n}$ to a curve raises it nowhere by more than $\tfrac1n$, and yet the slope at $x = 1$ grows by $1$. Add a thousand times as much with a very large $n$, and the slope grows by $1000$, still within a hair's breadth.

::live ana-operators/instruments

[^hair]: ![hair]
  Two curves that are close to each other everywhere. At the right end the light one is flat, and the dark one is steep.

This is strange, for the three instruments have much in common. If two curves are added, the numbers are added. If a curve is made three times as high, the numbers become three times as large. They are *linear maps*. In school every linear map $y = ax$ is continuous. Here is one that is not.

## A small ball knows everything

Let $V$ and $W$ be [vector spaces with a length][^norm], and $T : V \to W$ a linear map. Continuous at the point $0$ means that the images are as short as we like if the vectors are short enough. What does this say about long vectors, and about other points?

[^norm]: A [norm](/read/dev.ana.near.unit-ball.no-dents) $\|x\|$. The distance of $x$ and $x'$ is $\|x - x'\|$. Our curves are continuous functions. For curves over $0 \le x \le 1$ we take as length the largest height above or below the axis, if nothing else is said. The slope is meant for curves that have one, for example for polynomials. Scalars are real numbers.

A linear map cannot treat them in another way. A long vector is a multiple of a short one. So [make it short, look at the image, and make it long again][^shrink]. And the difference of two images is the image of the difference. So whatever happens far away happens near $0$ as well, only smaller.

[^shrink]: ![shrink]
  On the left the vector $x$ and a multiple of it in a small ball round $0$. On the right their images, in the same proportion.

:::atom ana.operators.bounded | A factor for all vectors
A linear map $T : V \to W$ between normed spaces is *bounded* if there is a number $C \ge 0$ with $\|Tx\| \le C\,\|x\|$ for all $x$ in $V$. The least such number is its *norm* $\|T\|$. It is the least upper bound of the lengths $\|Tx\|$ of the images of all $x$ with $\|x\| \le 1$.
:::

:::aloud
$T : V \to W$ | T, from V to W
$\|Tx\| \le C\,\|x\|$ | the norm of T x is at most C times the norm of x
:::

The two descriptions agree, because $\frac x{\|x\|}$ has the length $1$ if $x \ne 0$. A number that bounds the images of the vectors of length $1$ is a factor for all.

:::note
*An unlucky word.* No linear map except $0$ is bounded as a function: $T(1000x)$ is a thousand times as long as $T(x)$. What is bounded is the stretching.
:::

:::pause
Suppose that $T$ has *no* such factor. Find vectors $y_1, y_2, y_3, \dots$ that become as short as you like, while their images all have the length $1$.
+++
The number $n$ is not a factor. So there is an $x$ with $\|Tx\| > n\,\|x\|$. Divide $x$ by the length of its image: $y_n = \frac x{\|Tx\|}$. Then $\|Ty_n\| = 1$ and $\|y_n\| = \frac{\|x\|}{\|Tx\|} < \frac1n$.

For the slope we had such vectors at once: the curves $\tfrac{x^2}2, \tfrac{x^3}3, \tfrac{x^4}4, \dots$
:::

So without a factor $T$ is not even continuous at $0$: the $y_n$ go to $0$, and their images stay away from $T(0) = 0$. And with a factor $C$ everything is as good as it can be, for $\|Tx - Tx'\| = \|T(x - x')\| \le C\,\|x - x'\|$. There is nothing in between.

:::atom ana.operators.continuous | Continuous means: there is a factor
For a linear map $T : V \to W$ between normed spaces the following say the same.

- $T$ is continuous.
- $T$ is continuous at the point $0$.
- $T$ is bounded.
- There is an $L$ with $\|Tx - Tx'\| \le L\,\|x - x'\|$ for all $x$ and $x'$.

The least such $L$ is $\|T\|$.
:::

For maps that are not linear these are very different things. [The function $x^2$][^square] is continuous on the line, and no factor will do.

[^square]: [We asked](/read/dev.ana.near.limits.distances-alone) which maps keep the sequences that settle, and which promise one $\delta$ for all points.

::drills factor

## How far does a matrix stretch?

Take the matrix $A = \begin{pmatrix} 1 & 2 \\ 3 & -4 \end{pmatrix}$, and let the length of a vector of the plane be the largest of its entries, all taken without their signs. Then the vectors of length at most $1$ [fill a square][^image]. The norm of $A$ says how large a square one needs for their images.

[^image]: ![image]
  The square of all vectors of length at most $1$, its image, and the smallest square round the middle that contains the image. Its sides are seven times as long. The two dots belong together.

:::pause
How large is the norm, and which vector is stretched the most?
+++
For a vector with the entries $s$ and $t$ between $-1$ and $1$ the image has the entries $s + 2t$ and $3s - 4t$. The first is at most $1 + 2$ in size, the second at most $3 + 4$. And $7$ is reached, by $s = 1$, $t = -1$. So the norm is $7$.
:::

So every row wants its own signs, and the row with the largest sum of absolute values wins. If one takes another length, for example the sum of the entries without their signs, then it is the columns that count. The vectors $(1, 0)$ and $(0, 1)$ go to the columns, with the lengths $4$ and $6$, and all other vectors only mix the two. So the norm is $6$. ([For every matrix](/atom/ana.operators.eg-row-sums).) The norm of a map belongs to the map *and* to the two lengths.

::drills matrix

::live ana-operators/stretch

## It depends on what you call near

Now look at the three instruments again, and measure the distance of two curves in another way: by the area between them. [Curves with a small area][^spikes] can be high at one place.

[^spikes]: ![spikes]
  Curves that all have the height $1$ at the right end.

| | length: largest height | length: area |
|---|---|---|
| height at the end | factor $1$ | no factor |
| area | factor $1$ | factor $1$ |
| slope at the end | no factor | no factor |

(As a *length*, the area counts what lies below the axis as positive too. For the slope take the curves $\tfrac{x^n}n$, in both columns.)

:::pause
Give the reason for "no factor" at the height, if the area is the length.
+++
The curves $x^n$, for growing $n$. Their length is $\tfrac1{n + 1}$, and the instrument shows $1$ for all of them. A factor $C$ would have to satisfy $1 \le \tfrac C{n + 1}$ for all $n$.
:::

::live ana-operators/instruments show=near

This has a consequence that one feels before one can say it. Think of [the evenings with a dimmer][^dimmer], where the area between two curves was the distance. We added the switch and everything else that was missing. What light has such a new point *at one moment*? There is no way to say it with limits. Evenings with the same limit may show quite different lights at this moment, for the height at a moment is not continuous for this distance. The area can be continued to the new points.

[^dimmer]: They were [incomplete](/read/dev.ana.near.nested.nowhere-to-meet), and we [added what was missing](/read/dev.ana.near.completion.the-horizon). A linear map with a factor promises one $\delta$ for all points. So it can be continued to the completion, if its values lie in a complete space.

## Finitely many directions

Is there a linear map of the plane that is not continuous? You will not find one.

:::atom ana.operators.finite-dimension | Where every linear map has a factor
Let $V$ be a normed space.

- If $V$ has a finite basis, every linear map from $V$ to a normed space is bounded.
- If $V$ has no finite basis, there is a linear map from $V$ to the numbers that is not bounded.
:::

*Proof of the first part.* Let $b_1, \dots, b_n$ be a basis, and $x = t_1b_1 + \dots + t_nb_n$. Then $Tx = t_1T(b_1) + \dots + t_nT(b_n)$. Let $M$ be the largest of the finitely many lengths $\|T(b_i)\|$. (If $V$ is only $\{0\}$, there is nothing to prove.) So

$$\|Tx\| \le M\,(|t_1| + \dots + |t_n|) .$$

The sum $|t_1| + \dots + |t_n|$ is a length on $V$ too. And [in finite dimension any two lengths][^one-nearness] differ by a factor at most. So this sum is at most $K\,\|x\|$, with a number $K$ that does not depend on $x$. Hence $\|Tx\| \le MK\,\|x\|$. $\blacksquare$

[^one-nearness]: [We proved this](/read/dev.ana.near.unit-ball.no-dents) when we compared lengths. It says that a short vector cannot have large coordinates.

:::pause
The polynomials have the infinite basis $1, x, x^2, x^3, \dots$ What breaks for the slope at $1$?
+++
Two things. The images of the basis are $0, 1, 2, 3, \dots$, and there is no largest one. And small polynomials can have large coordinates. For example, $(x - x^2)^n$ is never larger than $\tfrac1{4^n}$ on our interval, but the sum of its coordinates, without signs, is $2^n$.
:::

For the second part we use what linear algebra gave us as a present: [the values on a basis can be chosen freely][^free]. Take infinitely many different members $b_1, b_2, b_3, \dots$ of a basis, and give $b_n$ the value $n\,\|b_n\|$, and $0$ to all other members. That is a linear map. A factor for it would have to be at least $n$, for every $n$.

[^free]: [Any values on a basis](/read/dev.lin.bases.maps.any-values) belong to exactly one linear map. That *every* space has a basis [needs the axiom of choice](/read/dev.lin.bases.existence.always-a-basis). The slope of polynomials needs no such help.

So the freedom of linear algebra and the demand of analysis go together only as long as the directions are finitely many. After that, one may prescribe any values, but one can no longer expect the map to be continuous.

::drills directions

## The solutions tell

A linear map $f$ from $V$ to the numbers is called a *functional*. One equation $f(x) = 0$ has a set of solutions. In the plane it is a line through $0$, in space a plane through $0$, if $f$ is not $0$. It divides the space, and a point beside it has a positive distance from it.

And for the slope? The solutions are the curves that end flat. Take your curve, whatever slope it has at the end. [Is there a curve within a hair's breadth that ends flat?][^flat]

[^flat]: ![flat]
  A light curve, and a dark one close to it, which is flat at the right end.

:::pause
Find such a curve. Then do the same for every functional that has no factor.
+++
If your curve has the slope $s$ at the end, subtract $s \cdot \tfrac{x^n}n$. This changes the slope to $0$, and no height by more than $\tfrac{|s|}n$.

In general, if $f$ has no factor, there are vectors $y_n$ with $\|y_n\| < \tfrac1n$ and $f(y_n)$ equal to $1$ or $-1$. If it is $-1$, take $-y_n$ instead. So let $f(y_n) = 1$. Then
$$f\bigl(x - f(x)\,y_n\bigr) = f(x) - f(x) \cdot 1 = 0 ,$$
and $x - f(x)\,y_n$ is closer to $x$ than $\frac{|f(x)|}n$, if $f(x) \ne 0$. (If $f(x) = 0$, there is nothing to do.)
:::

::live ana-operators/instruments show=flat

So the solutions of this one equation lie close to *every* point of the space. No ball, however small, is free of them. And yet they are not everything. One cannot draw such a "plane".

:::atom ana.operators.closed-kernel | Closed, or everywhere
Let $V$ be a normed space, let $f$ be a linear map from $V$ to the numbers, and let $H$ be the set of all $x$ with $f(x) = 0$. Then $f$ is bounded if and only if $H$ is closed. If $f$ is not bounded, every ball of positive radius contains a point of $H$.
:::

One half we have just seen: if $f$ has no factor, $H$ comes close to every point without being everything, so it [is not closed][^closed]. For the other half let $f$ be continuous, and let the $x_n$ in $H$ converge to $x$. Then $f(x) = \lim f(x_n) = 0$. So $x$ lies in $H$.

[^closed]: A set is [closed](/read/dev.ana.near.nested.nowhere-to-meet) if limits of its points belong to it.

::proofs short-vectors

Both statements turn on the same vectors: short, and with the value $1$. Whoever has them can spoil the continuity. And they can move every point into the set of solutions, at almost no cost.

::drills solutions

:::recall guess
The height and the area change by at most a hair's breadth. The slope can change by any amount.
:::

:::write any-slope proof | Any value at almost no cost
Let $f$ be a linear map from $V$ to the numbers that is not bounded.

1. Let $c$ be any number. Show that the solutions of $f(x) = c$ also come close to every point of $V$.
2. Now let the values lie in a larger space. Let $V$ be the polynomials, with the largest height over $0 \le x \le 1$ as length, and let $T(p) = (x \cdot p)'$ be the slope of $x \cdot p(x)$, again a polynomial, measured in the same way. Show that $T$ is linear and not bounded, and that $T(p) = 0$ only for $p = 0$.
3. So the solutions of $T(p) = 0$ form a closed set, although $T$ is not continuous. Where did our argument use that the values of $f$ are numbers?
+++ hint
In the third part, try to move a point $x$ with $T(x) \ne 0$ into the solutions in the same way. What would you have to know about the images of the short vectors?
+++
1. Let $y_n$ be as before, with $\|y_n\| < \tfrac1n$ and $f(y_n) = 1$. The vector $x + (c - f(x))\,y_n$ has the value $c$, and its distance from $x$ is at most $\frac{|c - f(x)|}n$.
2. The slope and the multiplication by $x$ respect sums and multiples. For $p = x^n$ we get $T(p) = (n + 1)\,x^n$. The length of $p$ is $1$, and the length of $T(p)$ is $n + 1$. So there is no factor. If $x \cdot p$ has the slope $0$ everywhere, it is constant, and at $x = 0$ it is $0$. So $p(x) = 0$ for all $x \ne 0$. A polynomial with infinitely many zeros is $0$.
3. When we took a multiple of $y_n$ to cancel $f(x)$. If a number is not $0$, every number is a multiple of it. In a larger space the images of the short vectors may point in any direction, and no multiple of them need be $T(x)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A linear map shows near $0$ everything that it does.
- It is continuous exactly if one factor serves for all vectors.
- No factor means: vectors as short as you like with images of length $1$.
- Whether there is a factor depends on the lengths, not only on the map.
- With a finite basis there is always one. Without a finite basis some linear map has none.
:::

## Problems

:::write rows proof | Make the sum zero
Let $V$ be the space of all rows of numbers $(x_1, x_2, x_3, \dots)$ in which only finitely many are not $0$. Let $f(x) = x_1 + x_2 + x_3 + \cdots$, and let $e = (1, 0, 0, \dots)$.

1. Let the length of a row be the largest of its entries, all taken without their signs. Find a row with the sum $0$ that is closer to $e$ than $\tfrac1{1000}$.
2. Now let the length be the sum of the entries, without their signs. How close to $e$ can a row with the sum $0$ come?
3. Is $f$ continuous in the first case? In the second?
+++ hint
In the first case you may use as many places as you like.
+++
1. Subtract $\tfrac1{2000}$ in $2000$ places. For example take $\left(\tfrac{1999}{2000}, -\tfrac1{2000}, \dots, -\tfrac1{2000}, 0, \dots\right)$ with $1999$ negative entries. The sum is $0$, and the distance from $e$ is $\tfrac1{2000}$.
2. The distance is at least $1$. If $f(u) = 0$, then $1 = f(e) - f(u) = f(e - u)$, and a sum is never larger than the sum without signs. So $\|e - u\| \ge 1$. The row $u = 0$ has the distance $1$.
3. In the first case it is not: the row with $n$ entries $1$ has the length $1$ and the value $n$. In the second it is, with the factor $1$.
:::

:::write slopes proof | When may one exchange a slope and a limit?
Let $V$ be the space of the functions on $0 \le x \le 1$ that have a continuous derivative. The slope is not continuous if the length is the largest height. So change the length. Let $\|f\|_1$ be the largest height of $f$ plus the largest height of $f'$.

1. Show that $f \mapsto f'(1)$ has a factor now.
2. Let $f_n \to f$ and $f_n' \to g$ uniformly, with $f_n$ in $V$. Show that $f$ has a derivative, and that it is $g$.
3. Show that $V$ with the length $\|f\|_1$ is complete.
4. The waves $\tfrac1n \sin(n^2x)$ go to $0$ uniformly. Why is this no contradiction to the second part?
+++ hint
Areas pass to a uniform limit. How does one get $f_n$ back from $f_n'$?
+++
1. $|f'(1)|$ is at most the largest height of $f'$, and so at most $\|f\|_1$.
2. As a uniform limit of continuous functions $g$ [is continuous][^exchange], so it has an area. For every $x$ we have $f_n(x) = f_n(0) + \int_0^x f_n'(t)\,dt$. If $f_n'$ is nowhere further than $r$ from $g$, the two areas from $0$ to $x$ differ by $r$ at most. So in the limit $f(x) = f(0) + \int_0^x g(t)\,dt$. So the slope of the right side at $x$ is $g(x)$, by the fundamental theorem.
3. Let $f_1, f_2, \dots$ settle for this length. Then the $f_n$ settle for the largest height, and so do the $f_n'$. The continuous functions with the largest height as length are a complete space. So $f_n \to f$ and $f_n' \to g$ uniformly, and by the second part $g = f'$. Hence $f$ is in $V$, and $\|f_n - f\|_1 \to 0$.
4. Their slopes do not converge uniformly. At $0$ they are $n$.

So here is a promise that is enough for slopes: that the *slopes* converge uniformly. (It is not necessary. And if the slopes converge uniformly, the $f_n$ need only converge at a single point. Then they converge uniformly too.)
:::

[^exchange]: [We exchanged two limits](/read/dev.ana.exchange.limits.syrup-and-water) to see it. There we asked what must be promised before one may exchange a slope with a limit.

:::write again proof | Integrate again and again
Let $V$ be the space of the continuous functions on $0 \le x \le 1$, with the largest height as length. Let $T$ take $f$ to the function $(Tf)(x) = \int_0^x f(t)\,dt$, and let $T^n$ mean that $T$ is applied $n$ times.

1. Show that $T$ has the norm $1$.
2. Find the norm of $T^n$. (What does $T^n$ make of the function $1$?)
3. Add up $1 + T1 + T^21 + T^31 + \cdots$, where $1$ is the constant function. Which function do you get, and which equation between $f$ and $Tf$ does it satisfy?
+++ hint
If $|f(x)| \le g(x)$ for all $x$, what can you say about $Tf$ and $Tg$?
+++
1. $|(Tf)(x)|$ is at most $x$ times the largest height, so at most $\|f\|$. For $f = 1$ we get $(Tf)(x) = x$, with the largest height $1$.
2. It is $\frac1{n!}$. Applied to $1$ again and again, $T$ gives $x, \frac{x^2}2, \frac{x^3}6, \dots, \frac{x^n}{n!}$. So $T^n1$ has the length $\frac1{n!}$. And no other function of length $1$ does better. For if $|f(x)| \le g(x)$ everywhere, then also $|(Tf)(x)| \le (Tg)(x)$. Begin with $|f(x)| \le \|f\|$ and do this $n$ times: $|(T^nf)(x)| \le \|f\|\,\frac{x^n}{n!}$.
3. It is $1 + x + \frac{x^2}2 + \frac{x^3}6 + \cdots = e^x$. It satisfies $f = 1 + Tf$: the sum converges uniformly, because its terms have the lengths $\frac1{n!}$. Since $T$ is linear and continuous, it may be applied to the sum term by term, and this only moves every term one place further. This is [the law of change $f' = f$ with the beginning $f(0) = 1$](/read/dev.ana.contract.picard.one-future), written with an area.

A map whose norm is $1$ can become very small when it is repeated. ([The same map, with more details](/atom/x.ana.operators.volterra).)
:::
