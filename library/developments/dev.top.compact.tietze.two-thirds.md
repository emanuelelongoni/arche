---
id: dev.top.compact.tietze.two-thirds
title: When does a function extend?
status: draft
commission: the reading "when-function-extend" of the inquiry "functions-enough" in docs/proposals/levels
mathematics: dev.top.compact.tietze.two-thirds/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

On a nonempty closed set of numbers a continuous function is given. Can one continue it to the whole line? One can draw how. What is left out consists of gaps. A gap between two points of the set has two ends, so join the two values by a straight line. A gap that goes on for ever has one end, so continue with a constant.

Now let the closed set lie in the plane. Think of a [spiral together with the circle][^spiral] to which it winds, or of a dust of points without any segment. What is left out no longer has two ends. *Between which values should one draw a line?*

[^spiral]: ![spiral]
  A closed set in the plane, a spiral with its limit circle. A continuous function is given on it. The rest of the plane has no ends.

:::write guess line | Always?
Can every continuous real function on a closed part of the plane be continued to the whole plane? What do you expect, and what could go wrong?
:::

## Two ways to fail

The function $\sin \frac1x$ is continuous for $0 < x \le 1$, and bounded. It cannot be continued to $0$, for near $0$ it takes all values from $-1$ to $1$ again and again. *The set is not closed.* The missing point is one at which it touches the rest.

The second failure lies in the *values*. On the two points $0$ and $1$ let a function have the values $0$ and $1$. It can be continued to the interval from $0$ to $1$, but not with only the two values $0$ and $1$. For the interval is [in one piece](/read/dev.top.connected.intervals.nobody-at-a-border).

So we take a *closed* set $A$ in a space $X$, and functions with *real* values.

## A rough guess

What can we do at all? We know only one way to get functions on $X$. If two closed sets have no common point and [the space is normal](/read/dev.top.functions.normal-tests.contour-lines), there is a continuous function that has one value on the first set and another value on the second. That is not much. Let us use it.

Let $h$ be continuous on $A$ with values from $-c$ to $c$. Divide this stretch into [three equal parts][^thirds]. Let $L$ be the set of all points of $A$ with $h \le -\frac c3$, and $H$ the set of all points with $h \ge \frac c3$. Both are closed in $A$, and so in $X$, *because $A$ is closed*. They have no common point. So there is a continuous function $g$ on $X$, with values from $-\frac c3$ to $\frac c3$, that is $-\frac c3$ on $L$ and $\frac c3$ on $H$.

[^thirds]: ![thirds]
  Where $h$ is high, $g$ is $\frac c3$, and where it is low, $-\frac c3$. In the middle both lie between these numbers.

How far is $g$ from $h$ on $A$?

:::pause
Go through the three cases. How large can $|h - g|$ be?
+++
On $H$ the value of $h$ lies between $\frac c3$ and $c$, and $g = \frac c3$. So the difference is at most $\frac{2c}3$. On $L$ it is the same. For all other points of $A$ both numbers lie between $-\frac c3$ and $\frac c3$, and the difference is again at most $\frac{2c}3$.
:::

This is a very rough guess. It is wrong by up to two thirds of the largest value. *But it is defined on all of $X$.*

## Correct the error, again and again

The error $h - g$ is itself a continuous function on $A$, and it is smaller. So do the same with the error. Then with the error of the error.

::live top-functions/correct

Let $f$ be continuous on $A$ with values from $-1$ to $1$. In the first round we get $g_1$ with values up to $\frac13$ and an error of at most $\frac23$. In the second round we get $g_2$ with values up to $\frac13 \cdot \frac23$, and the error is at most $\frac49$. After $n$ rounds
$$\begin{aligned} |f - g_1 - \dots - g_n| &\le \left( \tfrac23 \right)^n & &\text{on } A, \\ |g_n| &\le \tfrac13 \left( \tfrac23 \right)^{n - 1} & &\text{on } X. \end{aligned}$$

After twelve rounds the error is less than one hundredth. And if one goes on for ever? The sum $F = g_1 + g_2 + g_3 + \cdots$ [converges uniformly][^uniform] on all of $X$, so $F$ is continuous. On $A$ no error is left, and $F = f$. Moreover, $|F|$ is at most $\frac13 \left( 1 + \frac23 + \frac49 + \cdots \right) = 1$. *The extension stays within the old bounds.*

[^uniform]: The terms after the $n$-th add up to at most $(\frac23)^n$, at all points at once. A uniformly convergent series of continuous functions has a continuous sum.

:::atom top.compact.tietze | Tietze's theorem
Let $A$ be a closed subset of a normal space $X$. Every continuous function from $A$ to $[-1, 1]$ is the restriction of a continuous function from $X$ to $[-1, 1]$. Every continuous function from $A$ to $\mathbb R$ is the restriction of a continuous function from $X$ to $\mathbb R$.
:::

*And only normal spaces have this property.* For let $A$ and $B$ be disjoint closed sets. The function that is $0$ on $A$ and $1$ on $B$ is continuous on the closed set $A \cup B$. If it can be continued to $X$, the open sets where the extension is less than $\frac12$ and greater than $\frac12$ separate $A$ and $B$. So we have found the [last of the four tests](/read/dev.top.functions.normal-tests.contour-lines) for normal spaces.

:::note
*There is a proof without errors.* Extend not the function but the sets on which it is at most $r$, one for each fraction $r$, as contour lines are drawn. [This proof](/atom/top.compact.tietze.proof-by-sublevel-sets) needs no series.
:::

::drills one-round

## Values without a bound

Let $f$ be continuous on $A$, but not bounded. Then there is no first $c$, and the rounds cannot begin. So press the line together: the map $t \mapsto \frac t{1 + |t|}$ sends $\mathbb R$ to the numbers strictly between $-1$ and $1$, and it can be undone. Let $f'$ be the pressed function. It has a continuous extension $F$ with values from $-1$ to $1$. Now stretch again.

Here is a trap. At points outside $A$ the function $F$ may have the values $1$ or $-1$, *and these cannot be stretched*. What can we do? The points with $|F| = 1$ form a closed set $B$, and it does not meet $A$. So there is a continuous function $u$ that is $0$ on $B$ and $1$ on $A$, with values from $0$ to $1$. The product $uF$ still agrees with $f'$ on $A$, and [it is never $1$ or $-1$][^push]. Now stretch.

[^push]: Where $|F| = 1$, the factor $u$ is $0$. At all other points $|uF| \le |F| < 1$.

:::pause
We have used the separating functions infinitely often in the first part and once more here. Could we have avoided the last use by choosing the extension $F$ well from the start?
+++
In the plane one may be lucky, but the rounds give no control over the points outside $A$. One can only say $|F| \le 1$. So one has to push $F$ away from the ends, and the function $u$ does this without touching $A$.
:::

## Compact, said with functions

On a compact space every continuous real function is bounded. Now we can prove the converse for spaces with a distance. Suppose that $X$ is not compact. Then [there is a sequence without a convergent subsequence](/read/dev.top.compact.three-forms.one-more-axis). Leave out repetitions. The points $x_1, x_2, x_3, \dots$ that remain come close to nothing: every set of these points is closed in $X$. So on the closed set $D$ of all of them *every* function is continuous. Prescribe the value $n$ at the point $x_n$, and continue.

:::atom top.functions.bounded-compact | Bounded functions
A space with a distance is compact if and only if every continuous real function on it is bounded. If it is not compact, it has a sequence of different points at which one can prescribe the values of a continuous function as one likes.
:::

:::recall guess
The answer is yes, whatever the function does. If you thought of $\frac1x$ as an example of what can go wrong, look at its domain: the point $0$ is missing, so it is not a closed part of the line.
:::

::drills targets-and-bounds

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- From a closed subset of a normal space every continuous real function extends to the whole space. Only normal spaces have this property.
- The proof makes a rough guess that is right up to two thirds, and then corrects the error for ever. The corrections become small so fast that their sum is continuous.
- If the set is not closed, or if the values are not in the line, an extension may not exist.
- Values without a bound are first pressed into an interval. Then one has to keep away from its ends.
- A space with a distance is compact exactly if all its continuous functions are bounded.
:::

## Problems

:::write targets proof | Into which spaces can one always extend?
Call a nonempty space $Y$ a *good target* if for every normal space $X$ and every closed $A$ in $X$ each continuous map from $A$ to $Y$ is the restriction of a continuous map from $X$ to $Y$.

(a) Show that $\mathbb R^n$ and the cube $[0, 1]^n$ are good targets.

(b) Let $Y$ be a part of a good target $Z$, and let $r : Z \to Y$ be continuous with $r(y) = y$ for all $y$ in $Y$. Show that $Y$ is a good target.

(c) Show that the cross, the union of the two axes in the plane, is a good target.

(d) Show that any two points of a good target are joined by a path. Which spaces are therefore not good targets?
+++ hint
For (c), find a way to push the whole plane onto the cross that leaves the cross where it is. Let the shorter coordinate become $0$, and shorten the longer one by the same amount.
+++ hint
For (d), take the interval as $X$ and its two ends as $A$.
+++
(a) Extend each coordinate by Tietze's theorem. If the values lie in the cube, replace each extended coordinate $t$ by $0$ if $t < 0$ and by $1$ if $t > 1$.

(b) A continuous map from $A$ to $Y$ is also a map to $Z$. Extend it to $g : X \to Z$. Then $r \circ g$ is continuous with values in $Y$, and on $A$ nothing has changed.

(c) For a point $(x, y)$ let $m$ be the smaller one of $|x|$ and $|y|$. Move both coordinates towards $0$ by $m$. This is continuous. The coordinate with the smaller absolute value becomes $0$, so the new point lies in the cross. For a point of the cross $m = 0$, and it stays where it is. Now use (a) and (b).

(d) Let $y_0$ and $y_1$ be points of a good target. The map from $\lbrace 0, 1 \rbrace$ with $0 \mapsto y_0$ and $1 \mapsto y_1$ is continuous on a closed part of $[0, 1]$. Its extension is a path. So spaces in which some two points are not joined by a path are not good targets, for example two points, each open by itself. (That every two points are joined by a path is not enough. The circle is not a good target, but this is a harder theorem.)
:::

:::write memory proof | From memory
Let $A$ be closed in a normal space $X$, and let $f$ be continuous on $A$ with values from $-1$ to $1$. Prove that $f$ is the restriction of a continuous function on $X$ with values from $-1$ to $1$. You may use separating functions and the theorem on uniformly convergent series.
+++ hint
One round makes an error of at most $\frac23$ of the bound.
+++
*One round.* Let $h$ be continuous on $A$ with $|h| \le c$, where $c > 0$. The sets of the points of $A$ with $h \le -\frac c3$ and with $h \ge \frac c3$ are closed in $X$ and disjoint. So there is a continuous $g$ on $X$ with $|g| \le \frac c3$ that is $-\frac c3$ on the first and $\frac c3$ on the second. In each of the three cases for the value of $h$ one sees that $|h - g| \le \frac{2c}3$ on $A$.

*All rounds.* Apply this to $f$ with $c = 1$, then to $f - g_1$ with $c = \frac23$, and so on. We get $|g_n| \le \frac13 (\frac23)^{n - 1}$ on $X$ and $|f - g_1 - \dots - g_n| \le (\frac23)^n$ on $A$. The series $F = \sum g_n$ converges uniformly, since the bounds have a finite sum. So $F$ is continuous. On $A$ the second estimate gives $F = f$. The bounds add up to $1$, so $|F| \le 1$.
:::

:::write cones proof | A mountain range without a highest peak
Let $X$ be the space of all endless lists $x = (x_1, x_2, \dots)$ of numbers with $x_1^2 + x_2^2 + \dots \le 1$, with the usual distance. Let $e_n$ be the list with $1$ at the place $n$ and $0$ at all others.

(a) Write down a formula for a continuous real function on $X$ that has the value $n$ at $e_n$ for every $n$. Do not use the theorem.

(b) Prove that it is continuous.

(c) Why can there be no such function on the ball in $\mathbb R^m$, whatever different points one takes in place of the $e_n$?
+++ hint
How far are $e_n$ and $e_m$ from each other? Put a cone on each point.
+++
(a) Let $f(x) = \sum_n n \cdot \max(0, 1 - 2 |x - e_n|)$. The term with the number $n$ is $n$ at $e_n$ and $0$ at all points at a distance of at least $\frac12$ from $e_n$.

(b) The distance of $e_n$ and $e_m$ is $\sqrt 2$ for $n \ne m$. So two of the balls of radius $\frac12$ around these points are more than $\sqrt 2 - 1 > \frac25$ apart. A ball of radius $\frac15$ around any point $x$ has a diameter of at most $\frac25$, so it meets at most one of them. In it $f$ is equal to a single term, which is continuous. So $f$ is continuous near each point.

(c) The ball in $\mathbb R^m$ is compact, so every continuous real function on it is bounded. A function with the values $1, 2, 3, \dots$ is not.
:::
