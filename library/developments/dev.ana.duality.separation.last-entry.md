---
id: dev.ana.duality.separation.last-entry
title: Is there always a wall between two convex sets?
status: draft
commission: the reading "where-does-wall-stand" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.duality.separation.last-entry/checks/
mathematics: dev.ana.duality.separation.last-entry/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Take all endless lists of numbers that contain only zeros from some place on, such as $(3, -7, 2, 0, 0, \dots)$. Look at the last entry that is not $0$. If it is positive, call the list *good*.

A sum of two good lists is good, and a good list stays good if one multiplies it by a positive number. So all points between two good lists are good: the good lists form a [convex set][^convex]. The list of zeros is not good.

[^convex]: A set is convex if with any two points it contains the segment between them.

In the plane, if a convex set does not contain $0$, one can [draw a line through $0$][^plane] such that the whole set lies on one side of it. (Points on the line are allowed.) Let us do the same here. Choose weights $f_1, f_2, f_3, \dots$ and look at the numbers

$$f(x) = f_1x_1 + f_2x_2 + f_3x_3 + \cdots .$$

[^plane]: Here is a proof for a convex set $D$ in $\mathbb R^n$ that is not empty and does not contain $0$. We look for a vector $u$ of length $1$ with $u \cdot d \ge 0$ for all $d \in D$. First take only finitely many points of $D$. All their weighted means form a convex set inside $D$. The possible weights form a closed and bounded set, and the mean depends continuously on them, so the set of the means is closed and bounded too. It does not contain $0$, so it has a point $q \ne 0$ that is nearest to $0$. Let $d$ be one of the chosen points and $0 < s \le 1$. Then $q + s(d - q)$ is also a weighted mean, so $|q + s(d - q)|^2 \ge |q|^2$, that is, $2s\,q \cdot (d - q) + s^2|d - q|^2 \ge 0$. Divide by $s$ and let $s$ tend to $0$. This gives $q \cdot d \ge |q|^2 > 0$. So $u = \frac q{|q|}$ serves them all. Now for each $d \in D$ the vectors $u$ of length $1$ with $u \cdot d \ge 0$ form a closed part of the sphere. Any finitely many of these parts have a common point, as we have just seen. Because the sphere is compact, all of them have one.

:::write guess line
Which weights do you choose, so that $f(x)$ is never negative for a good list $x$? Not all weights may be $0$. Write down your first choice and try it.
:::

::live ana-banach/wall

## No wall at all

:::pause none
Suppose that one of the weights is not $0$, say $f_k$. Find a good list $x$ with $f(x) < 0$.
+++
Let $x$ have the entry $t$ at the place $k$, the entry $1$ at the place $k + 1$, and zeros elsewhere. It is good for every $t$, whatever its sign, because its last entry is $1$. And $f(x) = tf_k + f_{k + 1}$. As $f_k \ne 0$, this is negative for a suitable $t$.
:::

:::recall guess
This was your choice. Perhaps it had weights that grow very fast, so that the last entry counts most. But an earlier entry may be as large as one likes, and it may have the sign opposite to that of its weight. If this weight is not $0$, such an entry outweighs the last one, and the sum is negative.
:::

:::atom ana.duality.false-wall | One might think
Let $X$ be a real vector space, and let $A, B \subseteq X$ be convex, disjoint and not empty. There is a linear $f : X \to \mathbb R$ with $f \ne 0$ and $f(a) \le f(b)$ for all $a \in A$ and $b \in B$.
:::

In $\mathbb R^n$ this is true: take the set of all differences $b - a$ as the set $D$ in the note above. Here it is false, with the good lists on one side and the single list of zeros on the other.

What is wrong with the good lists? Whatever [norm][^norm] one chooses, add to a good list a tiny negative entry very far to the right. The list has hardly moved, and it is not good any more. So no good list has a neighbourhood of good lists around it. In the same way, near every bad list there is a good one. The two sorts are mixed like fractions and irrational numbers on the line. *A convex set can be everywhere, and have no room anywhere.*

[^norm]: In a norm the vector $te$ is as short as one likes, if $t$ is small.

::drills lists

## Blow it up

So let us ask for room. From here on all spaces are real, and $f$ always has real values. (A complex space is also a real one, and as such it is meant.) Let $C$ be an *open* convex set in a normed space that contains $0$. How far does it reach in the direction of $x$? Blow $C$ up, or shrink it, by a factor $t$. For large $t$ the copy $tC$ contains $x$. How small can $t$ be made?

$$p(x) = \inf\bigl\{t > 0 : \tfrac xt \in C\bigr\} .$$

This is called the [Minkowski functional][^gauge] of $C$, or its *gauge*. If $C$ is the unit ball, it is the norm. If $C$ is an interval $(-1, 3)$ on the line, then $p(3) = 1$ and $p(-3) = 3$. As $C$ is open, for $t > 0$ the point $x$ lies in $tC$ if and only if $t > p(x)$. So if $p(x) > 0$, it does not lie in the copy with $t = p(x)$ itself. If $C$ reaches endlessly far in the direction of $x$, or if $x = 0$, then $p(x) = 0$, and every factor $t > 0$ will do.

[^gauge]: ![gauge]
  A convex set around $0$ and copies of it blown up by the factors $\frac12$, $1$, $2$. Here $x$ lies on the edge of the copy with the factor $2$, and $p(x) = 2$.

:::write gauge proof | What the number knows
Let $C$ be open and convex with $0 \in C$. Show:

1. $p(x)$ is finite for every $x$, and $p(tx) = tp(x)$ for $t \ge 0$.
2. $p(x + y) \le p(x) + p(y)$.
3. $p(x) < 1$ if and only if $x \in C$.
+++ hint
For the second part take $s > p(x)$ and $t > p(y)$. The point $\frac{x + y}{s + t}$ lies between $\frac xs$ and $\frac yt$.
+++
1. $C$ contains a ball with some radius $r$ around $0$. For $t > \frac{\|x\|}r$ the point $\frac xt$ lies in this ball. So $p(x) \le \frac{\|x\|}r$. For $t > 0$ the condition $\frac{tx}s \in C$ is the condition $\frac x{s/t} \in C$, which gives the factor. And $p(0) = 0$.

2. If $\frac x{s_0} \in C$ and $s \ge s_0$, then $\frac xs$ lies between $0$ and $\frac x{s_0}$, so it is in $C$. So for $s > p(x)$ and $t > p(y)$ both $\frac xs$ and $\frac yt$ lie in $C$. Hence
$$\frac{x + y}{s + t} = \frac s{s + t}\cdot\frac xs + \frac t{s + t}\cdot\frac yt$$
lies in $C$, and $p(x + y) \le s + t$. Now let $s$ and $t$ go down to $p(x)$ and $p(y)$.

3. If $x \in C$, then also $(1 + \varepsilon)x \in C$ for a small $\varepsilon > 0$, since $C$ is open. So $p(x) \le \frac1{1 + \varepsilon} < 1$. If $p(x) < 1$, some $t < 1$ has $\frac xt \in C$, and $x$ lies between $0$ and $\frac xt$.
:::

The first two parts together are the [sublinear bound](/read/dev.ana.measure.hahn-banach.price-of-a-pear) of Hahn and Banach. The first and the third part use only that $C$ is open, contains $0$, and contains with each point the segment to $0$. *The second part is where one needs that $C$ is convex.* And for such a $C$ one can get this back from the second part: if $x$ and $y$ lie in $C$ and $0 \le t \le 1$, then $p((1 - t)x + ty) \le (1 - t)p(x) + tp(y) < 1$, so the point between them lies in $C$.

Now let $z$ be a point outside $C$. On the line through $z$ define $f(tz) = t$. This is allowed: for $t > 0$ we have $f(tz) = t \le t\,p(z) = p(tz)$, because $p(z) \ge 1$, and for $t \le 0$ the left side is not positive and the right side is not negative. So $f$ extends to the whole space, still with $f \le p$. Then

$$f(x) \le p(x) < 1 = f(z) \qquad\text{for all } x \in C .$$

*The set $f = 1$ is the wall.* It goes through $z$ and does not touch $C$. And $f$ is continuous, since $f(x) \le p(x) \le \frac{\|x\|}r$, for $x$ and for $-x$.

::drills gauge

## Two sets

For two disjoint convex sets $A$ and $B$, both not empty, one uses [a trick that you may know][^trick]: look at the set of all differences $a - b$. It is convex, and it does not contain $0$. A wall between this set and $0$ gives a direction for a wall between $A$ and $B$. Choose the sign of $f$ so that $f(a - b) \le 0$ for all $a$ and $b$. This says $f(a) \le f(b)$. Where it stands is another question. With $c = \inf_{b \in B}f(b)$ we have $f(a) \le c \le f(b)$ for all $a$ and $b$, and the wall is $f = c$. If $A$ is open, even $f(a) < c$, because from $a$ one can go a little further in $A$ to a point with a larger $f$.

[^trick]: [How can one show that there is no common point?](/read/dev.geo.helly.walls.nearly-one-point) There three sets are separated in this way.

:::pause open
The good lists tell us that something must be asked. Is it enough that one of the two sets is open, so that the set of differences is open? Is it necessary? And for the gauge we needed a set with $0$ inside. What do you do about that?
+++
One of them is enough, no matter which. If $A$ is open, the set of the $a - b$ is a union of shifted copies of $A$, one for each $b$, and a union of open sets is open. If $B$ is open, take shifted copies of $-B$. It is not necessary: in the plane let $A$ be the points $(0, y)$ with $0 < y < 1$ and $B$ the points $(x, 0)$ with $1 < x < 2$. Neither is open, and the differences fill an open rectangle.

To have $0$ inside, choose $a_0$ and $b_0$ and shift the set by $b_0 - a_0$. The point to be avoided is then $z = b_0 - a_0$ and no longer $0$.
:::

:::atom ana.duality.separation | Walls between convex sets
Let $X$ be a real normed space, or more generally a [locally convex space][^lc], and let $A, B \subseteq X$ be convex, disjoint and not empty.

(b) If $A$ is open, there are a continuous linear $f$ and a number $c$ with $f(a) < c \le f(b)$ for all $a \in A$, $b \in B$.

(c) If $A$ is compact and $B$ is closed, there are a continuous linear $f$ and numbers $c < c'$ with $f(a) \le c < c' \le f(b)$ for all $a \in A$, $b \in B$.
:::

[^lc]: There a point has not one length but many, each measured by a *seminorm*, a function like a norm that may be $0$ for vectors different from $0$. Part (a) of the theorem says which linear functions are continuous there. This generality will be useful, because [weaker ways to converge](/read/dev.ana.duality.mazur.fine-stripes) are of this kind.

In (c) neither set need be open. But in a normed space a compact set and a closed set without a common point [have a positive distance][^thick]. So one can thicken $A$ a little to an open convex set, and then (b) applies. On the compact set $A$ the function $f$ has a largest value, and as $f(a) < c'$ for all $a \in A$, this value is less than $c'$. This is the gap.

[^thick]: In a locally convex space there may be no distance that fits. There each $a \in A$ has an open convex set $V_a$ around $0$ such that $a + 2V_a$ does not meet $B$. Finitely many of the sets $a + V_a$ cover $A$. Let $V$ be the intersection of these finitely many $V_a$. Then $A + V$ is open and convex and does not meet $B$.

:::write half-spaces proof | A closed convex set is made of walls
Let $B$ be a closed convex set in a normed space, not empty and not the whole space. Show that $B$ is the intersection of all half-spaces $\{x : f(x) \ge c'\}$ that contain it, with $f$ bounded and linear.
+++ hint
Take a point outside $B$. Which of the two sets in (c) can it be?
+++
$B$ lies in the intersection, since it lies in each of the half-spaces. Let $x$ be a point outside $B$. The set $\{x\}$ is compact, so by (c) there are $f$ and $c < c'$ with $f(x) \le c$ and $f \ge c'$ on $B$. The half-space $f \ge c'$ contains $B$ and not $x$. So no point outside $B$ lies in the intersection.
:::

So whoever knows all bounded measurements knows all closed convex sets. No other property of the space is needed.

::drills walls

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In infinitely many dimensions a convex set can lie on no side of any wall. What it lacks is room.
- An open convex set around $0$ has a gauge $p(x)$: for $t > 0$ the copy $tC$ contains $x$ if and only if $t > p(x)$. It is sublinear, because the set is convex.
- With the gauge as a bound, the theorem of Hahn and Banach builds the wall.
- A closed convex set is the intersection of half-spaces.
:::

## Problems

:::write touching proof | Closed, disjoint, and no gap
In the plane let $A$ be the set of the points $(x, y)$ with $x > 0$ and $xy \ge 1$, and $B$ the set of the points with $y \le 0$. Both are closed and convex. Show that there is a wall between them, but no wall with a gap, that is, no $f$ and $c < c'$ as in (c). Which assumption of (c) is missing?
+++ hint
How far apart are the two sets?
+++
Both sets are closed and convex. For $A$ one can write $x \ge 0$ in place of $x > 0$, since $xy \ge 1$ excludes $x = 0$. So $A$ is closed. It consists of the points on or above the graph of $\frac1x$ for $x > 0$, and this function is convex, since its second derivative $\frac2{x^3}$ is positive. The set $B$ is a closed half-plane.

The line $y = 0$ is a wall: with $f(x, y) = -y$ we have $f < 0$ on $A$ and $f \ge 0$ on $B$.

The points $(n, \frac1n)$ of $A$ and $(n, 0)$ of $B$ have the distance $\frac1n$. For a linear $f$ the values at these two points differ by at most $\frac{\|f\|}n$. So there is no gap $c' - c > 0$. Neither of the sets is compact.
:::

:::write support proof | A wall that touches
Let $C$ be a closed convex set in a normed space that has an inner point, and let $x$ be a point on its boundary. Show that there is a bounded linear $f \ne 0$ with $f(y) \le f(x)$ for all $y \in C$.
+++ hint
The inner points of $C$ form an open convex set that does not contain $x$. Is every point of $C$ a limit of inner points?
+++
Let $D$ be the set of the inner points of $C$. It is open, convex and not empty, and $x \notin D$. (Convex: if balls around $y$ and $z$ lie in $C$, the points between them have balls in $C$ too.) By (b) for $D$ and $\{x\}$ there is $f$ with $f(y) < f(x)$ for all $y \in D$. So $f \ne 0$.

Let $y$ be any point of $C$ and $y_0$ in $D$, with a ball of radius $r$ around it in $C$. For $0 < t \le 1$ the point $(1 - t)y + ty_0$ has a ball of radius $tr$ around it that lies in $C$, so it is in $D$. For $t \to 0$ it tends to $y$. So $f(y) \le f(x)$, because $f$ is continuous.
:::

:::write lists proof | Good lists come near to everything
Take the lists that end with zeros, with $\max|x_n|$ as length. Show that for every list $x$ and every $\varepsilon > 0$ there is a good list closer to $x$ than $\varepsilon$. Use this to explain without any calculation why no *continuous* linear $f \ne 0$ can satisfy $f \ge 0$ on all good lists.
+++ hint
What happens to $f(x) \ge 0$ if good lists tend to $x$?
+++
Let $x$ have only zeros after the place $n$. Put $\frac\varepsilon2$ at the place $n + 1$. The new list is good, and it has the distance $\frac\varepsilon2$ from $x$.

If $f$ is continuous and $f \ge 0$ on the good lists, then $f \ge 0$ on their limits, that is, everywhere. In particular $f(-x) \ge 0$, so $f(x) = 0$ for all $x$. The calculation in the text shows more: not even a linear function without continuity does it.
:::

What can one see of a sequence if one may only measure it? [A weaker way to converge](/read/dev.ana.duality.mazur.fine-stripes) comes next.
