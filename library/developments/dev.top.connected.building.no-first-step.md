---
id: dev.top.connected.building.no-first-step
title: Can a space be in one piece although one cannot walk across it?
status: draft
commission: the reading "what-lies-one-piece-without" of the inquiry "connected" in docs/proposals/levels
mathematics: dev.top.connected.building.no-first-step/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Walk to the left along the curve $y = \sin \frac1x$. Between $x = 0.02$ and $x = 0.01$ it goes up and down about $8$ times. Between $0.002$ and $0.001$ it does so about $80$ times. On the way to $0$ [there is no last wave][^curve].

[^curve]: ![curve]
  The curve for $0 < x \le 1$, and the wall. Near the wall no pen can follow.

Now add a wall: all points $(0, y)$ with $-1 \le y \le 1$. Let $K$ consist of the curve for $0 < x \le 1$ and of the wall. This space is known as the *topologist's sine curve*.

Is $K$ in one piece? One can walk along the curve, so in a painting without borders the curve has only one colour, say blue. Can a point of the wall be red? It would need a disc in which all points of $K$ are red. But every disc around it contains points of the curve. So the wall is blue too, and $K$ is [in one piece][^piece].

[^piece]: A space is *connected*, or in one piece, if it has a point and every painting in two colours, in which each point has a neighbourhood in its own colour, uses only one of them. [Can a space be painted so that nobody lives at a border?](/read/dev.top.connected.intervals.nobody-at-a-border)

Good. Now start on the wall and step onto the curve. Where do you go first?

:::write guess line | The first step
Is there a path in $K$ that leads from a point of the wall to a point of the curve? Guess, and say how it begins, or what stops it.
:::

## Points that are touched

Let us look at the two halves of the argument one by one. The first said that every disc around a point of the wall contains points of the curve. Is this true for each point of the wall?

Take the point $(0, y)$ of the wall, and a small number $a > 0$. We look for a point of the curve at the same height, nearer to the wall than $a$. So we need $\sin \frac1x = y$ with $0 < x < a$. Do not begin with $x$. Begin with the angle. Some angle has the sine $y$, and one may add as many full turns as one likes. Take an angle $\theta$ with $\sin \theta = y$ and $\theta > \frac1a$. Then $x = \frac1\theta$ does it.

:::atom top.trace.aim | Every height, as near as one likes
For every $y$ with $-1 \le y \le 1$ and every $a > 0$ there is a number $x$ with $0 < x < a$ and $\sin \frac1x = y$.
:::

Choose the height yourself, and come nearer.

::live top-connected/near-wall

The second half said that a touched point cannot have another colour. For this it does not matter that we have a curve and a wall. A point *touches* a set $A$ if each of its neighbourhoods contains a point of $A$. The points that touch $A$ form [the *closure* $\overline A$][^closure].

[^closure]: The closure contains $A$, and it is the smallest closed set that does. [Which points does a set touch?](/read/dev.top.nearness.touching.from-outside)

:::atom top.connected.building | Adding points that are touched
Let $A$ be a connected part of a space, and let $B$ consist of $A$ and of some points that touch $A$. Then $B$ is connected.
:::

Indeed, let $B$ be painted, each point with a neighbourhood in its own colour. The part $A$ has one colour. A further point $b$ has a neighbourhood in its own colour, and in it lies a point of $A$. So $b$ has the colour of $A$.

One may add all points of the closure, or only some, or a single one. The curve together with *one* point of the wall is in one piece.

:::pause
We have shown that the interval $[0, 1]$ is connected by a proof with a least upper bound. Suppose that we only knew it for $(0, 1)$. How do we get it for $[0, 1]$ in one line?
+++
The points $0$ and $1$ touch $(0, 1)$.
:::

::drills touched

## No first step

Now the path. Suppose that $\gamma$ is a path in $K$ that begins on the wall and arrives on the curve. At the time $t$ it is at $(x(t), y(t))$, and both coordinates depend continuously on $t$.

At first one would like to walk backwards from the end, along the curve towards the wall, and ask at which height one arrives. There seems to be no answer. But this is a feeling and no proof. The path may stand still, turn round, or go back to the wall many times.

So let us look for the moment that matters, [the *last* moment on the wall][^last]. The times $t$ with $x(t) = 0$ have a least upper bound $s$. There are such times as near to $s$ as one likes, so $x(s) = 0$, since $x$ is continuous. After $s$ the path is on the curve for good: $x(t) > 0$ for all $t > s$.

[^last]: ![last]
  The height of the path as time goes on. Just after $s$ it has to stay in the narrow strip, and it has to reach $1$ and $-1$.

At the moment $s$ the path is on the wall, at a definite height $y(s)$. And $y$ is continuous. So for a short time after $s$, say up to the time $b > s$, the height differs from $y(s)$ by less than $1$.

*In this short time the path has to do too much.* At the time $b$ it is on the curve, so $x(b) > 0$. Between $s$ and $b$ the first coordinate takes [all values between $0$ and $x(b)$][^ivt]. Among them, as we know, is a number $u$ with $\sin \frac1u = 1$, and a number $v$ with $\sin \frac1v = -1$. When the path passes $u$, it is at the height $1$. When it passes $v$, it is at the height $-1$. Both heights differ from $y(s)$ by less than $1$. But they differ from each other by $2$. This is impossible.

[^ivt]: The interval from $s$ to $b$ is connected, so its image under $x$ contains with $0$ and $x(b)$ everything between them.

:::atom top.trace.obstruction | Nobody gets off the wall
No path in $K$ leads from $(0, 0)$ to $(1, \sin 1)$.
:::

The proof did not use which point of the wall it was, nor which point of the curve. So no path leads from any point of the wall to any point of the curve.

So being in one piece is less than being crossed by paths. A space is *path connected* if it has a point and a path leads between any two of its points. Then it is connected, since along a path [the colour cannot change](/read/dev.top.connected.countable-holes.more-routes-than-holes). But a connected space need not be path connected.

:::recall guess
There is no such path. It would have to leave the wall at a last moment, and shortly after this moment it would already have passed infinitely many whole waves. If you looked for a first step, you have seen that there is none.
:::

:::pause
Replace the curve by $y = x \sin \frac1x$ for $0 < x \le 1$, and the wall by the single point $(0, 0)$. Now a path leads from the point $(0, 0)$ onto the curve. Which step of the proof breaks?
+++
The heights $1$ and $-1$ are no longer reached near the wall. The waves become lower and lower: at $x$ the height is at most $x$ in absolute value. The map $t \mapsto (t, t \sin \frac1t)$ for $t > 0$ and $0 \mapsto (0, 0)$ is continuous, and it is the path.
:::

:::note
![damped]
*Waves that die out.* The curve $y = x \sin \frac1x$ comes to rest at $(0, 0)$, and one can walk along it from there. Next to this point infinitely many waves follow that are too small to be drawn.
:::

The proof does not need the sine. Remember its skeleton: go to the last moment before the trouble, use continuity to get a short time in which little may happen, and show that too much has to happen.

::drills no-path

## Building in one piece

Colours spread over touched points. They also spread through common points.

:::atom top.connected.building | Through a common point
Let some connected parts of a space all contain the point $p$. Then their union is connected.
:::

In a painting of the union each part has the colour of $p$, and so there is only one colour. There may be as many parts as one likes, finitely many or not, but at least one. The point $p$ need not be common to all of them. It is enough that one can get from any part to any other by a finite chain of parts, each of which has a common point with the next, for the colour passes along the chain.

:::note
*In a group.* The union of two subgroups is in general not a subgroup, although they share an element, the neutral one. The even integers and the multiples of $3$ both contain $0$, but their union contains $2$ and $3$ and not $2 + 3$. Closed under a rule is one thing, and in one piece is another.
:::

And if two spaces are in one piece, [so is their product][^slices]. Take two points $(x, y)$ and $(x', y')$ of $X \times Y$. In a painting without borders the row of $y$ has only one colour, since it is a copy of $X$. So $(x, y)$ and $(x', y)$ have the same colour. The column of $x'$ is a copy of $Y$ and has only one colour too. So $(x', y')$ shares the colour of $(x', y)$. Nobody has walked here. The row need not contain a path between the two points.

[^slices]: ![slices]
  The row of the first point and the column of the second have a common point. So the two points have the same colour.

:::atom top.connected.building | Products
If $X$ and $Y$ are connected, then so is $X \times Y$.
:::

::drills building

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a space is connected, find a connected part that touches all its points.
- Colours spread in three ways: to touched points, through common points, and along rows and columns.
- To show that no path exists, look at the last moment before the trouble. A path has a definite place there, and in a short time it cannot get far.
- In one piece does not mean that one can walk across. The curve with its wall is the example to keep in mind.
- When you look for an $x$ with a wild property of $\frac1x$, choose $\frac1x$ first.
:::

## Problems

:::write memory proof | From memory
Let $K$ consist of all points $(x, \sin \frac1x)$ with $0 < x \le 1$ and all points $(0, y)$ with $-1 \le y \le 1$. Prove that there is no path in $K$ from $(0, 0)$ to $(1, \sin 1)$. Do not look back.
+++ hint
Look at the last time at which the path is on the wall.
+++ hint
After this time the height changes by less than $1$ for a while. Which heights must nevertheless be reached?
+++
Let $(x(t), y(t))$ with $0 \le t \le 1$ be such a path. Let $s$ be the least upper bound of the times with $x(t) = 0$. Since $x$ is continuous, $x(s) = 0$. So $s < 1$, and $x(t) > 0$ for $t > s$.

Since $y$ is continuous, there is $b$ with $s < b \le 1$ such that $|y(t) - y(s)| < 1$ for $s \le t \le b$. Now $x(b) > 0$. Choose a whole number $n \ge 1$ so large that $u = \frac{1}{2 \pi n + \pi / 2}$ and $v = \frac{1}{2 \pi n + 3 \pi / 2}$ are smaller than $x(b)$. Between $s$ and $b$ the continuous function $x$ takes the values $u$ and $v$. At these times the point is on the curve, so its height is $\sin \frac1u = 1$ and $\sin \frac1v = -1$. So $|1 - y(s)| < 1$ and $|-1 - y(s)| < 1$, and therefore $2 = |1 - (-1)| < 2$. This is impossible.
:::

:::write one-point proof | How much of the wall is needed?
Let $G$ be the set of all points $(x, \sin \frac1x)$ with $x \ne 0$, now on both sides, and $W$ the wall, all $(0, y)$ with $-1 \le y \le 1$. For a subset $S$ of $W$ let $X_S$ consist of $G$ and $S$.

(a) For which $S$ is $X_S$ connected?

(b) For which $S$ is $X_S$ path connected?
+++ hint
The two branches of $G$ are connected. What does a single point of the wall do for both of them?
+++
(a) If $S$ is empty, $x$ is a continuous function on $X_S$ with positive and negative values and without the value $0$. So $X_S$ is not connected.

If $S$ is not empty, $X_S$ is connected. The right branch is the image of the interval of all $x > 0$ under the continuous map $x \mapsto (x, \sin \frac1x)$, so it is connected, and it touches every point of $W$. So the right branch with $S$ is connected. The same holds for the left branch: $\sin \frac{1}{-x} = - \sin \frac1x$, so it takes every height near the wall too. These two sets share the points of $S$. So their union is connected.

(b) For no $S$. A path from a point with $x < 0$ to a point with $x > 0$ would have a time with $x(t) = 0$. Let $s$ be the last such time. After $s$ the first coordinate is always positive, for between a negative value and the positive one at the end it would have to be $0$ again. From here on the proof that nobody gets off the wall applies.
:::

:::note
![comb]
*The comb.* Its teeth come nearer and nearer to the point $p$, and none of them contains it.
:::

:::write comb proof | The comb
Let $C$ consist of the segment of all $(x, 0)$ with $0 \le x \le 1$, of the teeth, all $(\frac1n, y)$ with $0 \le y \le 1$ and $n = 1, 2, 3, \dots$, and of the single point $p = (0, 1)$. Show that $C$ is connected, and that every path in $C$ that starts at $p$ stays at $p$.
+++ hint
Near $p$ the first coordinate can take only countably many values.
+++ hint
Let the path start at $p$, and look at a short time in which the height is greater than $\frac12$. What are the values of $x$ in this time?
+++
Without $p$ the comb is path connected: go down the tooth, along the segment and up. So it is connected. The points $(\frac1n, 1)$ come as near to $p$ as one likes. So $p$ touches this set, and $C$ is connected.

Let $(x(t), y(t))$ be a path in $C$ with $0 \le t \le 1$ that starts at $p$. Suppose that it does not stay there. Let $s$ be the greatest lower bound of the times at which it is not at $p$. At the time $s$ it is at $p$: if $s = 0$, because it starts there, and if $s > 0$, by continuity, because it is there at all times before $s$. So $s < 1$. For a short time after $s$, up to some $b > s$, the height is greater than $\frac12$. All points of $C$ with such a height have a first coordinate that is $0$ or $\frac1n$ for some $n$. So on the interval from $s$ to $b$ the function $x$ takes only these countably many values. Its image is a connected part of the line, so it is a single number, and this is $x(s) = 0$. The only point of $C$ with first coordinate $0$ and a height above $\frac12$ is $p$. So the path stays at $p$ until $b$. This contradicts the choice of $s$.
:::

:::write large proof | Without a small square
Let $A$ and $B$ be connected spaces, and let $A' \ne A$ and $B' \ne B$ be parts of them. Show that the space of all pairs $(a, b)$ with $a \notin A'$ or $b \notin B'$ is connected.
+++ hint
Which rows and which columns are whole?
+++
Choose $a_0 \in A$ outside $A'$ and $b_0 \in B$ outside $B'$. The row of $b_0$ and the column of $a_0$ lie completely in the space, are connected, and meet in $(a_0, b_0)$. So their union $M$ is connected.

Let $(a, b)$ be a point of the space. If $a \notin A'$, the column of $a$ lies in the space, is connected, contains $(a, b)$, and meets the row of $b_0$ in $(a, b_0)$. If $b \notin B'$, take the row of $b$, which meets the column of $a_0$. So the union of $M$ with this column or row is connected and contains $(a_0, b_0)$. The space is the union of all these sets, and they all contain $(a_0, b_0)$. So it is connected.
:::
