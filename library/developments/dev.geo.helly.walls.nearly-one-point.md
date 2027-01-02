---
id: dev.geo.helly.walls.nearly-one-point
title: How can one show that there is no common point?
status: draft
commission: the reading "what-shows-no-common-point" of the inquiry "helly" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.helly.walls.nearly-one-point/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Three discs with the radius $1$ have their centres at $a = (0, 0)$, $b = (1.8,\ 0)$ and $c = (0.9,\ 1.5)$. Any two of them overlap. In a drawing [all three seem to meet in one point][^almost].

[^almost]: ![almost]
  The three discs. Do they have a point in common?

They do not. You need no better drawing to be sure. Whoever doubts it is asked to check one thing: for every point $x$ of the plane,

$$0.34\,|x - a|^2 + 0.34\,|x - b|^2 + 0.32\,|x - c|^2 \ge 1.0404 .$$

*Why does this settle it?*

:::write guess line | Write your guess
If there were a common point, showing it would be enough to convince everybody. What does one show if there is none? Write down what you expect.
:::

## Reading the proof

:::pause
Suppose $x$ lies in all three discs. What do you know about the left side?
+++
Each of the three squares is at most $1$. The numbers in front have the sum $1$. So the left side is at most $1$. But it is at least $1.0404$. So there is no such $x$.
:::

And why is the left side never less than $1.0404$? [By an identity](/read/dev.geo.helly.smallest.five-seventy-eight), it is $|x - z|^2 + 1.0404$, where $z = 0.34a + 0.34b + 0.32c = (0.9,\ 0.48)$.

So this is where the numbers come from. The point $z$ is the centre of the smallest coin that covers $a$, $b$, $c$, and this coin has the radius $1.02$. *A common point of the three discs would be the centre of a coin with the radius $1$ that covers all three centres.* That coin is a little too small.

:::pause
Let finitely many closed discs with the same radius $r$ have no common point. How do you find numbers like $0.34$, $0.34$, $0.32$ for them? How many of the discs do you need?
+++
Take the smallest disc around their centres. It has a radius $R > r$, since otherwise its centre would be a common point. Its centre $z$ is an average $\sum t_is_i$ of at most three centres at its edge. So

$$\sum t_i\,|x - s_i|^2 = |x - z|^2 + R^2 > r^2 \qquad\text{for all } x .$$

If $x$ were in all of these two or three discs, the left side would be at most $r^2$.
:::

:::atom geo.helly.eg-three-discs | Three discs that almost meet
The closed discs with the radius $1$ around $(0, 0)$, $(1.8,\ 0)$ and $(0.9,\ 1.5)$ meet two by two, and all three have no common point.
:::

## Two walls are not enough

For other convex sets, being in the set is not a matter of the distance from a centre. What can one do then? For *two* sets we know it. If they are compact and convex and have no common point, [there is a wall between them](/read/dev.geo.between.wall.sea-and-garden): an affine function that is negative on one and positive on the other. An *affine function* in the plane is one of the form $\alpha x + \beta y + \gamma$.

Between two of the three discs there is no wall, for they overlap. So one takes the first two together. Let $D$ be the common part of the discs around $a$ and $b$. It is convex, and it misses the third disc. So there is a wall between $D$ and the third disc.

This is right, but it leaves some work for the person who wants to check. They must see that all of $D$ is behind the wall, and $D$ is given by two conditions at once. *We want a proof that can be tested on each of the three discs alone.*

:::pause
The region $D$ has its upper tip at $(0.9,\ t)$ with $t = \sqrt{0.19} \approx 0.436$. Draw the tangents of the first two circles at the tip. Look at the three functions

$$\begin{gathered}
f_a = 1 - 0.9x - ty, \\[2pt]
f_b = 1 + 0.9\,(x - 1.8) - ty, \\[2pt]
f_c = 2t\left(y - \tfrac12\right) .
\end{gathered}$$

What sign has each of them on its own disc? Now add them.
+++
On the disc around $a$ we have $0.9x + ty \le 1$, because $(0.9, t)$ has the length $1$. So $f_a \ge 0$ there. For the disc around $b$ it is the same after a reflection. In the third disc $y \ge 0.5$, so $f_c \ge 0$.

In the sum $x$ and $y$ cancel:

$$f_a + f_b + f_c = 2 - 1.62 - t = 0.38 - t < 0 .$$

At a common point all three functions would be at least $0$, and so would their sum. *So there is none.*
:::

*Three walls, one for each disc, and none of them alone is enough.* Each has its disc on the good side. The three good sides [leave a small gap][^gap], and to see this one only has to add.

[^gap]: ![gap]
  Around the place where the discs nearly meet, much enlarged. Behind each wall lies one whole disc, and no disc reaches into the triangle between the walls. The discs only touch its edge.

::live geo-helly/own-walls

::drills add

## Every time

:::atom geo.helly.many-walls | How to show that several convex sets have no common point
Let $k \ge 2$, and let $C_1, \dots, C_k \subseteq \mathbb{R}^n$ be compact, convex and not empty. The following are equivalent.

(i) The sets $C_1, \dots, C_k$ have no common point.

(ii) There are affine functions $f_1, \dots, f_k$ on $\mathbb{R}^n$ with $f_i \ge 0$ on $C_i$ for each $i$, such that

$$f_1(x) + \dots + f_k(x) = -1 \qquad\text{for all } x \in \mathbb{R}^n .$$

If they hold, one can choose the functions in (ii) such that at most $n + 1$ of them are not $0$.
:::

That (ii) proves (i) we have just seen. The other direction promises that such a proof always exists. How can one find $k$ walls at once?

For two sets $C_1$ and $C_2$ there is a trick. One does not look for a wall between them, but at all *differences* $y_1 - y_2$ with $y_1 \in C_1$ and $y_2 \in C_2$. These form one convex set $M$. If $0$ were in $M$, there would be $y_1 \in C_1$ and $y_2 \in C_2$ with $y_1 = y_2$, a common point. So $0$ is not in $M$, and one needs a wall only between a point and a set.

:::pause
Now there are three sets. Which differences do you look at, so that they are all $0$ exactly if the three points are the same?
+++
Two of them are enough, for example $y_1 - y_3$ and $y_2 - y_3$. Take them together as one point $(y_1 - y_3,\ y_2 - y_3)$. If the sets lie in $\mathbb{R}^n$, this is a point of $\mathbb{R}^{2n}$.
:::

Try it with three intervals on a line, $C_1 = [0, 1]$, $C_2 = [2, 3]$ and $C_3 = [0, 3]$. The pairs $(y_1 - y_3,\ y_2 - y_3)$ fill [a hexagon in the plane][^hexagon], and it misses the origin. A wall between them is $z_2 - z_1 - \frac12 = 0$. On the hexagon $z_2 - z_1 = y_2 - y_1 \ge 1$. The third interval does not occur in this. *The wall has found out by itself which sets are to blame.*

[^hexagon]: ![hexagon]
  All pairs of differences for the three intervals, the origin, and a wall between them. The triples $(y_1, y_2, y_3)$ fill a box, the hull of its eight corners. So the pairs fill the hull of the eight images. Six of these are the corners of the hexagon, and the other two, $(0, 2)$ and $(-2, 0)$, lie inside.

In general let $M$ be the set of all lists $(y_1 - y_k,\ \dots,\ y_{k-1} - y_k)$ with $y_i \in C_i$. It is compact and convex, and it does not contain $0$. So there is an affine function that is positive on $M$ and negative at $0$. It has the form

$$\begin{gathered}
l_1(z_1) + \dots + l_{k-1}(z_{k-1}) + \gamma, \quad \gamma < 0 ,
\end{gathered}$$

with linear functions $l_i$ on $\mathbb{R}^n$. Put in $z_i = y_i - y_k$, and collect what belongs to $y_k$ in $l_k = -(l_1 + \dots + l_{k-1})$. Then

$$\begin{gathered}
l_1 + \dots + l_k = 0 \\[2pt]
\text{and}\quad l_1(y_1) + \dots + l_k(y_k) > -\gamma > 0
\end{gathered}$$

for all $y_i \in C_i$. *One wall in a large space has fallen apart into $k$ functions, one for each set.*

:::pause
How do you get functions $f_i$ with $f_i \ge 0$ on $C_i$ and the sum $-1$?
+++
Let $m_i$ be the smallest value of $l_i$ on $C_i$. It exists, since $C_i$ is compact. Then $l_i - m_i \ge 0$ on $C_i$. The sum of these functions is $0 - (m_1 + \dots + m_k)$. The number $m_1 + \dots + m_k$ is one of the sums above, so it is positive. Divide the functions by it, and their sum is $-1$.
:::

## At most three

In the plane three of the functions are enough, however many sets there are. The reason is [the slide along a relation](/read/dev.geo.helly.few.crumbs-and-coin) once more, now for sums in which the weights need not have the sum $1$.

:::atom geo.convex.caratheodory | Few terms are enough
(a) Let $S \subseteq \mathbb{R}^n$. Every point of the hull of $S$ is an average of at most $n + 1$ points of $S$, with weights that are not negative.

(b) Let $p = \sum x_ia_i$ be a sum of vectors $a_1, \dots, a_k \in \mathbb{R}^n$ with $x_i \ge 0$. Then $p$ is also such a sum in which only linearly independent vectors $a_i$ occur.
:::

The affine functions on the plane are $\alpha x + \beta y + \gamma$, so they form a space of dimension $3$. In this space the constant $-1$ is a sum of the $f_i$. By part (b) it is a sum $\sum x_if_i$ with $x_i \ge 0$ and independent $f_i$, and there are at most $3$ of these. The functions $x_if_i$ are not negative on $C_i$ either.

:::pause
Compare this with [Helly's theorem](/read/dev.geo.helly.few.crumbs-and-coin). What does it say about finitely many compact convex sets in the plane, none of them empty, without a common point? What is new now?
+++
Helly's theorem says that some three of the sets, or fewer, already have no common point. We have shown this again: the sets whose functions are not $0$ have none.

New is the *reason*. Whoever gets the three functions can check everything: test each function on its own set, and add. No picture is needed, no trust, and nobody has to ask how the functions were found.
:::

If the sets are not compact, there may be no such proof. The half-plane $y \le 0$ and the region $x > 0$, $xy \ge 1$ have no common point. But [they come as close to each other as one likes](/atom/geo.between.false-gap), and a sum equal to $-1$ would leave more room than there is.

::drills functions

:::write whole-proof proof | Walls for all, from memory
Let $C_1, C_2, C_3$ be compact convex sets in $\mathbb{R}^n$, not empty and without a common point. Show that there are affine functions $f_1, f_2, f_3$ with $f_i \ge 0$ on $C_i$ and $f_1 + f_2 + f_3 = -1$. You may use that a compact convex set and a point outside it can be separated by an affine function.
+++ hint
Make one set out of the three, in $\mathbb{R}^{2n}$, that does not contain $0$.
+++
Let $M$ be the set of all $(y_1 - y_3,\ y_2 - y_3) \in \mathbb{R}^{2n}$ with $y_i \in C_i$. It is the image of the compact convex set $C_1 \times C_2 \times C_3$ under a linear map, so it is compact and convex. If $0$ were in $M$, then $y_1 = y_2 = y_3$ would be a common point. So $0 \notin M$, and there is an affine function that is positive on $M$ and negative at $0$. It can be written $l_1(z_1) + l_2(z_2) + \gamma$ with linear functions $l_1, l_2$ on $\mathbb{R}^n$ and $\gamma < 0$. Put $l_3 = -l_1 - l_2$. For $y_i \in C_i$ we get

$$l_1(y_1) + l_2(y_2) + l_3(y_3) = l_1(y_1 - y_3) + l_2(y_2 - y_3) > -\gamma > 0 .$$

Let $m_i$ be the least value of $l_i$ on $C_i$, taken at some point of $C_i$. Then $m = m_1 + m_2 + m_3 > 0$. The functions $f_i = \frac{l_i - m_i}m$ are affine and not negative on $C_i$, and their sum is $\frac{0 - m}m = -1$.
:::

:::recall guess
One shows a few inequalities, one for each set, that cannot hold together. In their sum everything that varies cancels. This is what you expected to be shown:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- That something exists is shown by showing it. That it does not exist may be shown as well, by a few inequalities that cannot hold together.
- A good proof that there is no solution can be checked piece by piece. Each piece speaks of one set only, and in the sum everything that varies cancels.
- To separate many things at once, make one point out of all of them. Then one wall is enough.
- What one looks for often gives the certificate for the opposite, too: the smallest coin that is still too large supplies the weights.
:::

## Problems

::problem x.geo.helly.best-line

:::write no-gap proof | No proof of this kind
Let $A$ be the set of the points $(x, y)$ of the plane with $y \le 0$, and let $B$ be the set of the points with $x > 0$ and $xy \ge 1$. Both are closed and convex, and they have no common point.

(a) Show that there are no affine functions $f$ and $g$ with $f \ge 0$ on $A$, $g \ge 0$ on $B$ and $f + g = -1$.

(b) Find affine functions, not both constant, with $f \ge 0$ on $A$, $g \ge 0$ on $B$ and $f + g = 0$. Why is this not enough to prove that there is no common point?
+++ hint
What does an affine function look like that is not negative on a whole half-plane?
+++
(a) Let $f = \alpha x + \beta y + \gamma \ge 0$ on $A$. On the line $y = 0$ it is $\alpha x + \gamma \ge 0$ for all $x$. So $\alpha = 0$ and $\gamma \ge 0$. For large negative $y$ we see that $\beta \le 0$. Now $g = -1 - f = -1 - \gamma - \beta y$. At the point $\left(x, \frac1x\right)$ of $B$ this is $-1 - \gamma - \frac\beta x$. If $x$ is large, it is as close to $-1 - \gamma$ as one likes, so it is negative. But $g \ge 0$ on $B$, a contradiction.

(b) $f = -y$ and $g = y$. At a common point both would have to be $0$, and this is not excluded by the sum alone. One has to look again: $g = y$ is greater than $0$ on $B$. *A sum equal to $-1$ is a proof with some room to spare. If the sets nearly touch at infinity, there is no room.*
:::

:::write half-planes proof | Half-planes without a common point
Three half-planes are given by $f_i \ge 0$ with affine functions

$$\begin{gathered}
f_1 = 2x + y - 5, \\[2pt]
f_2 = -x + y + 2, \\[2pt]
f_3 = -x - 2y + 1 .
\end{gathered}$$

(a) Show that they have no common point.

(b) Show that any two of them have one.

(c) Change the number $1$ in $f_3$ to a number $\gamma$. For which $\gamma$ do the three half-planes have a common point? Give a common point for each such $\gamma$, and a proof for the others.
+++
(a) The sum is $f_1 + f_2 + f_3 = -2$ for all $x$ and $y$. At a common point it would be at least $0$.

(b) At $(3, 1)$ we have $f_1 = 2$ and $f_2 = 0$. At $(4, -2)$ we have $f_1 = 1$ and $f_3 = 1$. At $(0, 0)$ we have $f_2 = 2$ and $f_3 = 1$.

(c) Now the sum is $-3 + \gamma$. For $\gamma < 3$ it is negative, and there is no common point. For $\gamma \ge 3$ take the point where $f_1 = f_2 = 0$. Adding twice $f_2 = 0$ to $f_1 = 0$ gives $3y - 1 = 0$, so $y = \frac13$ and $x = \frac73$. There $f_3 = -\frac73 - \frac23 + \gamma = \gamma - 3 \ge 0$. *The sum tells more than yes or no: it says that the number $1$ in $f_3$ must grow by at least $2$.*
:::
