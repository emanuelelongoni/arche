---
id: dev.geo.helly.smallest.five-seventy-eight
title: Where does the smallest coin lie, and how large is it?
status: draft
commission: the reading "where-does-smallest-coin-lie" of the inquiry "helly" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.helly.smallest.five-seventy-eight/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Crumbs lie on a table, and no two of them are more than $10$ cm apart. How large must a coin be to cover them all?

With only two crumbs, a coin with the radius $5$ is enough. With more crumbs it may be too small. But a coin with the radius $5.78$ always covers them, whatever the cloud looks like, if you lay it well. In space a ball with the radius $6.13$ will do.

:::write guess line | Write your guess
What about points in a space with a million dimensions, no two of them more than $10$ apart? Will a ball with the radius $7$ be nearly enough, or $70$, or $7000$?
:::

## Three crumbs that lie flat

One finds the smallest coin by trying: lay it over the crumbs, make it smaller, and move it when a crumb looks out. At the end it cannot become smaller, because some crumbs at its edge hold it. *Three crumbs*, one would say, for there is just one circle through three points that do not lie on a line.

Take the crumbs $(-5, 0)$, $(5, 0)$ and $(0, 1)$. They lie nearly on a line.

:::pause
Find the circle through the three. How large is it? Is there a smaller coin that covers them?
+++
The centre lies on the second axis, at $(0, y)$ with $25 + y^2 = (1 - y)^2$. So $y = -12$, and the radius is $13$.

The coin with the centre $(0, 0)$ and the radius $5$ covers all three. No coin can be smaller, since two of the crumbs are $10$ apart.
:::

[The large circle passes through all three points][^flat]. But its centre is far away from them, on one side. If one moves the coin towards the crumbs, *all three* distances become smaller. So these three do not hold it at all. *It is not enough that crumbs lie at the edge. They must lie around the centre.*

[^flat]: ![flat]
  The same three points: an arc of the large circle, and the small disc that is held by two of them.

What does "around" mean for finitely many crumbs? That there is no direction in which a small step brings the centre nearer to all of them. We can say it with weights: *the centre is an average of the points at the edge.*

## One identity

Let $c = \sum t_is_i$ be an average of points $s_i$ of $\mathbb{R}^n$, with weights $t_i \ge 0$ that have the sum $1$. Choose any other place $x$, and look at the mean of the squares of the distances from $x$ to the $s_i$, with the same weights.

:::pause
Write $x - s_i = (x - c) - (s_i - c)$ and multiply out. What becomes of the mixed terms?
+++
$|x - s_i|^2 = |x - c|^2 - 2\,(x - c) \cdot (s_i - c) + |s_i - c|^2$. Now take the mean. The mixed terms give $-2\,(x - c) \cdot \sum t_i(s_i - c)$, and $\sum t_is_i - c = 0$. They vanish.
:::

$$\sum t_i\,|x - s_i|^2 = |x - c|^2 + \sum t_i\,|c - s_i|^2 .$$

This holds for *every* average. Now let all the $s_i$ lie at the edge of a coin with the centre $c$ and the radius $R$. Then the last sum is $R^2$:

$$\sum t_i\,|x - s_i|^2 = |x - c|^2 + R^2 .$$

If you go from $c$ to another place $x$, the mean of the squares grows. So at least one of the crumbs is now farther away than $R$. *One line proves two things: no smaller coin covers these crumbs, and no other coin of the same size does.*

:::pause
Use this to show that for a triangle with sides of the length $10$ the smallest coin has the radius $\frac{10}{\sqrt3}$.
+++
The middle $c$ of the three corners is an average of them, with the weights $\frac13$. It has the same distance $R$ from all three. By the identity at $x = s_1$ we have $\frac13(0 + 100 + 100) = 2R^2$. So $R^2 = \frac{100}{3}$, and $R = 5.7735\dots$
:::

Is it always like this at the smallest coin?

:::atom geo.helly.smallest-ball | The smallest ball around a compact set
Let $S \subseteq \mathbb{R}^n$ be compact and not empty.

(a) Among all closed balls that contain $S$ there is one with the smallest radius, and only one.

(b) Let $B$ be a closed ball with the centre $c$ and the radius $R \ge 0$ that contains $S$, and let $T$ be the set of the points of $S$ at the distance $R$ from $c$. Then $B$ is the smallest ball if and only if $c$ lies in the hull of $T$.

(c) There is a subset of $S$ with at most $n + 1$ points that has the same smallest ball as $S$.
:::

One half we have. For the other half let $c$ *not* be in the hull of the points at the edge. Say there are finitely many crumbs. If none of them lies at the edge, the coin can be made smaller at once. Otherwise [there is a wall between $c$ and this hull](/read/dev.geo.between.wall.sea-and-garden). So there is a direction $u$ with $u \cdot (s - c) > 0$ for all crumbs $s$ at the edge.

:::pause
Move the centre by a small step $\varepsilon u$. What happens to the crumbs at the edge? And what about the others?
+++
For a crumb at the edge the square of the distance changes from $R^2$ to $R^2 - 2\varepsilon\,u \cdot (s - c) + \varepsilon^2|u|^2$. If $0 < \varepsilon < \frac{2u \cdot (s - c)}{|u|^2}$, this is less than $R^2$, because then one takes away more than one adds.

The other crumbs were nearer than $R$, and a small step does not bring them to the edge. There are finitely many crumbs, so one $\varepsilon$ is small enough for all. Then all distances are less than $R$, and the coin can be made smaller.
:::

If the set is infinite but compact, the same idea works with a little more care. [The full proof](/atom/geo.helly.smallest-ball.proof) needs that the hull of a compact set is compact. If a cloud is bounded but not closed, take its closure, that is, add all limits of its points. A closed ball contains the cloud exactly if it contains the closure. So the smallest ball is the same, but the points that hold it may be such limits and not crumbs.

[^hull]: Each point of the hull is an average of $n + 1$ points of $S$. So the hull is the image of a compact set, the lists of $n + 1$ weights and $n + 1$ points, under a continuous map.

:::atom geo.helly.compact-hull | The hull of a compact set
Let $S \subseteq \mathbb{R}^n$ be compact. Then the hull of $S$ is compact, and every extreme point of the hull lies in $S$.
:::

That it is compact [follows from the last page][^hull]. The word *extreme* will be explained [later](/read/dev.geo.helly.corners.rubber-band).

And why are $n + 1$ points enough? The centre is an average of the points at the edge. [An average of many points of the plane can also be written as an average of at most three of them](/read/dev.geo.helly.few.crumbs-and-coin). So *two or three crumbs hold the coin*, if they do not all lie at one place. Of a thousand crumbs one could take away at least $997$, and the smallest coin would stay the same.

::live geo-helly/own-coin

::drills hold

## How far the crumbs can spread

Now the coin with the radius $5.78$. Let there be finitely many crumbs, at least one, and let no two of them have a distance greater than $d$. Let $R$ be the radius of the smallest coin and $c$ its centre. Choose crumbs $s_1, \dots, s_k$ at its edge, as few as possible, such that $c = \sum t_is_i$ with weights $t_i > 0$ that have the sum $1$. In $\mathbb{R}^n$ we have $k \le n + 1$. In the identity we may choose the place $x$. *Look at the cloud from one of its own points.*

:::pause
Put $x = s_1$ in the identity. The left side has a term that is $0$. What do you get for $R^2$?
+++
$$\sum_{i \ne 1} t_i\,|s_1 - s_i|^2 = |s_1 - c|^2 + R^2 = 2R^2 .$$

Every square on the left is at most $d^2$, and the weights that are left have the sum $1 - t_1$. So $2R^2 \le (1 - t_1)\,d^2$.
:::

The same holds for each of the $k$ points that we have chosen. *Add all of them.* The weights have the sum $1$, so

$$2k\,R^2 \le (k - 1)\,d^2, \qquad\text{that is,}\qquad R^2 \le \left(\tfrac12 - \tfrac1{2k}\right)d^2 .$$

In the plane $k \le 3$, and $R^2 \le \frac{d^2}3$. For $d = 10$ this is $R \le 5.7735\dots$ In space $k \le 4$ and $R \le \sqrt{\frac38} \cdot 10 = 6.123\dots$ And if the dimension grows, the bracket never reaches $\frac12$.

:::atom geo.helly.jung | How large a ball does a cloud need?
(Jung) Let $n \ge 1$, and let $S \subseteq \mathbb{R}^n$ be a set, not empty, such that any two of its points have a distance of at most $d$. Then $S$ lies in a closed ball with the radius

$$d\,\sqrt{\frac n{2n+2}} < \frac d{\sqrt2} \qquad (d > 0).$$

If $S$ consists of $n + 1$ points with all distances equal to $d$, no smaller ball contains it.
:::

*In a million dimensions the radius $7.08$ is still enough.* A high-dimensional space has room for [a great many points][^equal] that all have the distance $10$ from each other. But [they lie around one middle][^jung], and it is never farther than $7.08$ away.

[^equal]: Take the $n + 1$ points of $\mathbb{R}^{n+1}$ that have one coordinate $\frac{10}{\sqrt2}$ and all others $0$. Any two of them have the distance $10$. The sum of the coordinates is the same for all, so they lie in a space of dimension $n$. So in every dimension $n$ the bound is reached.

[^jung]: ![jung]
  The bound for the radius, for points with distances of at most $10$. It grows with the dimension, and stays below $\frac{10}{\sqrt2}$.

[Heinrich Jung][^who] proved this in 1901. He had no theorem of Helly yet. The set need not be finite or closed: it is enough to look at any $n + 1$ or fewer of its points, since [a ball that can be shifted over any $n + 1$ or fewer points of the set can be shifted over all](/atom/geo.helly.coin).

[^who]: *Über die kleinste Kugel, die eine räumliche Figur einschließt*, [Journal für die reine und angewandte Mathematik 123 (1901)](https://doi.org/10.1515/crll.1901.123.241).

::drills jung

## The coin and the mean

Take $1000$ crumbs. $999$ of them lie on one heap, and one lies $2$ cm away from it.

:::pause
Where is the centre of the smallest coin? Where is the mean of all thousand places? Which of the two would you call the middle?
+++
The coin is held by the heap and the single crumb. Its centre is halfway between them, $1$ cm from the heap. The mean is $\frac2{1000} = 0.002$ cm from the heap.

The coin asks for the crumb that is worst off, and it does not see that $999$ others lie together. The mean listens to all of them equally.
:::

Both come from the same identity. Give all points $s_1, \dots, s_N$ the weight $\frac1N$, and let $c$ be their mean:

$$\frac1N\sum |x - s_i|^2 = |x - c|^2 + \frac1N\sum |c - s_i|^2 .$$

So *the mean is the place with the smallest mean of the squares of the distances.* The centre of the coin is the place with the smallest *greatest* distance. So a fire station and a letter box may belong at different places.

:::write whole-proof proof | The bound for the plane, from memory
Finitely many points of the plane are given, not all at the same place, and no two of them have a distance greater than $d$. Show that they lie in a disc with the radius $\frac d{\sqrt3}$. You may use that there is a smallest disc, and that its centre is an average, with positive weights, of at most three of the points at its edge.
+++ hint
Give these points the weights with which the centre is their average. First find the mean of the squares of the distances from any place $x$ to them, with the same weights.
+++ hint
Then take for $x$ one of the points.
+++
Let $c$ be the centre and $R$ the radius of the smallest disc, and $c = \sum t_is_i$ with $k \le 3$ of the points, $|s_i - c| = R$, $t_i > 0$ and $\sum t_i = 1$. For every $x$ we have

$$\begin{aligned}
&\sum t_i|x - s_i|^2 \\
&\quad= \sum t_i\bigl(|x - c|^2 - 2(x - c) \cdot (s_i - c) + |s_i - c|^2\bigr) \\
&\quad= |x - c|^2 + R^2 ,
\end{aligned}$$

because $\sum t_i(s_i - c) = 0$. For $x = s_j$ the right side is $2R^2$. On the left the term with $i = j$ is $0$, and the others are at most $t_id^2$. So $2R^2 \le (1 - t_j)d^2$. Add this for all $j$: $2kR^2 \le (k - 1)d^2$. Hence

$$R^2 \le \frac{k - 1}{2k}\,d^2 = \left(\frac12 - \frac1{2k}\right)d^2 \le \frac{d^2}3 ,$$

since $k \le 3$. So the disc around $c$ with the radius $\frac d{\sqrt3}$ contains all points.
:::

:::recall guess
The radius $7$ is nearly enough. The exact bound tends to $\frac{10}{\sqrt2} \approx 7.07$, however large the dimension is. This was your guess for a million dimensions:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something is smallest, one cannot improve it in any direction. Here the converse is true as well. For a cloud that is compact and not empty it means that the points at the edge lie around the centre, and this can be written with weights.
- The mean of the squares of the distances from $x$ is the one from the average $c$ plus $|x - c|^2$. Multiply out, and the mixed terms vanish.
- An identity that holds for all places may be used at the most convenient one, or at several of them, and then one adds.
- The smallest greatest distance and the smallest mean of the squares are different aims. They can lead to different middles, as for the heap, but they need not: for two crumbs both give the point halfway.
:::

## Problems

::problem x.geo.helly.triangle-coin

:::write nearly-smallest proof | A coin that is a little too large
Let $S$ be a finite set of points of $\mathbb{R}^n$, not empty, and let its smallest ball have the centre $c$ and the radius $R$. Another ball with the centre $x$ and the radius $r$ also contains $S$.

(a) Show that $|x - c|^2 \le r^2 - R^2$.

(b) The smallest coin has the radius $10$, and yours has the radius $10.1$. How far can the two centres be from each other? Are you surprised?
+++ hint
Use the identity with the points that hold the smallest ball.
+++
(a) Write $c = \sum t_is_i$ with points $s_i \in S$ at the distance $R$ from $c$. The ball around $x$ contains all $s_i$, so $|x - s_i| \le r$. By the identity

$$|x - c|^2 + R^2 = \sum t_i|x - s_i|^2 \le r^2 .$$

(b) $|x - c|^2 \le 102.01 - 100 = 2.01$, so the distance is less than $1.42$. The radius is $1\%$ too large, but the centre may be $14\%$ of the radius away. *If the size comes near to the best one, the place does so, too. But the error of the place can be much larger than the error of the size.* It depends on the direction, and in some directions the greatest distance changes very little. For two crumbs with the distance $20$, a shift by $h$ perpendicular to their segment changes it only from $10$ to $\sqrt{100 + h^2}$. There equality holds in (a).
:::

:::write farthest-crumb proof | Always towards the farthest crumb
How does one find the smallest ball around a finite set $S$ of points of $\mathbb{R}^n$ that is not empty? Here is a method without any equations. Begin at a point $c_1$ of $S$. If you are at $c_k$, look for a point $p$ of $S$ that is farthest from $c_k$ (any one, if there are several), and go the fraction $\frac1{k+1}$ of the way towards it:

$$c_{k+1} = c_k + \frac1{k+1}\,(p - c_k) .$$

Let $c$ and $R$ be the centre and the radius of the smallest ball. Show that $|c_k - c| \le \dfrac R{\sqrt k}$ for all $k$.
+++ hint
By the identity, $|p - c_k|^2 \ge |c_k - c|^2 + R^2$. What does this say about $(c_k - c) \cdot (p - c)$?
+++ hint
Show that $(k + 1)^2\,|c_{k+1} - c|^2 \le k^2\,|c_k - c|^2 + R^2$.
+++
Write $a = c_k - c$ and $b = p - c$. Let $c = \sum t_is_i$ with points $s_i \in S$ at the distance $R$ from $c$. The identity at $x = c_k$ says that the mean of the squares of the distances from $c_k$ to the $s_i$, with the weights $t_i$, is $|a|^2 + R^2$. So one of them, and all the more the farthest point $p$, satisfies $|p - c_k|^2 \ge |a|^2 + R^2$. On the other hand

$$|p - c_k|^2 = |b - a|^2 = |a|^2 + |b|^2 - 2\,a \cdot b \le |a|^2 + R^2 - 2\,a \cdot b .$$

So $a \cdot b \le 0$. Now $(k + 1)(c_{k+1} - c) = ka + b$, and therefore

$$\begin{aligned}
(k + 1)^2\,|c_{k+1} - c|^2 &= k^2|a|^2 + |b|^2 + 2k\,a \cdot b \\
&\le k^2\,|c_k - c|^2 + R^2 .
\end{aligned}$$

So the number $k^2|c_k - c|^2$ grows by at most $R^2$ in each step. For $k = 1$ it is at most $R^2$, because $c_1$ lies in the ball. Hence $k^2|c_k - c|^2 \le kR^2$, which is the claim.

*After $100$ steps one is within a tenth of the radius, in every dimension and for any number of points.* The dimension does not occur in the bound. This is why such methods are used for points with thousands of coordinates.
:::
