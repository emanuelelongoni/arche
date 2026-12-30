---
id: dev.top.mapping.never-opposite.cord-over-a-pond
title: How many maps are there, if one may deform them?
status: draft
commission: the reading "how-many-kinds-of-maps" of the inquiry "function-spaces" in docs/proposals/levels
mathematics: dev.top.mapping.never-opposite.cord-over-a-pond/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

Two friends walk along the shore of a round pond of radius $1$. They hold the ends of a taut cord that crosses the water. In the end both are back where they started, and *the cord was always shorter than $2$*. Then both have gone round equally often.

They were never at opposite points of the shore. So between them there was always one shorter arc. Let the first friend walk again, and let them slide at each moment a certain part of this arc towards the place where the second one was: nothing of it, a quarter, a half, all of it. In this way the first walk [changes into the second one][^slide] little by little, and every walk on the way comes back to its start.

[^slide]: ![slide]
  At one moment. The walkers are joined by the cord, and the shorter arc between them is the way on which the first slides to the second.

::live top-mapping/cord

But what does "how often" mean? We have not said it. Let two walks *count as the same* if one can be changed into the other little by little, and every walk on the way also ends where it began. To stand still and to walk backwards is allowed.

:::write guess line | How many walks?
There are more walks than one can put in an endless list. How many different *kinds* of walks are there? Could one find out something about this number without knowing what distinguishes the kinds?
:::

## Of the same kind

A walk round the pond is a map from a circle to a circle: to each moment of the round belongs a point of the shore, and at the last moment one is where one was at the first. More generally let $f$ and $g$ be continuous maps from a space $K$ to a space $Y$. They are *homotopic* if there is a film $H$ with times from $0$ to $1$ whose first picture is $f$ and whose last picture is $g$. The film is called a *homotopy*, and all the maps that are homotopic to $f$ form its *homotopy class*, its kind.

If $K$ is compact and $Y$ has a distance, [a film is a path in the space of maps](/read/dev.top.mapping.compact-films.bright-ridge). So $f$ and $g$ are of the same kind if *a path in $C(K, Y)$ leads from $f$ to $g$*. The kinds are the pieces of this space that are joined by paths.

:::pause
Why must every walk on the way end where it began? Suppose that one drops this, and only the first and the last walk have to be closed. What becomes of the kinds?
+++
Then every walk can be shrunk. Let the walker stop earlier and earlier, first at the end, then after nine tenths of the time, and at last stand still at the start. So all walks would be of the same kind. *Everything depends on the space in which the path must stay.*
:::

It is tempting to look for a number now, such as the number of turns, that tells the kinds apart. [For the circle this succeeds](/read/dev.top.loops.degree-homotopy.four-bearings). But one must first define such a number, and for other spaces nobody has given us one. *So let us count the kinds without knowing them.*

## Never opposite

In place of the shore take the unit sphere $S^n$ of all vectors of length $1$ in $\mathbb R^{n+1}$. The circle is $S^1$, the surface of a ball is $S^2$, and $S^0$ consists of the two numbers $1$ and $-1$. Let $f$ and $g$ be maps from any space to $S^n$ such that $f(x)$ and $g(x)$ are never opposite, so that $g(x) \ne -f(x)$ for all $x$. How do we slide along the shorter arcs with a formula?

:::pause
Go on the straight segment from $f(x)$ to $g(x)$. It leaves the sphere. How do you bring it back, and where is it used that the points are not opposite?
+++
Divide by the length:
$$H(x, t) = \frac{(1 - t) \, f(x) + t \, g(x)}{\lvert (1 - t) \, f(x) + t \, g(x) \rvert}.$$
This is continuous in $x$ and $t$ together, if the denominator is never $0$. Suppose that $(1 - t) f(x) = -t \, g(x)$. Both $f(x)$ and $g(x)$ have the length $1$, so $1 - t = t$, and then $f(x) = -g(x)$. *The segment passes through the centre only if the points are opposite.*
:::

:::atom top.mapping.never-opposite | Closer than opposite
(a) Let $f$ and $g$ be continuous maps from a topological space to $S^n$ with $g(x) \ne -f(x)$ for all $x$. Then they are homotopic. The condition says the same as $|f(x) - g(x)| < 2$ for all $x$.

(b) Let $K$ be a nonempty compact space, and let $C(K, S^n)$ have the greatest distance. The homotopy class of each map is an open and closed subset of $C(K, S^n)$, and any two of its points are joined by a path in it.
:::

The largest distance of two points of the sphere is $2$. So the condition is generous. Two maps may differ by $1.9$ everywhere and are still of the same kind. *And it cannot be improved.* The constant maps to the two points of $S^0$ have the distance $2$, and no path leads from the one to the other.

For (b), let $h$ be of the kind of $f$, and let $g$ have a distance less than $2$ from $h$. Then $g$ is of the same kind. So around each of its points the class contains a whole ball, and it is open. The rest of $C(K, S^n)$ consists of the other classes, and these are open too. So the class is closed. [The kinds are islands][^islands], and between two islands the distance is at least $2$.

[^islands]: ![islands]
  The space of maps as separate islands. On each one map has been chosen, and a table describes it.

::drills shorter-arc

## A table that fixes the kind

If islands are so far apart, a very rough description should be enough to say on which one a map lies. Then the kinds could be counted by counting descriptions. Let $K$ be a compact *metric* space, and choose finitely many points of $K$. Note for each of them the value of $f$, rounded to fractions.

:::pause no
Do rounded values at finitely many points fix the kind of $f$? On the unit circle in the complex plane compare $z$ and $z^{101}$ at the $100$ points with $z^{100} = 1$.
+++
At each of these points $z^{101} = z$, so the two tables are the same. But the one map goes round once and the other $101$ times. Between two noted points the second goes round a whole time more, and the table does not notice.
:::

What is missing is the information *how far one may go from a noted point*. So write it down as well. A continuous map $f$ on a compact metric space is [uniformly continuous](/read/dev.top.finite.induction.one-margin-for-all). So there is a whole number $m$ such that $|f(x) - f(y)| \le \frac13$ whenever $d(x, y) < \frac1m$. Choose once and for all, for each $m$, a finite set $E_m$ of points of $K$ such that every point of $K$ is closer than $\frac1m$ to one of them. *The table of $f$ consists of such a number $m$ and of the values at the points of $E_m$, up to an error of at most $\frac13$, with fractions as coordinates.*

:::pause
Let $f$ and $g$ have a common table. How far apart are $f(x)$ and $g(x)$ at most?
+++
Let $p$ be a point of $E_m$ closer than $\frac1m$ to $x$, and let $q$ be the value for $p$ in the table. Go from $f(x)$ to $f(p)$, to $q$, to $g(p)$, and to $g(x)$. Each of the four steps is at most $\frac13$. So $|f(x) - g(x)| \le \frac43 < 2$. *The two maps are never opposite, and they are of the same kind.*
:::

How many tables are there? For each $m$ the set $E_m$ is finite, and there are countably many fractions, so there are countably many lists of values. For a list of finitely many fractions is a point with fractional coordinates, and [there are countably many of these](/read/dev.top.connected.countable-holes.more-routes-than-holes). And there are countably many numbers $m$. Give each kind a table of one of its maps. Different kinds get different tables.

:::atom top.mapping.countably-many-kinds | The kinds can be put in a list
Let $K$ be a compact metric space and $n \ge 0$. The continuous maps from $K$ to $S^n$ fall into at most countably many homotopy classes.
:::

:::recall guess
The kinds of walks can be put in an endless list, or in a finite one. We know this without any idea of what distinguishes them. For the circle the list is infinite: the walks that go round $0$, $1$, $-1$, $2$, $-2$, $\dots$ times are all of different kinds, and there are no others.
:::

In [the grid with ten columns](/read/dev.top.mapping.ascoli.notes-in-a-grid) all functions had a common margin, and one number of columns served for all. Here there is no common margin. Each map may need a grid of its own. *That is why the tables are countably many and not finitely many.*

## What was special about the sphere?

Only two things. Points that are close to each other are joined by a short path that depends continuously on them. And countably many points come close to all points. The second is true in every compact metric space. Can one simply leave out the first?

:::atom top.mapping.false-kinds | Is it true?
"Let $K$ and $Y$ be compact metric spaces. The continuous maps from $K$ to $Y$ fall into at most countably many homotopy classes."
:::

:::pause
Let $K$ be a single point, and let $Y$ be the space of all endless lists of the digits $0$ and $1$. What are the maps, and what are the paths?
+++
A map is a point of $Y$, that is, a list. Along a path each digit is a continuous function with values $0$ and $1$ on an interval, so [it does not change](/read/dev.top.connected.intervals.nobody-at-a-border). So all paths stand still, and *each list is a kind of its own*. The lists cannot be put in a sequence. In this space there are different points as close as one likes that are not joined by any path.
:::

::drills tables

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two maps are homotopic if a film leads from one to the other. Over a compact space this is a path in the space of maps.
- Maps to a sphere that are never opposite are homotopic. One slides along the segment and divides by the length.
- So the homotopy classes are open and closed, and different ones have at least the distance $2$.
- A rough table fixes the kind, if it says also how fine it is. There are countably many tables, so there are at most countably many kinds.
- For this one need not know what distinguishes the kinds.
:::

## Problems

:::write memory proof | From memory
Prove that the continuous maps from a compact metric space $K$ to the circle $S^1$ fall into at most countably many homotopy classes. Prove also the fact about maps that are never opposite, if you use it.
+++ hint
What do two maps with the same table have in common?
+++
*Never opposite.* Let $|f(x) - g(x)| < 2$ for all $x$. If $(1 - t) f(x) + t g(x) = 0$ for some $t$ in $[0, 1]$, the lengths give $1 - t = t$, so $f(x) = -g(x)$ and $|f(x) - g(x)| = 2$. So this vector is never $0$, and divided by its length it is a homotopy from $f$ to $g$.

*Tables.* For each $m \ge 1$ let $E_m$ be a finite subset of $K$ such that each point of $K$ is closer than $\frac1m$ to a point of $E_m$. For a continuous $f$ there are $m$ with $|f(x) - f(y)| \le \frac13$ whenever $d(x, y) < \frac1m$, and for each $p \in E_m$ a point $q(p)$ with rational coordinates and $|f(p) - q(p)| \le \frac13$. If $g$ has the same $m$ and the same $q$, take for any $x$ a $p \in E_m$ closer than $\frac1m$. Then
$$\begin{aligned} |f(x) - g(x)| &\le |f(x) - f(p)| + |f(p) - q(p)| \\ &\quad + |q(p) - g(p)| + |g(p) - g(x)| \le \tfrac43 < 2, \end{aligned}$$
so $f$ and $g$ are homotopic.

*Counting.* For each $m$ there are countably many functions $q$ from the finite set $E_m$ to the pairs of fractions. So there are countably many tables. Choose a map in each class and a table of it. Two classes never get the same table.
:::

:::write missed-point proof | Three uses of the shorter arc
(a) Let $f$ be a continuous map from a space $X$ to $S^n$ that does not reach every point. Show that $f$ is homotopic to a constant map.

(b) Let $f$ be a continuous map from $S^n$ to $S^n$ with $f(x) \ne x$ for all $x$. Show that $f$ is homotopic to the map $x \mapsto -x$.

(c) Let $K$ consist of $m \ge 1$ separate points. How many homotopy classes of maps from $K$ to $S^n$ are there?
+++ hint
Look each time for a map that is never opposite to $f$.
+++
(a) Let $q$ be a point that is not reached, and let $c$ be the constant map with the value $-q$. Then $f(x) \ne q = -c(x)$ for all $x$. So $f$ and $c$ are homotopic.

(b) Let $a(x) = -x$. The assumption $f(x) \ne x$ says that $f(x) \ne -a(x)$.

(c) A map is a list of $m$ points of $S^n$, and a homotopy is a list of $m$ paths. For $n = 0$ all paths stand still, and there are $2^m$ classes. For $n \ge 1$ any two points of the sphere are joined by a path: if they are not opposite, by an arc, and otherwise by way of a third point. So there is one class.
:::

:::write open-target proof | Tables for other targets
Let $U$ be an open subset of $\mathbb R^n$, and let $K$ be a nonempty compact metric space.

(a) Let $f$ be a continuous map from $K$ to $U$. Show that there is $\varepsilon > 0$ such that each continuous map $g$ from $K$ to $\mathbb R^n$ with $|f(x) - g(x)| < \varepsilon$ for all $x$ has its values in $U$ and is homotopic to $f$ as a map to $U$.

(b) Conclude that the continuous maps from $K$ to $U$ fall into at most countably many homotopy classes.

(c) The invertible real matrices with $n$ rows and columns are an open subset of the space of all matrices. What do you learn about families of invertible matrices? Give two maps from a single point to this space that are not homotopic.
+++ hint
In (a), how far is $f(K)$ from the points outside of $U$?
+++ hint
In (b) the table needs one more entry, since $\varepsilon$ depends on $f$.
+++
(a) If $U = \mathbb R^n$, every $\varepsilon$ will do. Otherwise the distance of $f(x)$ from the closed set outside of $U$ is a continuous and positive function of $x$, so it has a least value $\varepsilon > 0$ on the compact space $K$. If $|f(x) - g(x)| < \varepsilon$, then all points $(1 - t) f(x) + t g(x)$ have a distance less than $\varepsilon$ from $f(x)$, so they lie in $U$. This is a homotopy.

(b) Let $k$ be a whole number with $\frac1k \le \varepsilon$. A table of $f$ consists of $k$, of a number $m$ with $|f(x) - f(y)| < \frac1{4k}$ whenever $d(x, y) < \frac1m$, and of values with rational coordinates for the points of $E_m$, with errors less than $\frac1{4k}$. If $f$ and $g$ have the same table, then $|f(x) - g(x)| < \frac1k \le \varepsilon$ for all $x$, so they are homotopic. There are countably many tables.

(c) A family of invertible matrices that depends continuously on a point of $K$ is a map from $K$ to this open set. So there are at most countably many kinds of such families. For a single point, take a matrix with a positive determinant and one with a negative determinant. Along a path of invertible matrices the determinant is continuous and never $0$, so its sign does not change.
:::
