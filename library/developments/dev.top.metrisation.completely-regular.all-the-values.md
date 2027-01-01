---
id: dev.top.metrisation.completely-regular.all-the-values
title: What do all functions together know about a space?
status: draft
commission: the reading "what-do-all-functions-know" of the inquiry "functions-enough" in docs/proposals/levels
mathematics: dev.top.metrisation.completely-regular.all-the-values/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

A telephone finds its place by its distances from a few satellites. In the plane three distances fix a point, if the three centres do not lie on one line. *Values of functions become coordinates.*

Now let us be as generous as possible. Take as coordinates of a point $x$ the values $f(x)$ of *all* continuous functions $f$ from the space to $[0, 1]$. On the line surely nothing is lost.

But now change the line a little. The old open sets stay open. In addition we allow that the points $1, \frac12, \frac13, \dots$ are [taken out of an open interval][^punched], and call the rest open too. In this space the sequence $1, \frac12, \frac13, \dots$ *no longer tends to $0$*, for around $0$ there is now an open set that contains none of these points.

[^punched]: ![punched]
  An open set around $0$ in the changed line. The points $\frac1n$ are missing. Around every other point there are the same small open sets as before.

:::write guess line | What do the functions notice?
On the changed line there are more open sets, so perhaps there are more continuous functions. Is there one that has the value $0$ at $0$ and the value $1$ at all points $\frac1n$? Guess.
:::

## They notice nothing

Let $f$ be a continuous real function on the changed line, and let $\varepsilon > 0$. Around $0$ there is an open set on which $f$ differs from $f(0)$ by less than $\varepsilon$. It contains all points of some interval $(-\delta, \delta)$, except perhaps the points $\frac1n$.

Now look at one of the points $\frac1n$ with $\frac1n < \delta$. As near to it as one likes there are points of the interval that are *not* missing. At these $f$ is nearer than $\varepsilon$ to $f(0)$. And $f$ is continuous at $\frac1n$. So $f(\frac1n)$ differs from $f(0)$ by at most $\varepsilon$.

So $f(\frac1n)$ tends to $f(0)$ after all, and *$f$ is continuous in the old sense*. The two lines have exactly the same continuous real functions. They tell any two points apart, for $f(x) = x$ is one of them. (With values in $[0, 1]$ the smaller of the numbers $1$ and $|x - p|$ tells $p$ from any other point.) And yet they claim that $\frac1n$ tends to $0$, which is not true in the changed line.

:::atom top.functions.false-points-enough | Not true
"If the continuous functions tell any two points of a space apart, the space is a part of a product of intervals, with the values as coordinates."
:::

So we have to ask for more. The points $\frac1n$ form a set $A$ that is closed in the changed line, and $0$ does not belong to it. *No continuous real function is $1$ at $0$ and $0$ on all of $A$*, since $f(\frac1n)$ tends to $f(0)$.

## Points and closed sets

:::atom top.metrisation.completely-regular | Enough functions
A space is called *completely regular* if its points are closed and if for every closed set $A$ and every point $x$ outside $A$ there is a continuous function $f$ from the space to $[0, 1]$ with $f(x) = 1$ and $f = 0$ on $A$.
:::

[Normal spaces whose points are closed](/read/dev.top.functions.normal-tests.contour-lines) have this property, so all spaces with a distance and all compact Hausdorff spaces. And every subspace $Y$ of such a space has it: a closed set of $Y$ is the part in $Y$ of a closed set of the whole space, and one can restrict the function.

Let $F$ be a family of continuous functions from $X$ to $[0, 1]$. The *cube* $[0, 1]^F$ has one direction for each function of $F$, and the map
$$e(x) = \text{the list of all values } f(x), \text{ for } f \in F$$
sends $X$ into this cube. (Real functions with other values can be used in the same way. Then real numbers are the coordinates, and a product of lines takes the place of the cube.) **If the points of $X$ are closed and $F$ tells every point from every closed set not containing it, then $e$ is a homeomorphism from $X$ to its image.** We say that $X$ is a part of the cube.

*It is continuous*, because each coordinate is one of the functions.

*It is one to one.* If $x \ne y$, then $\lbrace y \rbrace$ is a closed set that does not contain $x$. Some $f$ tells them apart.

*Points whose images are near are near.* Let $U$ be an open set around $x$. All points outside $U$ form a closed set. Take $f \in F$ with $f(x) = 1$ and $f = 0$ outside $U$. If the coordinate with the name $f$ of $e(y)$ is not $0$, then $y$ lies in $U$. [One single coordinate is enough to hold $y$ in $U$][^one].

[^one]: The points of the cube at which this one coordinate is positive form an open set of the cube.

*For single points the condition makes the map one to one, and for all closed sets it makes the inverse map continuous.* This was the difference that we had missed.

::live top-functions/two-values

:::pause
In the tool take $\cos t$ and $\sin t$ on the stretch $0 \le t < 2 \pi$. They tell all points apart. Which closed set can they not tell from the point $0$?
+++
For example the set of all $t$ with $\pi \le t < 2 \pi$. It is closed in the stretch. Its points near $2 \pi$ have [values as near as one likes][^ends] to those of $0$. So every function that is made continuously from $\cos t$ and $\sin t$ and is $0$ on this set is also $0$ at the point $0$.
:::

[^ends]: ![ends]
  The end of the stretch comes back to the image of its beginning. The points are far from each other, and their images are near.

::drills told-apart

## If the space is compact

On the circle itself the two functions $\cos t$ and $\sin t$ are enough, though they need only tell points from points. This is no accident.

:::atom top.functions.compact-coordinates | Then points are enough
Let $X$ be compact, and let $F$ be a family of continuous functions from $X$ to $[0, 1]$ that tells any two points apart. Then the map $e$ from $X$ to the cube is a homeomorphism to its image, and the image is closed.
:::

The map $e$ is a continuous bijection from the compact space $X$ to its image $e(X)$. The image is a Hausdorff space, since cubes are Hausdorff spaces. Such a map [is a homeomorphism for free](/read/dev.top.finite.new-point.over-the-top). And the image is compact, so it is closed in the cube. *Compactness gives what otherwise the closed sets had to give.*

:::pause
How many functions does one need for a closed disc, and how many for a set of a thousand separate points?
+++
For a disc with a positive radius two are enough, the two coordinates. One is not enough, for it would tell all points of the boundary circle apart, and the last problem below shows that this is impossible. For the thousand points one function is enough: give them a thousand different values. The number of points alone does not decide it. The stretch $0 \le t < 2 \pi$ and the circle have equally many points, for $t \mapsto (\cos t, \sin t)$ is a bijection. To tell the points of the stretch apart the one function $t$ is enough, and the circle needs two.
:::

## The spaces that live in cubes

Which spaces are parts of cubes? A completely regular space is one, with all continuous functions to $[0, 1]$ as coordinates. Conversely, [a cube is compact](/read/dev.top.compact.tychonoff.shoes-and-socks), whatever the number of its directions, and it is a Hausdorff space. So it is completely regular, and all its parts are too. We have found:

**A space is completely regular if and only if it is a part of a cube, and if and only if it is a part of some compact Hausdorff space.**

:::note
![ladder]
How well can one tell things apart in a space whose points are closed? The functions are continuous, with values in $[0, 1]$, and they are $1$ on the first thing and $0$ on the second. Each step asks for more than the one below. Below the first step with functions there are Hausdorff spaces with many points on which every continuous real function is constant.
:::

The property passes to subspaces and to products of any number of spaces. This is more than one can say of normal spaces: [a product of two normal spaces need not be normal](/atom/top.metrisation.false-product).

## The largest compact space around $X$

Let $X$ be completely regular, take *all* continuous functions to $[0, 1]$ as coordinates, and think of $X$ as a part of the cube. The closure of $X$ in the cube is a compact Hausdorff space $\beta X$, and $X$ is dense in it.

:::atom top.metrisation.stone-cech | Everything extends
Every continuous map from $X$ to a compact Hausdorff space $K$ extends in exactly one way to a continuous map from $\beta X$ to $K$. In particular every bounded continuous real function on $X$ extends to $\beta X$.
:::

*For a continuous function $f$ from $X$ to $[0, 1]$* there is nothing to do. It is one of the coordinates, and a coordinate is defined on the whole cube.

*For a continuous map $h$ from $X$ to $K$* think of $K$ as a part of its own cube, with all continuous functions $g$ from $K$ to $[0, 1]$ as coordinates. We need the coordinate $g(h(x))$ for each $g$. But $g \circ h$ is a continuous function from $X$ to $[0, 1]$, so it is a coordinate of $\beta X$. All these coordinates together give a continuous map from $\beta X$ to the cube of $K$. It sends the dense part $X$ into the closed set $K$. So it sends [all of $\beta X$ into $K$][^closed].

[^closed]: The points that are sent into $K$ form a closed set, and it contains $X$. There is only one extension, because two continuous maps to a Hausdorff space that agree on a dense part are equal.

For the numbers $1, 2, 3, \dots$, each open by itself, $\beta X$ is [the space of all ultrafilters](/read/dev.top.finite.standing-still.every-question-answered). In general let $Z$ be any compact Hausdorff space that contains $X$ as a dense part. Extend the inclusion of $X$ in $Z$ to $\beta X$. The image is compact, so it is closed in $Z$, and it contains the dense part $X$. So it is all of $Z$. *Every such space is an image of $\beta X$, under a map that fixes the points of $X$.* In this sense $\beta X$ is the largest. And its points can be found in the ring of the bounded continuous functions on $X$ alone. [How?](/read/dev.top.functions.ring-knows-space.eight-solutions)

:::recall guess
There is no such function. The changed line has more open sets, but it has the same continuous real functions as the usual line.
:::

::drills around-x

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Values of continuous functions to $[0, 1]$ are coordinates. Every family of such functions gives a continuous map into a cube with one direction for each function. For a completely regular space and all such functions this map is a homeomorphism to its image.
- To get the topology back it is enough that the coordinates tell every point from every closed set without it, if points are closed. If the space is compact, it is enough that they tell points from points.
- The changed line has the same continuous real functions as the usual one. So these functions cannot know it.
- The completely regular spaces (their points are closed, and they have enough functions) are exactly the parts of cubes, or of compact Hausdorff spaces.
- With all continuous functions to $[0, 1]$ as coordinates, the closure of a completely regular space is the largest compact Hausdorff space around it, and every bounded continuous real function extends to it.
:::

## Problems

:::write many-points proof | Enough functions, in one piece, so not countable
Let $X$ be completely regular.

(a) Let $X$ be connected with at least two points. Show that some continuous function from $X$ to $[0, 1]$ takes every value. Conclude that the points of $X$ cannot be put in a list.

(b) The positive whole numbers have [a topology](/read/dev.top.connected.golomb.what-colour-has-thirty) in which they are connected and any two points have disjoint open sets around them. What does (a) say about it?

(c) Let $K$ be a compact and $A$ a closed subset of $X$ without a common point. Show that there is a continuous function from $X$ to $[0, 1]$ that is $1$ on $K$ and $0$ on $A$.
+++ hint
For (a), what is the image of a connected space?
+++ hint
For (c), first one function for each point of $K$, with $f_x(x) = 1$. Where is it greater than $\frac12$?
+++
(a) Let $x \ne y$. Since $\lbrace y \rbrace$ is closed, there is a continuous $f$ with $f(x) = 1$ and $f(y) = 0$. Its values form a connected set, so all numbers between $0$ and $1$ occur. If the points of $X$ could be put in a list, so could these numbers, and this is impossible.

(b) This space is a list and connected. So it is not completely regular, and it is not a part of a cube, nor of any compact Hausdorff space.

(c) If $K$ is empty, take $f = 0$. For $x \in K$ let $f_x$ be continuous with $f_x(x) = 1$ and $f_x = 0$ on $A$. The open sets where $f_x > \frac12$ cover $K$, so finitely many of them do, for $x_1, \dots, x_n$. The sum $g = f_{x_1} + \dots + f_{x_n}$ is $0$ on $A$ and greater than $\frac12$ on $K$. Take the smaller of $1$ and $2g$.
:::

:::write memory proof | From memory
Let $X$ be a space whose points are closed, and let $F$ be a family of continuous functions from $X$ to $[0, 1]$ such that for each closed $A$ and each $x$ outside $A$ some $f \in F$ has $f(x) = 1$ and $f = 0$ on $A$. Prove that $X$ is homeomorphic to its image in the cube. Then prove that for compact $X$ it is enough that $F$ tells any two points apart.
+++ hint
In the first part, start with an open set $U$ around $x$, and find an open set of the cube.
+++
Let $e(x)$ be the list of the values $f(x)$. Each coordinate of $e$ is continuous, so $e$ is. If $x \ne y$, take $f$ for $x$ and the closed set $\lbrace y \rbrace$. Then $f(x) = 1$ and $f(y) = 0$, so $e(x) \ne e(y)$. Let $U$ be open around $x$. Take $f$ for $x$ and the closed set of all points outside $U$. The points of the cube with a positive coordinate for $f$ form an open set $W$ with $e(x) \in W$. If $e(y) \in W$, then $f(y) > 0$, so $y \in U$. So the inverse map from $e(X)$ to $X$ is continuous at $e(x)$.

Now let $X$ be compact, and let $F$ tell points apart. Then $e$ is continuous and one to one. Two different points of the cube differ in a coordinate and can be separated there, so the cube and its part $e(X)$ are Hausdorff spaces. If $C$ is closed in $X$, it is compact, so $e(C)$ is compact and therefore closed in $e(X)$. So the inverse map is continuous.
:::

:::write how-few proof | With how few functions?
(a) Show that for each continuous real function $f$ on the circle there is a point $z$ with $f(z) = f(-z)$. Conclude that one function is not enough to make the circle a part of the line, and that two are enough to make it a part of the plane.

(b) Let $X$ be compact, and let $f_1, \dots, f_n$ be continuous real functions on $X$ that tell any two points apart. Show that $X$ is homeomorphic to a closed and bounded part of $\mathbb R^n$.

(c) The surface of a ball is a part of space. Show that one function is not enough for it. (Two are not enough either. This is a [harder theorem](/atom/top.loops.borsuk-ulam).)
+++ hint
For (a), look at $g(z) = f(z) - f(-z)$ at $z$ and at $-z$.
+++
(a) The function $g(z) = f(z) - f(-z)$ is continuous, and $g(-z) = -g(z)$. The circle is connected, so the values of $g$ form an interval that contains with each number also its negative. So it contains $0$. At this point $f(z) = f(-z)$, so $f$ is not one to one. The two coordinates of the plane tell all points of the circle apart.

(b) The map $x \mapsto (f_1(x), \dots, f_n(x))$ is continuous and one to one, from a compact space to a Hausdorff space. So it is a homeomorphism to its image. The image is compact, so it is closed and bounded.

(c) The surface contains a circle, for example the equator. A continuous function that tells all points of the surface apart would do so on this circle, against (a). For two functions the equator is no help, since two coordinates do tell its points apart. The theorem of Borsuk and Ulam says even more than we need: two continuous real functions on the surface always take the same pair of values at some two opposite points.
:::
