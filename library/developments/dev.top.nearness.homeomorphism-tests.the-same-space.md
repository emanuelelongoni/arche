---
id: dev.top.nearness.homeomorphism-tests.the-same-space
title: When are two spaces the same?
status: draft
commission: the reading "when-spaces-are-the-same" of the inquiry "without-distance" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.nearness.homeomorphism-tests.the-same-space/checks/
mathematics: dev.top.nearness.homeomorphism-tests.the-same-space/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Move every real number $x$ to a new place, namely to

$$h(x) = \frac{x}{1 + |x|} .$$

So $1$ goes to $\tfrac12$, $2$ to $\tfrac23$, $3$ to $\tfrac34$, and a million to a place just below $1$. The numbers below zero go to the other side in the same way. No two numbers meet, their order stays as it was, and [the whole endless line has found room][^squeeze] between $-1$ and $1$.

:::aloud
$h(x)$ | h of x
$\lvert x \rvert$ | the absolute value of x
:::

[^squeeze]: ![squeeze]
  The line above, and below it the interval from $-1$ to $1$. The numbers $0, 1, 2, 3$ and their negatives are joined to their new places.

Has the line lost anything? Its length, surely. But if we only ask which sets are open, or which sequences converge, then nobody can tell the interval from the line.

Now add to the interval its two ends, $-1$ and $1$. Two more points are not much, compared with so many. And yet, as we shall see, this is a different space. No map, however clever, turns it into the line without tearing something, now or on the way back.

So we need to know what "the same" means here, and how one can ever be sure that two spaces are different.

## Nothing torn, in both directions

What makes $h$ so good? First, one can go back. If $y = h(x)$, then $1 - |y| = \frac{1}{1 + |x|}$, and therefore $x = \frac{y}{1 - |y|}$. This formula also shows that each $y$ with $|y| < 1$ is reached, for $h$ sends this $x$ to $y$. So $h$ is a [bijection][^bijection] from the line to the open interval $(-1, 1)$. Second, $h$ is continuous. Third, the way back is continuous too. Both are quotients of continuous functions, and the denominators are never $0$.

:::aloud
$(-1, 1)$ | the open interval from minus one to one
$[0, 1)$ | the interval from zero to one, with zero and without one
:::

[^bijection]: A map is a *bijection* if every point of the target is the image of exactly one point. Then there is an inverse map. Here $|h(x)| < 1$ for every $x$.

:::atom top.infinity.embedding | Homeomorphisms
A *homeomorphism* from a space $X$ to a space $Y$ is a continuous bijection whose inverse is continuous. If there is one, the spaces are called *homeomorphic*.
:::

Do we have to ask for the inverse as well? For groups we do not. If a homomorphism is a bijection, [its inverse is a homomorphism][^homs] without further work. Perhaps we are too careful here too.

[^homs]: Let $f(xy) = f(x) f(y)$ for all $x, y$, and let $f$ be a bijection with inverse $g$. For $a = f(x)$ and $b = f(y)$ we get $ab = f(xy)$. So $g(ab) = xy = g(a) g(b)$.

:::pause
Take the numbers $t$ with $0 \le t < 1$ and [wind them once around a circle][^wind]: send $t$ to the point $(\cos 2 \pi t, \sin 2 \pi t)$. This is a bijection onto the circle, and it is continuous. Is its inverse continuous?
+++
No. On the circle the points that belong to $\tfrac12, \tfrac23, \tfrac34, \dots$ converge to the starting point $(1, 0)$, which belongs to $0$. But the numbers $\tfrac12, \tfrac23, \tfrac34, \dots$ do not converge to $0$. To go back one has to cut the circle.
:::

[^wind]: ![wind]
  The interval without its right end, wound around the circle. The $0$ at the circle marks the place to which $0$ goes. The late numbers arrive next to it.

So the care was needed. A continuous map must not tear anything apart, but it may bring far points close together. On the way back they are torn apart.

Still, one does not have to find the inverse in order to see that it is continuous. Let $f : X \to Y$ be a bijection and $g$ its inverse. That $g$ is continuous means: for each open set $U$ of $X$, the points that $g$ sends into $U$ form an open set of $Y$. Which points are these? Exactly the points $f(x)$ with $x$ in $U$. So all that we need is that $f$ carries open sets to open sets.

:::atom top.nearness.homeomorphism-tests | Tests for a homeomorphism
A continuous bijection is a homeomorphism if and only if it carries every open set to an open set. It is also enough, and necessary, that it carries every [closed set][^closed] to a closed set.
:::

[^closed]: A set is *closed* if its complement is open. A bijection carries the complement of a set to the complement of its image. So for bijections the two conditions say the same.

The winding map fails this test. The numbers $t$ with $0 \le t < \tfrac12$ form [an open set of the space $[0, 1)$][^part]. Their image is a half circle that contains the point $(1, 0)$, but nothing of what lies on one side of it. This half circle is not open.

[^part]: A set is open *in* a part $A$ of the line or the plane if with each of its points it contains all points *of $A$* that are near enough. To the left of $0$ there are no points of $[0, 1)$.

::drills tests

## What can be carried over

A homeomorphism is a perfect dictionary. It translates points to points and open sets to open sets, and back. So a sentence about $X$ that speaks only of points and open sets becomes a sentence about $Y$, and one is true if and only if the other is. Here are some that can be translated.

- The sequence $x_1, x_2, \dots$ converges to $x$.
- Every point forms an open set by itself.
- The space is a union of two open sets that have no common point and are not empty.
- Every continuous function from the space to the real numbers is bounded.

And here are some that cannot be: the space has length $2$; the space is bounded. They speak of distances, and both are true for $(-1, 1)$ and false for the line.

One case is less obvious. In the line [every Cauchy sequence converges][^cauchy]. In the interval $(-1, 1)$ the sequence $\tfrac12, \tfrac23, \tfrac34, \dots$ is Cauchy, but its limit $1$ is missing.

[^cauchy]: A sequence is a *Cauchy sequence* if for each $\varepsilon > 0$, from some place on, any two of its terms are closer to each other than $\varepsilon$. A space with a distance is *complete* if each of its Cauchy sequences converges in it. [What can be said with distances alone?](/read/dev.ana.near.limits.distances-alone)

:::pause
The line is complete, and the interval $(-1, 1)$ is not. But they are homeomorphic. What has gone wrong?
+++
Nothing. "Cauchy" speaks of the distance between two terms, and not only of open sets. The homeomorphism carries the sequence $1, 2, 3, \dots$ to $\tfrac12, \tfrac23, \tfrac34, \dots$. The first is not a Cauchy sequence and the second is one. So completeness belongs to the distance and not to the open sets.
:::

One can say it even more sharply, on the line alone. Let the new distance between $x$ and $y$ be $|h(x) - h(y)|$, the distance of the new places. It gives the same open sets on the line as the usual distance, because $h$ and its inverse are continuous. For the new distance $1, 2, 3, \dots$ is a Cauchy sequence without a limit.

::drills carried

## How to be sure that there is no homeomorphism

To show that two spaces are the same, one has to find one map. To show that they are different, one would have to exclude all maps, and there is no list of them. So one looks for a property that can be translated, and that one of the spaces has and the other one has not.

Why should the interval with its two ends differ from the line? We feel that the ends are special. But "end" is a word of ours, not of the dictionary. Let us find a sentence that says it with continuous maps only.

Take any point $p$ of the line, and a walker who wants to go from the left of $p$ to the right of $p$. They have to pass through $p$. Take an end of an interval instead. Nobody who walks between two other points has to pass through it.

A *walk* in a space $X$ from $q$ to $r$ is a continuous map $w$ from the interval $[0, 1]$ to $X$ with $w(0) = q$ and $w(1) = r$. Let us call a point $p$ of $X$ [a *gate*][^gates] if there are two other points $q$ and $r$ such that every walk from $q$ to $r$ passes through $p$. (The word is ours, for this page. If no walk leads from $q$ to $r$ at all, this counts as true.)

[^gates]: ![gates]
  The line, and the interval together with its two ends. Black points are gates. The two white points belong to the interval too, but they are not gates.

A homeomorphism $f$ carries a walk $w$ to the walk $t \mapsto f(w(t))$, and its inverse carries it back. So it carries gates to gates, and points that are not gates to points that are not.

- *On the line every point $p$ is a gate.* A walk from $p - 1$ to $p + 1$ is a continuous function whose values begin below $p$ and end above $p$. By [the intermediate value theorem][^ivt] it takes the value $p$.
- *In $[0, 1]$ the points $0$ and $1$ are not gates*, and all others are. Between two points other than $0$ one can walk straight from one to the other, and one does not meet $0$. The same holds for $1$. If $0 < p < 1$, then a walk from $0$ to $1$ has to take the value $p$, as on the line.
- *In the plane no point is a gate.* From $q$ to $r$ one walks straight, and if $p$ is in the way, one goes by a point beside it.

[^ivt]: A continuous function on $[0, 1]$ with real values takes every value between its first and its last one.

So the line, the interval with its ends and the plane are three different spaces. One property has excluded all maps at once.

:::pause
Are any two of these spaces homeomorphic: $[0, 1]$, $[0, 1)$, $(0, 1)$, the circle?
+++
No. In this order, they have two points that are not gates, one such point, none, and infinitely many. For the circle: between two points there are two ways, one along each side, and a point $p$ blocks only one of them. So no point of the circle is a gate.
:::

::live top-nearness/own-figure

::drills gates

Nobody promised that a property will be found. The circle and the plane both have no gates at all, and they are different nevertheless. One needs a finer question, and it is among the problems below. Large parts of topology are the search for such questions.

## The same space, seen from its own points

There may be many homeomorphisms from a space to itself. One can do two of them one after the other, and one can undo each. So they form a group, and this group moves the points around. The points to which it can carry a given point form [the *orbit* of this point][^orbits]. On the line one can carry any point to any other: to move $p$ to $q$, add $q - p$ to every number. All points of the line look alike.

[^orbits]: Orbits appear wherever a group moves something. Two orbits are equal or have no common point. [What is an arbitrary action made of?](/read/dev.grp.actions.decomposition-into-orbits.pieces)

In $[0, 1]$ this is not so. No homeomorphism carries an end to a point that is not an end, because points that are not gates go to points that are not gates. But one can [carry any inner point to any other][^bend], and one can exchange the ends by $x \mapsto 1 - x$. So there are two kinds of points, the two ends and all the others.

[^bend]: ![bend]
  A homeomorphism of $[0, 1]$ that carries $p$ to $q$. Its graph consists of two straight pieces.

:::note
*Which points look alike?* A group answers such a question better than our eyes. Where we see "the ends", the group has an orbit with two elements. Felix Klein [proposed in 1872](https://arxiv.org/abs/0807.3161) to understand every geometry in this way, by the group of the maps that it allows.
:::

:::write whole-proof proof | The plane does not fit into the line
We know that the plane is not homeomorphic to the line. Now prove more: there is no continuous map from the plane to the line that takes no value twice. You may use the intermediate value theorem.
+++ hint
Suppose that there is one, $f$. Choose three points $q, p, r$ of the plane such that $f(p)$ lies between $f(q)$ and $f(r)$.
+++ hint
Walk from $q$ to $r$ without touching $p$. What does $f$ do along the way?
+++
Suppose that $f$ is such a map. Take any three points of the plane. Their values are three different numbers. Let $p$ be the point whose value lies between the other two, and call the others $q$ and $r$.

There is a walk $w$ from $q$ to $r$ that does not pass through $p$. If $p$ is not on the segment from $q$ to $r$, take this segment. If it is, choose a point $s$ that is not on the line through $q$ and $r$, and walk straight from $q$ to $s$ and then straight from $s$ to $r$. These two segments meet the line through $q$ and $r$ only in $q$ and in $r$, so $p$ is not on them.

The map $t \mapsto f(w(t))$ is a continuous function on $[0, 1]$ that begins with $f(q)$ and ends with $f(r)$. So it takes the value $f(p)$, which lies between them: there is $t$ with $f(w(t)) = f(p)$. Since $f$ takes no value twice, $w(t) = p$. This contradicts the choice of $w$.
:::

So one cannot describe the points of the plane by a single number, if near points are to have near numbers and different points different ones. Two coordinates are not a habit. They are needed.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two spaces are the same if there is a bijection between them that is continuous in both directions. One direction is not enough.
- For a continuous bijection, look at where it carries the open sets.
- What is said with open sets only can be carried over. Length, bounds and completeness cannot.
- To show that two spaces are different, do not fight against the maps. Find a property that every homeomorphism has to respect, and that only one of the two spaces has.
- To find it, watch what feels special, and say it in words that the dictionary knows.
:::

## Problems

:::write orbits proof | Two kinds of points
Prove the claims on $[0, 1]$ above. If $p$ and $q$ lie strictly between $0$ and $1$, then some homeomorphism of $[0, 1]$ to itself carries $p$ to $q$. No homeomorphism carries $0$ to $p$. What are the orbits for the space $[0, 1)$?
+++ hint
Let the map be $x \mapsto \tfrac{q}{p} x$ up to $p$, and find a similar formula beyond $p$.
+++
Let $f(x) = \tfrac{q}{p} x$ for $x \le p$ and $f(x) = 1 - \tfrac{1 - q}{1 - p}(1 - x)$ for $x \ge p$. At $x = p$ both formulas give $q$, so $f$ is continuous. It increases from $0$ to $q$ and then from $q$ to $1$, so it is a bijection of $[0, 1]$. The inverse is given by the same formulas with $p$ and $q$ exchanged, so it is continuous. And $f(p) = q$.

A homeomorphism carries points that are not gates to points that are not gates. The point $0$ is not a gate of $[0, 1]$, and $p$ is one: a walk from $0$ to $1$ takes the value $p$. So $0$ is not carried to $p$.

In $[0, 1)$ the point $0$ is the only one that is not a gate, since a walk from $0$ to a number beyond $p$ passes through $p$. So it stays where it is. The formulas for $f$ give a homeomorphism of $[0, 1)$ as well, since $f(1) = 1$. So the orbits are $\lbrace 0 \rbrace$ and $(0, 1)$.
:::

:::write circle-plane proof | Two points at once
Show that the circle is not homeomorphic to the plane. Show that it is not homeomorphic to a subset of the line either.
+++ hint
In the circle, take away two points. Can one still walk between any two others?
+++ hint
For the second part choose a point of the image that is neither the leftmost nor the rightmost of three.
+++
In the circle let $p = (1, 0)$, $p' = (-1, 0)$, $q = (0, 1)$ and $r = (0, -1)$. A walk from $q$ to $r$ has a second coordinate that begins with $1$ and ends with $-1$. So it is $0$ somewhere, and there the walk is at $p$ or at $p'$. So in the circle there are four different points $q, r, p, p'$ such that every walk from $q$ to $r$ passes through $p$ or $p'$. A homeomorphism would carry them to four such points of the plane, which we call $q, r, p, p'$ again. But in the plane there are infinitely many points $s$ on the line that stands at a right angle to the segment from $q$ to $r$ in its midpoint. For each $s$ walk straight from $q$ to $s$ and then straight to $r$. Two such walks, for different $s$, have only $q$ and $r$ in common. So $p$ lies on at most one of them, and $p'$ on at most one. One of the others avoids both.

Let $f$ be a homeomorphism from the circle to a subset of the line. Take three points of the circle, and let $p$ be the one whose image lies between the images of the other two, $q$ and $r$. There is a walk $w$ from $q$ to $r$ in the circle that avoids $p$. The function $t \mapsto f(w(t))$ is continuous and takes the value $f(p)$, by the intermediate value theorem. So $w(t) = p$ for some $t$, a contradiction.
:::

:::write complete-interval proof | Making an interval complete
Find a distance on the open interval $(0, 1)$ that gives the usual open sets, and for which every Cauchy sequence converges to a point of $(0, 1)$.
+++ hint
The line has such a distance. Borrow it.
+++
The map $k(x) = 2x - 1$ is a homeomorphism from $(0, 1)$ to $(-1, 1)$. Let $g(x) = \frac{k(x)}{1 - |k(x)|}$. This is a homeomorphism from $(0, 1)$ to the line, since it is $k$ followed by the inverse of the map $h$ from the beginning. Let $e(x, y) = |g(x) - g(y)|$. This is a distance, because $g(x) = g(y)$ only if $x = y$, and the triangle inequality holds on the line.

By its definition $g$ carries the balls for $e$ to the balls of the line. So a set is open for $e$ if and only if its image under $g$ is open in the line. Since $g$ is a homeomorphism, this holds if and only if the set is open in the usual sense.

If $x_1, x_2, \dots$ is a Cauchy sequence for $e$, then $g(x_1), g(x_2), \dots$ is a Cauchy sequence of real numbers. It converges to a number $z$. Let $x$ be the point with $g(x) = z$. Then $e(x_n, x) = |g(x_n) - z|$ becomes as small as one likes, so $x_n$ converges to $x$.
:::
