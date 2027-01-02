---
id: dev.top.finite.new-point.over-the-top
title: Where do the points go that run away?
status: draft
commission: the reading "what-can-added-space-make" of the inquiry "compact" in docs/proposals/levels
mathematics: dev.top.finite.new-point.over-the-top/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Solve the equation $\varepsilon x^2 - x + 1 = 0$ for a small number $\varepsilon$. For $\varepsilon = 0.01$ the solutions are about $1.01$ and $98.99$. For $\varepsilon = -0.01$ they are about $0.99$ and $-100.99$.

Now let $\varepsilon$ go from $0.01$ through $0$ to $-0.01$. The first solution walks quietly through $1$. The second one grows and grows, is not there at all for $\varepsilon = 0$, and comes back from the *far left*. It has jumped from one end of the line to the other.

Bend the line to a circle and close the gap at the top with one additional point. Then nothing jumps. The second solution walks once over the top.

::live top-compact/bent-line

:::write guess line | Another space
We could do the same with a plane, with an open disc, with two separate lines, or with the fractions. What does "near the new point" mean there, if nobody tells us how to bend? Try to say it in one line.
:::

## What must be near?

Let $X$ be a space, and suppose that we want to add one new point $\infty$. The result, $X^* = X \cup \lbrace \infty \rbrace$, should be as good as the circle: compact, and with any two points in disjoint open sets (a *Hausdorff* space). And the points of $X$ should keep [their old open sets][^old]. Which sets around $\infty$ have to be open?

[^old]: We ask that $X$ is an open part of $X^*$, and that its open sets are the old ones. The first says only that the point $\infty$ alone is a closed set, which it is in every Hausdorff space.

We need not decide this. It has already been decided. Suppose that there is such a space, and let $V$ be [an open set around $\infty$][^hood]. What is left, $K = X^* \setminus V$, is a closed subset of a compact space, so it is compact. And it lies in $X$. Conversely, let $K$ be any compact subset of $X$. In a Hausdorff space [compact subsets are closed](/read/dev.top.separation.compact.enough-opens). So $X^* \setminus K$ is open, and it contains $\infty$.

[^hood]: ![hood]
  The upper arc without its ends is an open set around the new point. What it leaves of the line is a closed bounded interval.

So the open sets around $\infty$ are exactly the complements of the compact subsets of $X$. *There is no choice.* A point is near $\infty$ if it is outside a large compact set.

:::pause
Which open sets around $\infty$ belong to the line? And to an open interval such as $(0, 1)$?
+++
Every compact set of the line lies in some $[-R, R]$. So the open sets around $\infty$ consist of $\infty$ and an open set of numbers that contains all numbers greater than some $R$ and all numbers less than $-R$. In $(0, 1)$ every compact set lies in some $[\delta, 1 - \delta]$ with $0 < \delta < \frac12$. So here the open set has to contain all numbers less than some $\delta$ and all numbers greater than $1 - \delta$. Conversely, what such an open set leaves is closed and lies in a compact interval, so it is compact. Both spaces become circles.
:::

## Does it work?

Now let us begin with a Hausdorff space $X$, and *define* the open sets of $X^*$ in this way: the open sets of $X$, and the complements in $X^*$ of the compact subsets of $X$. Did we get what we wanted?

*It is a topology.* The main point is that a union of two compact sets $K$ and $L$ is compact. So the intersection of $X^* \setminus K$ and $X^* \setminus L$, which is $X^* \setminus (K \cup L)$, is again the complement of a compact set. The other cases are [as quick][^cases].

[^cases]: Compact sets are closed in $X$, so $U \cap (X^* \setminus K) = U \setminus K$ is open in $X$. A union in which some $X^* \setminus K$ occurs has as complement a closed subset of $K$, and this is compact.

*It is compact.* Let a family of open sets cover $X^*$. One of them contains $\infty$. It leaves out only a compact set $K$, and finitely many others cover this. The new point has done all the work.

*Is it a Hausdorff space?* Two old points have disjoint open sets around them, as before. For an old point $x$ and $\infty$ we need an open set $U$ around $x$ and a compact set $K$ such that $U$ does not meet $X^* \setminus K$. This means $U \subseteq K$. So $x$ must have [a compact set around it that contains a whole open set around $x$][^local]. If every point has one, the space $X$ is called *locally compact*.

[^local]: ![local]
  The point $x$ has an open set around it inside a compact set. What is outside the compact set belongs to the new point.

:::atom top.finite.new-point | One new point
Let $X$ be a Hausdorff space and $X^* = X \cup \lbrace \infty \rbrace$ with the open sets described above.

- $X^*$ is compact, and $X$ is an open part of it with its old topology.
- $X^*$ is a Hausdorff space if and only if $X$ is locally compact.
- $X$ comes as near to $\infty$ as one likes if and only if $X$ is not compact.
:::

If $X$ is locally compact and not compact, $X^*$ is called the *one-point compactification* of $X$.

:::pause
Add one point to the fractions, regarded as a part of the line. Which fractions can be separated from $\infty$ by disjoint open sets?
+++
None. An open set around a fraction contains all fractions of some interval. If it lay in a compact set $K$ of fractions, $K$ would be closed in the line, and so it would contain the whole interval, with its irrational numbers. So no fraction has a compact neighbourhood. The new point sticks to all the old ones.
:::

If $X$ was compact already, then $X$ itself is one of the allowed sets $K$, and $\lbrace \infty \rbrace$ is open. The new point lies aside, and nothing is near it.

::drills new-spaces

## How does one recognise the result?

We say that the line becomes a circle. How does one prove this without comparing all open sets? Here is a tool for this.

:::atom top.infinity.bijection | Continuous in one direction is enough
A continuous bijection from a compact space to a Hausdorff space is a homeomorphism.
:::

Let $f : Y \to Z$ be such a map. We have to show that the inverse map is continuous, that is, that $f$ sends closed sets to closed sets. A closed subset $C$ of $Y$ is compact. Its image $f(C)$ is compact. And in a Hausdorff space compact sets are closed. That is all.

:::pause yes
The map $t \mapsto (\cos 2 \pi t, \sin 2 \pi t)$ from the numbers $0 \le t < 1$ to the circle is continuous, and each point of the circle is reached exactly once. Is this an example in which the theorem fails without compactness?
+++
Yes. The inverse map tears the circle at the point $(1, 0)$: just below this point the time is near $1$, and at the point it is $0$. The half-open interval is not compact.
:::

Now let $Z$ be *any* compact Hausdorff space, $p$ a point of $Z$, and let $X$ be what is left without $p$. Then $Z$ is nothing but $X^*$. For there is an obvious bijection from $X^*$ to $Z$ that sends $\infty$ to $p$. We have seen at the beginning that the open sets around $p$ are the complements of compact subsets of $X$. So the bijection is continuous, and the theorem says that it is a homeomorphism.

So to find $X^*$, *one needs only one compact Hausdorff space that becomes $X$ if one takes a point away*.

- A circle without its top point is a line. [Project from the top][^project].
- A sphere without its north pole is a plane, by the same projection.
- An interval $[0, 1]$ without the end $1$ is $[0, 1)$.

The circle and the sphere are compact because they are closed and bounded. For the line we know this from the intervals. In the plane and in space [closed balls are compact too](/atom/top.compact.riesz-ball), and a closed bounded set is a closed part of such a ball. Conversely, compact sets are bounded, since finitely many of the balls around $0$ with the radii $1, 2, 3, \dots$ cover them, and they are closed.

[^project]: ![project]
  Each line through the top point that is not horizontal meets the circle in one more point, and it meets the horizontal line in one point. Far away on the line means near the top.

:::atom geo.inversion.stereographic | The plane becomes a sphere
Let $N = (0, 0, 1)$ be the north pole of the unit sphere. The line from $N$ through another point $(x, y, t)$ of the sphere meets the plane of the equator in $\frac{1}{1 - t} (x, y)$. Conversely the point $z$ of the plane belongs to the point of the sphere with the coordinates
$$\frac{1}{1 + |z|^2} \left( 2 z_1, \; 2 z_2, \; |z|^2 - 1 \right),$$
and its distance from $N$ is $\frac{2}{\sqrt{1 + |z|^2}}$.
:::

Both maps are given by continuous formulas, so the sphere without $N$ is homeomorphic to the plane. If a point of the plane has the distance $1000$ from the middle, the point of the sphere that belongs to it lies about $0.002$ from the pole.

:::pause
In the tool at the beginning the second solution goes over the top. Which formula shows this without a picture? Put $u = \frac1x$ in the equation.
+++
Divide $\varepsilon x^2 - x + 1 = 0$ by $x^2$. This gives $u^2 - u + \varepsilon = 0$. For $\varepsilon = 0$ the solutions are $u = 1$ and $u = 0$. No number $x$ has $\frac1x = 0$, so the second is the missing one. We let $u = 0$ belong to $x = \infty$, and the new equation makes sense there too. For all $\varepsilon \le \frac14$ its second solution is
$$u = \frac{1 - \sqrt{1 - 4 \varepsilon}}2 = \frac{2 \varepsilon}{1 + \sqrt{1 - 4 \varepsilon}}.$$
It changes continuously with $\varepsilon$ and has the same sign as $\varepsilon$. For small $\varepsilon$ it is about $\varepsilon$, since the denominator is about $2$. So $u$ walks through $0$, and $x$ walks over the top.
:::

## Who goes there?

A sequence in $X$ converges to $\infty$ if it finally stays in each open set around $\infty$. This says: *every compact subset of $X$ contains only finitely many of its terms* (counted with their places). It is not enough that the sequence has no limit in $X$.

:::atom top.infinity.restless | Not true
"A sequence of natural numbers without a limit among the natural numbers converges to $\infty$." The sequence $0, 1, 0, 3, 0, 5, \dots$ returns to $0$ again and again. It converges neither to $0$ nor to $\infty$.
:::

And which functions can be continued to the new point? Let $f$ be a continuous real function on $X$, and let us give it the value $L$ at $\infty$. The result is continuous if and only if for each $\varepsilon > 0$ there is a compact set outside of which $|f - L| < \varepsilon$. On the line $\frac1{1 + x^2}$ can be continued by $0$. The function $\arctan x$ cannot, for it tends to different numbers on the two sides. For this function at least *two* points are needed, and two are enough: $\arctan$ itself makes the line an open interval from $-\frac{\pi}2$ to $\frac{\pi}2$, and one adds its two ends.

For the numbers $1, 2, 3, \dots$, each of them open by itself, the compact sets are the finite ones. So a sequence of real numbers $f(1), f(2), \dots$ can be continued to $\infty$ exactly if it converges, and its value there is its limit. *A convergent sequence is a continuous function on a compact space.*

:::recall guess
Near the new point means outside a large compact set. If you wrote "far away", this is right for the plane. In the open disc it means near the rim, and in both cases the compact sets say it.
:::

::drills to-infinity

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If one new point is to make a space compact and Hausdorff, there is no choice. The open sets around it are what remains outside the compact sets.
- If one begins with a Hausdorff space, the new space is always compact. It is a Hausdorff space exactly if every old point has a compact neighbourhood. The fractions fail.
- To find the new space, look for a compact Hausdorff space that loses one point. The line gives a circle, the plane a sphere.
- To show that a compact space and a Hausdorff space are the same, one continuous bijection from the first to the second is enough.
- A sequence tends to $\infty$ if it leaves every compact set for good. A continuous function on a space that is not compact can be continued to $\infty$ exactly if it has a limit there, the same from all sides.
:::

## Problems

:::write becomes proof | Four spaces and one new point
What becomes of the following spaces if one adds one point as above? Describe the first three as familiar figures, with proof.

(a) $[0, 1)$

(b) two separate lines

(c) the numbers $1, 2, 3, \dots$, each open by itself

(d) an open disc from which one inner point has been removed
+++ hint
Look each time for a compact Hausdorff space with a point $p$ such that the given space remains if one takes $p$ away.
+++ hint
In (d) begin with a sphere without *two* points, and glue these two together.
+++
(a) $[0, 1]$ is compact, and without $1$ it is $[0, 1)$. So one gets a closed interval.

(b) Take the two circles of radius $1$ around $(-1, 0)$ and $(1, 0)$. Together they form a closed and bounded set in the plane, so it is compact. Their only common point is $p = (0, 0)$. Without $p$ each circle is a line. One of these lines lies where $x < 0$ and the other where $x > 0$, so both are open in what is left. So one gets a figure eight.

(c) The set of the numbers $0$ and $1, \frac12, \frac13, \dots$ is closed and bounded. Without $0$ each point is open by itself. So one gets a sequence with its limit.

(d) An open disc is homeomorphic to a plane, by stretching along the radii, and so to a sphere without a point. Move the plane such that the missing point is $0$. It belongs to the south pole. So the space is a sphere without its two poles.

Now glue the two poles to one point $p$, and call a set of the new space open if the points of the sphere that belong to it form an open set. Then the map from the sphere to the new space is continuous, so the new space is compact. It is a Hausdorff space. For two points different from $p$ take small disjoint open discs on the sphere that contain no pole. For $p$ and another point let $U$ be the union of two small open caps, one around each pole, and let $V$ be an open disc around the other point that does not meet $U$. The set $U$ contains both poles, and $V$ contains none. So the points of the sphere that go to the image of $U$ are exactly those of $U$, and the same holds for $V$. Hence the two images are open, and they are disjoint. Without $p$ the open sets are those of the sphere without its poles. So one gets a sphere whose two poles are glued together. (Equally one may take a piece of a tube with its two boundary circles. If one draws each of them together to a point of its own, one gets the sphere, and the two points are the poles. Then one glues the poles together. In all, both boundary circles have become one single point. One may also first glue each point of one boundary circle to the point straight opposite on the other. This gives a ring-shaped surface with a seam, and then one draws the seam together to a point. Both ways glue the same points of the tube together, so they give the same space.)
:::

:::write memory proof | From memory
Let $X$ be a Hausdorff space in which every point has a compact neighbourhood. Prove that $X^*$, with the complements of compact sets as open sets around $\infty$, is a compact Hausdorff space. (You may take for granted that it is a topology.) Then prove that every compact Hausdorff space that becomes $X$ when a point is removed is homeomorphic to $X^*$.
+++ hint
For the second part compare the open sets around the two additional points.
+++
In a covering of $X^*$ by open sets one member contains $\infty$, and its complement $K$ is compact and lies in $X$. Finitely many members cover $K$. With the first one they cover $X^*$. So $X^*$ is compact.

Two points of $X$ have disjoint open sets around them in $X$, and these are open in $X^*$. If $x \in X$ has the compact neighbourhood $K$, let $U \subseteq K$ be open with $x \in U$. Then $U$ and $X^* \setminus K$ separate $x$ and $\infty$.

Let $Z$ be a compact Hausdorff space and $Z \setminus \lbrace p \rbrace = X$, with the same open sets. Let $h : X^* \to Z$ leave the points of $X$ fixed and send $\infty$ to $p$. If $V$ is open in $Z$ and does not contain $p$, its preimage is $V$, which is open in $X$. If it contains $p$, then $Z \setminus V$ is closed in a compact space, so it is a compact subset of $X$, and the preimage of $V$ is its complement in $X^*$. So $h$ is a continuous bijection from a compact space to a Hausdorff space, hence a homeomorphism.
:::

:::write polynomials proof | Polynomials on the sphere
Let $\mathbb C$ be the plane of the complex numbers, and let $\mathbb C^* = \mathbb C \cup \lbrace \infty \rbrace$ be the sphere that arises from it.

(a) Let $f$ be a continuous map from $\mathbb C$ to $\mathbb C$. Show that $f$, with $f(\infty) = \infty$, is a continuous map from $\mathbb C^*$ to itself if and only if the preimage of each bounded set is bounded.

(b) Show that every polynomial of degree $n \ge 1$ has this property, and that the map $z \mapsto e^z$ has not.

(c) Conclude that for a polynomial $f$ of degree $n \ge 1$ the values $f(z)$ form a closed subset of $\mathbb C$, and that $|f|$ has a smallest value.
+++ hint
For (b) write $f(z) = z^n \left( a_n + \frac{a_{n-1}}z + \dots + \frac{a_0}{z^n} \right)$.
+++ hint
For (c), where does a continuous map send a compact space?
+++
(a) At the points of $\mathbb C$ the map is continuous anyway. It is continuous at $\infty$ if for each compact $K$ in $\mathbb C$ there is a compact $L$ such that $f$ sends the points outside $L$ to points outside $K$. This says $f^{-1}(K) \subseteq L$. The compact sets are the closed bounded ones, and every bounded set lies in one of them. So the condition is that preimages of bounded sets are bounded.

(b) For large $|z|$ the bracket is as near to $a_n$ as one likes, so its absolute value is at least $\frac{|a_n|}2$. Hence $|f(z)| \ge \frac{|a_n|}2 |z|^n$, which is greater than any given bound if $|z|$ is large. The map $e^z$ sends all points $2 \pi i k$ to $1$, and these are not bounded.

(c) The image of $\mathbb C^*$ is compact, so it is closed in $\mathbb C^*$. It consists of $\infty$ and of the values $f(z)$. So these form the part of a closed set that lies in $\mathbb C$, and they are closed in $\mathbb C$. The distance of the points of a nonempty closed set in the plane from $0$ has a smallest value, for only the part inside some closed disc matters, and this part is compact. (That this smallest value is $0$ is the fundamental theorem of algebra. This needs another idea.)
:::
