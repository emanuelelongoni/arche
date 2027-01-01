---
id: dev.geo.circles.maps.everything-moved
title: Which maps keep all circles?
status: draft
commission: the reading "which-maps-sphere-these" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.maps.everything-moved/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.keeps.chain-of-coins, dev.geo.circles.four.three-marks]
---

Somebody has rearranged all the points of the plane and the point $\infty$. You are told only two things:

- the points of every circle and of every line form a circle or a line again,
- the points $0$, $1$ and $\infty$ are in their old places.

*Where is the point $2 + 3i$?*

It is in its old place, or it is at $2 - 3i$. There is no third possibility. And as soon as you know which of the two it is, you know the place of every other point.

:::write guess line | Write your guess
Nothing was said about distances, angles, or that points near each other stay near each other. How can so little be enough? What would you try to find first?
:::

::live geo-circles/own-moved

## A wrong list

Which maps keep circles? Shifts, turns, mirrors and stretchings do. One is tempted to say that these are all: a map that keeps circles is a *similarity*.

:::pause
Think of a map that is not a similarity and carries circles and lines to circles and lines. What does it do with $\infty$?
+++
$z \mapsto \frac1z$, for example. It is [an inversion followed by a mirror](/read/dev.geo.circles.keeps.chain-of-coins). It carries $\infty$ to $0$. *A similarity leaves $\infty$ in its place.*
:::

The wrong list tells us what is special about similarities: they leave $\infty$ where it is. And this thought is also the cure. *If a map moves $\infty$, we bring it home first.* [For every three different points there is a fractional linear map that carries them to $0$, $1$ and $\infty$.](/read/dev.geo.circles.four.three-marks) It keeps circles, too.

So let $f$ be any bijection that keeps circles and lines. Let $g$ be the fractional linear map that carries $f(0), f(1), f(\infty)$ to $0, 1, \infty$. Then $h = g \circ f$ keeps circles and lines, and it leaves $0$, $1$ and $\infty$ in their places. This is the riddle of the beginning.

::drills home

## Step one: lines

:::pause
$h$ leaves $\infty$ in its place. How can one tell a line from a circle, if one may only ask which points lie on it?
+++
A line contains $\infty$, and a circle does not. *So $h$ carries lines to lines and circles to circles.*
:::

This is a large step. [A bijection of the plane that carries lines to lines is affine](/read/dev.geo.affine.lines.where-did-it-go). Nothing about continuity has to be assumed there. As $h(0) = 0$, the map $h$ is linear, if one regards the plane as a real space of dimension $2$.

:::pause
Why is this surprising, if one looks at the numbers on one line only?
+++
A bijection of a line can mix its points as it likes. Only the many lines of the plane together force order. The real line goes to a line through $0$ and $1$, so to itself. The addition and the multiplication can be constructed with lines alone, so $h$ respects both on the real line, and [the only bijection of $\mathbb R$ that does this is the identity](/read/dev.geo.affine.lines.where-did-it-go).
:::

## Step two: one circle

Now $h$ is linear with $h(1) = 1$. So $h$ is known as soon as we know $w = h(i)$, and there $w$ could be any number that is not real. *We have not yet used that circles go to circles.*

:::pause
Use only the unit circle. Its image is a circle and contains $h(1), h(-1), h(i), h(-i)$. What is its centre? What follows for $w$?
+++
$h(-1) = -1$ and $h(-i) = -w$, because $h$ is linear. With each point $p$ the image contains $-p$. So its centre is $0$: the centre is at the same distance from $p$ and $-p$, for two different directions $1$ and $w$. As $1$ lies on it, the radius is $1$, and $|w| = 1$.
:::

The equation $|w| = 1$ alone leaves many numbers $w$. We test one more point.

:::pause
Which point of the unit circle do you try? Write $w = c + si$ with $c^2 + s^2 = 1$.
+++
$\frac{3 + 4i}5$, or $\frac{1 + i}{\sqrt2}$. The second one goes to $\frac{1 + w}{\sqrt2}$, and its absolute value must be $1$. So $|1 + w|^2 = 2$. This is $1 + 2c + 1 = 2$, so $c = 0$ and $w = \pm i$.
:::

So $h(x + yi) = x + yi$ or $h(x + yi) = x - yi$. *That is the answer to the riddle*, and to more:

:::atom geo.circles.circle-maps | All maps that keep circles
Let $f$ be a bijection of the plane with $\infty$ such that the image of every circle or line is a circle or a line. Then there is a fractional linear map $g$ with $f(z) = g(z)$ for all $z$, or with $f(z) = g(\bar z)$ for all $z$. These maps are exactly the products of inversions.
:::

::drills steps

## Products of inversions

The last sentence is still open. We know that a product of inversions keeps circles and lines. Conversely we have to write every such map as a product of inversions. We count mirrors in lines as inversions.

:::pause
A fractional linear map with $c \ne 0$ can be written as $\frac{az + b}{cz + d} = \frac ac + \frac{e}{z + d/c}$ with a number $e \ne 0$. From which simple maps is it made? How does one get each of them from inversions?
+++
For $c = 0$ the map is a multiplication and a shift. For $c \ne 0$ it is made from a shift, from $z \mapsto \frac1z$, from the multiplication by $e$, and from another shift.

- A shift is the product of the mirrors in two parallel lines.
- $\frac1z$ is the inversion in the unit circle and then the mirror in the real line.
- To multiply by $e = r(\cos\varphi + i\sin\varphi)$ is a stretching and a turn. The turn comes from two mirrors in lines through $0$ with the angle $\frac\varphi2$. The stretching by $r$ comes from the inversions in the circles around $0$ with the radii $1$ and $\sqrt r$.
:::

So everything comes from inversions, each time from an even number of them. If $z \mapsto \bar z$ stands before, it is one more. [An even number of inversions gives a fractional linear map, and an odd number gives one after the mirror.][^parity] [The picture shows $\frac1z$, which comes from two.][^net]

[^parity]: Every inversion, mirrors in lines included, has the form $z \mapsto g(\bar z)$ with a fractional linear $g$. If one does $z \mapsto g(z)$ first and then the mirror, one gets $\overline{g(z)} = g^*(\bar z)$, where $g^*$ has the conjugate coefficients. So in a product one can bring all mirrors to the front, and two of them cancel. An even number of inversions leaves none, and an odd number leaves one. No map is of both kinds: if $g(z) = g'(\bar z)$ for all $z$, then $\bar z$ would be a fractional linear map that fixes $0$, $1$ and $\infty$. So it would be the identity, but $\bar i \ne i$.

[^net]: ![net]
  A net of squares and its image under $\frac1z$. The two lines through $0$ are lines again. All others have become circles through $0$, and the right angles are still there.

::drills parity

## Three points and a side

:::pause
Suppose that two such maps agree in three different points. How much can they differ?
+++
Let $f$ and $f'$ agree in $p$, $q$ and $r$. Then $f^{-1} \circ f'$ leaves the three in their places. Bring them to $0$, $1$, $\infty$. By the riddle the map is the identity or the mirror in the real line. So besides the identity there is only one map of our kind that leaves $p$, $q$ and $r$ in their places. The inversion in the circle or line through the three is such a map. *So $f^{-1} \circ f'$ is the identity or this inversion.*
:::

So a map that keeps circles is known from its values at three different points and one more word: whether the plane has been turned over. One further point that does not lie on the circle or line through the three tells this.

Compare this with other maps. [An affine map is known from three points](/read/dev.geo.affine.determined.three-points) that do not lie on one line, and [a photo of a plane from four points](/read/dev.geo.infinity.frames.boat-in-the-painting) of which no three lie on one line. Here any three different points will do, but two maps are left.

:::write whole-proof proof | The answer to the riddle
Prove without looking back: a bijection $h$ of the plane with $\infty$ that carries circles and lines to circles and lines, and that leaves $0$, $1$ and $\infty$ in their places, is $z \mapsto z$ or $z \mapsto \bar z$. You may use that a bijection of the plane which carries lines to lines is affine.
+++ hint
What does a line contain that a circle does not? After this, one circle and two points on it are enough.
+++
Lines are the figures that contain $\infty$. As $h(\infty) = \infty$, lines go to lines and circles to circles. So $h$ is affine on the plane, and $h(0) = 0$, so it is linear over the real numbers. Let $w = h(i)$. Then $h(x + yi) = x + yw$, because $h(1) = 1$, and $w$ is not real, because $h$ is a bijection.

The image of the unit circle is a circle $K$. With every $p$ it contains $-p$, because $h(-z) = -h(z)$. So the centre of $K$ lies on the perpendicular bisector of $p$ and $-p$, for $p = 1$ and for $p = w$. These are two different lines through $0$. So the centre is $0$, and as $1$ lies on $K$, the radius is $1$. So $|w| = 1$ and $\bigl|\frac{1 + w}{\sqrt2}\bigr| = 1$. The second equation says $2 + 2\operatorname{Re}w = 2$. So $\operatorname{Re}w = 0$ and $w = \pm i$.
:::

:::recall guess
First find out what the point $\infty$ is good for: it tells lines from circles. A bijection of the plane that carries lines to lines is already affine, and if $0$ and $1$ stay in their places, one circle leaves only two possibilities. This was your guess:
:::

Among all these maps there are some that keep more. The maps $\frac{az + b}{cz + d}$ with real numbers and $ad - bc = 1$, alone or after the mirror $z \mapsto -\bar z$, carry the upper half-plane to itself and [keep the distances of another geometry](/atom/geo.hyperbolic.half-plane). And some of them are [turns of a globe](/read/dev.geo.circles.globe.home-in-four).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a list seems complete, look for what all its members have in common. Then ask for a map that does not have it.
- Bring a general map to a special position with a map that you know. Then prove the claim only there.
- A strong theorem does the main work, and one circle does the rest. Ask what is still free after each step.
- "Bijection that keeps circles" says nothing about continuity, and still it follows.
:::

## Problems

:::write find-it proof | Find the map
A bijection of the plane with $\infty$ carries circles and lines to circles and lines. It carries $0$ to $1$, $1$ to $\infty$, $\infty$ to $-1$, and $i$ to $-i$.

(a) Find it.

(b) Is there another such map with the first three conditions? Where does it carry $i$?
+++ hint
First find the fractional linear map with the first three conditions.
+++
(a) A fractional linear map with the pole $1$, the value $-1$ at $\infty$ and the value $1$ at $0$ is $g(z) = \frac{1 + z}{1 - z}$. Then $g(i) = \frac{1 + i}{1 - i} = i$. So this is not the one. The other possibility is $z \mapsto g(\bar z) = \frac{1 + \bar z}{1 - \bar z}$. It has the same values at $0$, $1$, $\infty$, because they lie on the real line, and $i$ goes to $g(-i) = -i$. So it is $\frac{1 + \bar z}{1 - \bar z}$.

(b) Yes, $g$ itself, and it leaves $i$ in its place. These are the only two.
:::

:::write opposite proof | Opposite points
Let $a(z) = -\frac1{\bar z}$ with $a(0) = \infty$ and $a(\infty) = 0$.

(a) Show that $a$ keeps circles and lines but is not an inversion.

(b) How many inversions does one need at least to make $a$?
+++ hint
(a) Which points does an inversion leave in their places? (b) Odd or even?
+++
(a) $a$ is the inversion in the unit circle, followed by $z \mapsto -z$, which is a half-turn. So it keeps circles and lines. A fixed point would satisfy $z\bar z = -1$, which is impossible, and $0$ and $\infty$ are exchanged. So $a$ has no fixed point. An inversion fixes every point of its circle or line.

(b) Three. The half-turn is the product of the mirrors in the two axes, so three are enough. One is not enough by (a). And two are not possible: a product of two inversions is a fractional linear map $\frac{pz + q}{rz + s}$, and such a map has a fixed point, because $rz^2 + (s - p)z - q = 0$ has a solution or $r = 0$ and $\infty$ is fixed.
:::

:::write only-circles proof | If only circles are kept
A bijection $f$ of the plane (without $\infty$) carries every circle to a circle. Nothing is said about lines. Show that $f$ is a similarity.
+++ hint
Three different points lie on one line exactly if no circle goes through them. You need the same for $f^{-1}$, but only in one direction.
+++
Let $p, q, r$ be three different points that do not lie on one line. Then there is a circle through them, its image is a circle through $f(p), f(q), f(r)$, and so these do not lie on one line. In other words: if $f(p), f(q), f(r)$ lie on one line, then so do $p, q, r$. So the map $f^{-1}$ carries points on one line to points on one line.

So for a line $\ell$ the points $f^{-1}(\ell)$ lie on one line $\ell'$. We show that they are all of $\ell'$. Suppose that a point $x \in \ell'$ has $f(x) \notin \ell$. Then every point $y$ of the plane lies on $\ell'$ after going back: a point $y'$ that lies neither on $\ell$ nor on the parallel to $\ell$ through $f(x)$ is on a line through $f(x)$ that meets $\ell$ in a point other than $f(x)$. Two of its points go back to $\ell'$, and they are different. So $y'$ goes back to $\ell'$. A point of the parallel lies on a line through two points of which we know this already. So $f^{-1}$ would carry the whole plane into $\ell'$, and it is a bijection. This is impossible.

So $f^{-1}$ carries lines to lines, and it is affine, and so is $f$. After a similarity we may assume $f(0) = 0$ and $f(1) = 1$. Then $f$ is linear, and step two shows that $f$ is $z$ or $\bar z$.
:::
