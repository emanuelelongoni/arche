---
id: dev.geo.triangle.centres.seventy-thousand-points
title: Which points belong to a triangle?
status: draft
commission: the reading "which-points-belong-triangle" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.centres.seventy-thousand-points/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.line.three-coins, dev.geo.affine.determined.three-points]
---

A triangle has a centroid, a circumcentre and an orthocentre. It does not stop there. Clark Kimberling has collected points of this kind since the 1990s, each with a number and a rule. In November 2026 there were more than [seventy thousand][^list].

[^list]: The *Encyclopedia of Triangle Centers*, on the web. Some of the listed points do not exist in every triangle.

In an equilateral triangle centroid, circumcentre and orthocentre are one and the same point. We shall see that this holds for every rule of this kind that gives a point there. And every triangle is an equilateral one that has been stretched.

*So why are they not always the same?*

:::write guess line | Write your guess
Centroid and circumcentre agree in an equilateral triangle. Stretch the plane until it has become your triangle. Must they still agree?
:::

## A proof that proves too much

Here is the argument in full. In an equilateral triangle the centroid and the circumcentre are equal. For each other triangle there is a bijective affine map that [carries an equilateral triangle to it](/read/dev.geo.affine.determined.three-points). This map carries the centroid to the centroid and the circumcentre to the circumcentre. So the two points are equal in every triangle.

:::pause
Try it with the triangle $(0, 0)$, $(4, 0)$, $(0, 3)$. Where are the two points? Where in the argument is the mistake?
+++
The centroid is $(\frac43, 1)$. The circumcentre is $(2, \frac32)$, which has the distance $\frac52$ from all three corners. They are different. (The squares of the distances of $(\frac43, 1)$ from the corners are $\frac{25}9$, $\frac{73}9$ and $\frac{52}9$.)

The map exists, and it carries the centroid to the centroid, because affine maps keep averages. But the circumcentre is described by *equal distances*, and after a stretching these need not be equal. It carries the circumcircle to an ellipse through the corners, and the circumcentre to the centre of this ellipse.
:::

::live geo-triangle/own-stretch

The common centre of the equilateral triangle has been carried to a point with a clear meaning, the centroid. But in general it is no longer the centre of the circle through the corners. *A map carries a point to a point. Whether it also carries the description along depends on what the description is made of.*

## What is a centre?

If we want to understand why there are so many centres, we must say what one is. It is not a point, for a single point of a single triangle is nothing special. *It is a rule* that gives a point for each triangle. What do we expect from the rule?

:::pause
The excentre opposite $A$ is the centre of the circle that touches the side $BC$ from outside and the two other side lines. Is it a point that belongs to the triangle? Name two properties that the centroid, the circumcentre and the orthocentre have, and check whether this one has them.
+++
One has to say which corner is $A$. If one gives the name $A$ to another corner, one gets another point. The three centres do not ask for names. But if the triangle is moved, enlarged or reflected, the excentre goes along with it, as the three centres do.
:::

So we demand two things. A triangle is given as a *set* $T$ of three points that are not on one line, without names. And the rule must go along with every *similarity*, that is, with every map $f$ of the plane that multiplies all distances by one number $k > 0$.

:::atom geo.shapes.centre | A centre
A **centre** is a rule $Z$ that gives a point $Z(T)$ of the plane to each triangle $T$, such that $Z(f(T)) = f(Z(T))$ for all triangles $T$ and all similarities $f$.

It is an **affine centre** if this holds for all bijective affine maps $f$.
:::

*First move and then look for the centre, or first look for it and then move: the result is the same.*

## A point that must not move

Now a small idea with a large effect. Let $f$ be a similarity that carries the triangle $T$ to itself. Then $f(T) = T$, and the condition says

$$Z(T) = Z(f(T)) = f(Z(T)) .$$

So $Z(T)$ is a point that $f$ leaves in its place. This is true for *each* centre, also for those that nobody has thought of yet.

:::pause
What does this say about an equilateral triangle? And about one with exactly two equal sides?
+++
An equilateral triangle is carried to itself by the turn by $120^\circ$ about its centroid. This turn leaves only one point in its place. So each centre is there. A triangle with $|AB| = |AC|$ is carried to itself by the reflection that exchanges $B$ and $C$. It leaves the points of the axis in their places, and no others, for every other point goes to the other side. So each centre is on the axis.
:::

:::atom geo.shapes.centre-symmetry | What symmetry says about centres
Let $Z$ be a centre. If $T$ is equilateral, $Z(T)$ is the centroid. If $T$ has two equal sides, $Z(T)$ is on the axis between them.
:::

This says something about every rule in the long list that goes along with the similarities and gives a point to the equilateral triangle. There the point is the centroid. (It does not matter if the rule gives no point to some other triangles.) We did not have to know a single one of these rules. *Where the triangle has no choice, the point has none either.*

::drills fixed-points

## No symmetry, no answer

What about a triangle with three different sides? A similarity that carries it to itself keeps its perimeter, so $k = 1$. Then it keeps all lengths, so each side goes to itself, and each corner, too. It is the identity. The condition says only that $Z(T)$ stays where it is under the identity.

This is not yet an answer. Perhaps something else forbids most of the points.

:::pause
Let $T$ have three different sides, and let $p$ be *any* point of the plane, perhaps a kilometre away. Can you make a centre with $Z(T) = p$? You have to say what $Z$ does with all other triangles.
+++
For the triangles that are similar to $T$ there is no choice left: $Z(f(T)) = f(p)$. Is this a rule? If $f(T) = f'(T)$, then $f^{-1}f'$ carries $T$ to itself, so it is the identity, and $f = f'$. *So there is no contradiction.* For all triangles that are not similar to $T$ take the centroid. If one applies a similarity to a triangle of the one sort, one stays in this sort, and the condition holds in both.
:::

:::atom geo.shapes.centre-symmetry | Any point will do
Let $T$ be a triangle with three different sides, and let $p$ be any point of the plane. There is a centre $Z$ with $Z(T) = p$.
:::

So for a crooked triangle the word "centre" forbids nothing. [The three cases][^three] look like this: one point, one line, the whole plane.

[^three]: ![three]
  Where a centre can be, in an equilateral triangle, in one with exactly two equal sides, and in one with three different sides.

So there is room for very many rules, and this is not because the triangle has so many secrets. *A triangle in general has no symmetry that could forbid them.* What makes a centre worth a name is something else: that two different rules give the same point, or that several centres are on one line.

(For a triangle with exactly two equal sides all points of the axis occur. The same construction works, because the only similarities to be considered are the identity and the reflection, and both leave the points of the axis in their places.)

## If one demands more

The argument at the beginning was not worthless. It is correct for rules that go along with *every* bijective affine map. Then the plane is so mobile that each triangle has symmetries.

:::pause
Let $T = \{A, B, C\}$ be any triangle. Which affine maps carry it to itself? Write the point $Z(T)$ with weights, $uA + vB + wC$ with $u + v + w = 1$. What follows if $Z$ is an affine centre?
+++
An affine map can carry the three corners to any three points that are not on one line. So each of the six ways to exchange the corners (one of them leaves all in place) belongs to exactly one affine map. These six are all, because a map that carries $T$ to itself must exchange its corners in one of these ways. Take the one that exchanges $A$ and $B$ and leaves $C$. It carries $uA + vB + wC$ to $uB + vA + wC$. The point must not move, and the weights of a point are unique. So $u = v$. In the same way $v = w$. So all are $\frac13$.
:::

:::atom geo.shapes.centre-symmetry | Only one is left
The centroid is an affine centre, and it is the only one.
:::

*A further map that a rule must respect can only forbid rules. It never allows a new one.* With the similarities every point is possible for a triangle with three different sides. If a rule must go along with all affine bijections, only the centroid is left.

This also tells us something about proofs. If a whole statement speaks only of averages, of lines, and of ratios of lengths on one line, affine bijections carry it along. Then it is enough to prove it for the equilateral triangle. With right angles, or with lengths in different directions, one must look more closely: the construction and the claim must both survive the map, though the single lengths may change. That the centroid is equally far from the corners is true in the equilateral triangle and not in all.

::drills which-rules

:::write whole-proof proof | One centre, from memory
Let $Z$ be a rule that gives a point to each triangle, without asking for names of the corners, and that goes along with every bijective affine map. Show without looking back that $Z(T)$ is the centroid of $T$.
+++ hint
Which affine maps carry $T$ to itself?
+++
Let $T = \{A, B, C\}$ and $Z(T) = uA + vB + wC$ with $u + v + w = 1$. There is a bijective affine map $f$ with $f(A) = B$, $f(B) = A$, $f(C) = C$. So $f(T) = T$, and $f(Z(T)) = Z(f(T)) = Z(T)$. Affine maps keep averages, so $f(Z(T)) = uB + vA + wC$. The weights of a point with respect to three points that are not on one line are unique. So $u = v$. With the map that exchanges $B$ and $C$ one gets $v = w$. So $u = v = w = \frac13$.
:::

:::recall guess
They can separate. The stretching keeps averages, but it need not keep equal distances. This was your guess about the stretched triangle:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Before you carry a property over by a map, ask what the property is made of, and whether the map keeps this.
- A point that belongs to a figure is a rule for all figures of the kind, and the rule goes along with the maps that one allows.
- A symmetry of the figure leaves such a point in its place. So the symmetries say where it can be, without any calculation.
- Let the allowed maps be such that one can undo them and do one after another. If only the identity among them carries a figure to itself, one can choose any point for it and carry the choice to all its images. For a rule on all figures one also needs a choice for the others, and there the point must stay in its place under every symmetry of its figure.
:::

## Problems

:::write three-candidates proof | Are these centres?
Three rules for a triangle $T$:

- the corner at the largest angle;
- the middle of the longest side;
- the foot of the altitude from the corner with the largest angle.

(a) Which of them give a centre for triangles with three different sides, if one asks the condition only for these?

(b) Show that none of the three can be continued to a centre for all triangles in such a way that it is still described by the same words.

(c) Show that a rule that is a centre for the triangles with three different sides can always be continued to a centre for all triangles.
+++ hint
For (b) look at an equilateral triangle, or at one with two longest sides. For (c) you may choose.
+++
(a) All three. In a triangle with three different sides the angles are different, and there is exactly one longest side. No names are needed, and similarities keep the order of the lengths and of the angles, middles and right angles.

(b) In an equilateral triangle each centre is the centroid. This is no corner, it is not the middle of a side, and it is not the foot of an altitude, since all of these are on the boundary and the centroid is inside. So whatever choice one makes among several longest sides or largest angles, the rule is no centre.

(c) For the triangles with at least two equal sides take the centroid. A similarity carries a triangle with three different sides to one with three different sides, and the others to others. So the condition holds in both sorts. *The definition does not demand that the centre moves a little if the triangle changes a little.* If one demands this, too, the answer is different. Take the corner at the largest angle, and the triangles $A = (0, 0)$, $B = (1, 0)$, $C = (\frac12 + h, \frac{\sqrt3}2)$. For small $h > 0$ the longest side is $AC$, and the rule gives $B$. For small $h < 0$ it is $BC$, and the rule gives $A$. As $h$ goes to $0$, the triangle becomes equilateral, and the points from the two sides do not come near to a common one.
:::

:::write four-corners proof | Four points without names
A convex quadrilateral is given by the set of its four corners. An affine rule gives one point to each such set of four corners and goes along with every bijective affine map.

(a) Show that for a parallelogram each affine rule gives the common point of the diagonals.

(b) Give two affine rules that are different for some quadrilateral.
+++ hint
For (a) look for a map with exactly one fixed point that carries the parallelogram to itself.
+++
(a) Let $m$ be the common point of the diagonals. The half turn about $m$ exchanges the ends of each diagonal, so it carries the set of the corners to itself. It is affine, and $m$ is its only fixed point. So the point of the rule is $m$.

(b) The average of the four corners is an affine rule. The common point of the two diagonals is another one: the diagonals are the two segments between corners that meet in their inside, and affine bijections keep this. For the corners $(0, 0)$, $(3, 0)$, $(0, 3)$, $(3, 1)$ the average is $(\frac32, 1)$. The diagonals go from $(0, 0)$ to $(3, 1)$ and from $(3, 0)$ to $(0, 3)$, and they meet in $(\frac94, \frac34)$. The points are different. *Not all quadrilaterals are images of one another under affine maps*, and so the rules are not tied down as for triangles.
:::
