---
id: dev.top.loops.sphere.touch-everything
title: Does a loop remember anything on a sphere?
status: draft
commission: the reading "why-sphere-forgets" of the inquiry "loops-first" in docs/proposals/levels
mathematics: dev.top.loops.sphere.touch-everything/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Put a rubber band around an orange, and it slips off. For a proof, choose a point of the orange that the band does not touch, and look from there. What remains of the skin is spread out before you like a plane. In a plane one can pull the band straight to a point.

But is there always such a point? There is [a path that passes through every point of a square](/read/dev.top.compact.peano-curve.yes-and-no). Such a path is called a *space-filling curve*. It begins in one corner and ends in another. Now glue the whole border of the square to one point. *The square becomes a sphere*, and the path becomes [a loop that touches everything][^everything].

[^everything]: ![everything]
  An early stage of such a path. In the limit no point of the square is free. Why does the square become a sphere? Take the square of all $x$ with $\|x\|_\infty \le 1$, where $\|x\|_\infty$ is the larger one of $|x_1|$ and $|x_2|$. Send $x \ne 0$ to $x \, \|x\|_\infty / |x|$, and $0$ to $0$. This is a continuous bijection from the compact square to the closed disc, so it is a homeomorphism, and it carries the border to the rim. And [a disc whose rim is glued to one point is a sphere](/read/dev.top.limits.pushout.factor.two-climbers).

:::write guess line | From where will you look now?
Can this loop also be pulled to a point? What would you try?
:::

## One free point is enough

Let $S^2$ be the surface of a ball with radius $1$ and centre $0$. Take away one point $q$. The rest is homeomorphic to the plane: [look from $q$ through the ball][^look] to a plane behind it. This is the *stereographic projection*. In the plane any two paths with the same ends are homotopic with fixed ends, by the averages $(1 - t) \alpha(s) + t \beta(s)$. So we know:

**In the sphere without one point, any two paths with the same ends are homotopic.**

[^look]: ![projection]
  Each point $p$ of the sphere other than $q$ is seen from $q$ at one point $p'$ of the plane. Turn the sphere so that $q$ is the north pole $(0, 1)$, and write the points as $(x, z)$ with $x \in \mathbb R^2$. On the plane $z = -1$ one sees $(x, z)$ at $y = \frac{2x}{1 - z}$. The way back is $y \mapsto \bigl(\frac{4y}{|y|^2 + 4}, \frac{|y|^2 - 4}{|y|^2 + 4}\bigr)$. Both maps are continuous. The same formulas hold for $x$ and $y$ in $\mathbb R^n$.

For a loop that misses a point $q$ this is all that we need. The trouble is with the word "choose" in the beginning. For a loop that touches everything there is nothing to choose.

:::pause
The loop as a whole touches every point. What can you say about a short piece of it?
+++
A short piece stays near its beginning. So it does not reach the point opposite to its beginning. *For each piece there is a point from which one can look, its own.*
:::

## First make the loop thin

A loop $\alpha$ on the sphere is uniformly continuous. So one can cut it into finitely many pieces such that no piece moves farther than $1$ from its beginning. The opposite point has the distance $2$. Let $p$ be the beginning of a piece and $p'$ its end. The piece misses the point $-p$. [The short arc][^arc] of the great circle from $p$ to $p'$ misses it too. If $p = p'$, take in its place the path that stays at $p$. Both have the same ends. So in the sphere without $-p$ the piece is homotopic to the arc.

[^arc]: ![thin]
  A loop in five pieces, and the arcs that take their place.

Do this with every piece. *The loop is homotopic to one that consists of finitely many arcs of great circles.*

::live top-loops/arcs

Finitely many arcs do not cover the sphere. Each arc lies in a plane through the centre. Finitely many planes through $0$ do not contain all of space. For example, a plane through $0$ that is given by $c_0 x + c_1 y + c_2 z = 0$ contains the vector $(1, t, t^2)$ for at most two values of $t$, for these are roots of a polynomial. So some vector $(1, t, t^2)$ lies in none of the planes, and its direction is a free point $q$. Now look from $q$.

In higher dimensions the same steps lead to the goal. There the vectors $(1, t, t^2, \dots, t^n)$ show that finitely many hyperplanes through $0$ do not contain all of $\mathbb R^{n + 1}$, for each contains at most $n$ of them. And any two points of the sphere are joined by a path: look from a third point $q$, and go straight in the picture.

:::atom top.loops.sphere | No loop is caught on a sphere
For $n \ge 2$ the sphere $S^n$, the set of all $x$ in $\mathbb R^{n + 1}$ with $|x| = 1$, is *simply connected*: any two points are joined by a path, and every loop can be pulled to its base point.
:::

A loop that can be pulled to its base point is also called *null-homotopic*.

:::pause
Where does the proof fail for the circle? Go through the steps.
+++
On the circle without one point any two paths with the same ends are homotopic. A loop can be cut into short pieces, and each can be replaced by a short arc. All this works. *Only the last step fails*: a few arcs can cover the whole circle. Its plane is all that there is.
:::

:::recall guess
It can. First one changes the loop, piece by piece, into finitely many arcs. For each piece one looks from a point of its own. Then there is a free point for the whole loop.
:::

::drills steps-of-the-proof

## The plane is not like space

The line and the plane are not homeomorphic: take one point out of each. The line falls apart, and the plane does not. For the plane and space this does not help, for both stay in one piece. *But now we have loops.*

Take a point out of the plane. A loop around the missing point is caught, for otherwise [its number of turns](/read/dev.top.loops.degree-homotopy.four-bearings) would become $0$. Take a point out of space. [Pull everything to a sphere](/read/dev.top.turns.moebius-rim.which-strip) around the missing point. On the sphere every loop can be pulled to a point. So in space without a point no loop is caught.

:::atom top.loops.plane-and-space | Two and three
For $n \ge 3$ there is no homeomorphism between the plane and $\mathbb R^n$.
:::

:::note
*Another proof* comes from [two opposite places on the earth](/read/dev.top.loops.borsuk-ulam.equally-warm). It shows more: every *continuous* map from a nonempty open piece of space to the plane sends two different points to the same point, however small the piece is.
:::

## What stops a walker, and what catches a loop?

Take more than a point out of space.

- *A plane* stops a walker. Whoever is above cannot come below.
- *A line* does not stop a walker, who goes around it. But a loop around the line is caught.
- *A point* stops nobody and catches no loop.

:::pause
What must one take out of a space with four dimensions, to stop a walker, and what to catch a loop?
+++
A walker is stopped by a whole linear subspace of three dimensions, and a loop is caught by a whole plane. A line catches nothing any more. In the directions at right angles to the line there are three dimensions, and there only one point is missing.
:::

Take out a linear subspace $U$. Only the directions at right angles to it matter. In these directions a single point is missing. [Everything can be pulled][^orth] to a sphere around it in these directions. For $x = u + v$ with $u$ in $U$ and $v \ne 0$ at right angles to $U$, go straight from $x$ to $v / |v|$. On the way the part at right angles is always a positive multiple of $v$, so one never meets $U$.

[^orth]: ![holes]
  Space without a plane, without a line, and without a point. What is left can be pulled to two points, to a circle, and to a sphere.

:::atom top.turns.take-out | What is missing
Take a linear subspace of dimension $k$ out of $\mathbb R^n$, with $k < n$.

(a) If $k = n - 1$, the rest is not connected.

(b) If $k = n - 2$, any two points of the rest are joined by a path, and its group is that of the whole numbers.

(c) If $k \le n - 3$, the rest is simply connected.
:::

It is tempting to say: "So in four dimensions one cannot tie a loop of string to a ring." This may be a good guess. But it is about knots, where the string must not pass through itself, and the theorem says nothing about it.

::drills taken-out

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On a sphere of dimension two or more every loop can be pulled to a point.
- If a loop misses a point, one sees this from there. A loop that touches everything is first replaced by finitely many arcs, piece by piece. Each piece misses a point of its own.
- On the circle only the last step fails, for finitely many arcs can cover it.
- The plane without a point catches a loop, and space without a point does not. So they are not homeomorphic.
- Take out a linear subspace. If its dimension is smaller by one than that of the space, it stops a walker. If it is smaller by two, it catches a loop. If it is smaller by three or more, the rest is simply connected.
:::

## Problems

:::write flies proof | A string does not catch on flies
Finitely many flies sit still in space. Let $F$ be the finite set of their places and $U = \mathbb R^3 \setminus F$.

(a) Show that every loop in $U$ is homotopic in $U$ to one that consists of finitely many segments.

(b) Let $u_0, u_1, \dots, u_N = u_0$ be the corners of such a loop. Show that there is a point $q$ such that no fly sits in one of the triangles with the corners $q$, $u_{k - 1}$, $u_k$.

(c) Conclude that $U$ is simply connected. Where does the argument fail in the plane?
+++ hint
For (a): how near does the loop come to a fly?
+++ hint
For (b): if a fly $f$ sits in the triangle of $q$, $u$ and $v$, then $q$ lies in the plane through $f$, $u$ and $v$, or on a line, if they lie on one.
+++
(a) Without flies let $\delta = 1$. Otherwise let $\delta > 0$ be the least distance of a point of the loop $\alpha$ from a fly. It exists because the loop is compact. Cut $\alpha$ into pieces so short that any two points of a piece have a distance less than $\delta$. Let $P$ run along the segments from the beginning to the end of each piece. At each time $s$ both ends of the segment lie in the ball with radius $\delta$ around $\alpha(s)$. A ball contains with two points the segment between them. So $P(s)$ and the segment from $\alpha(s)$ to $P(s)$ lie in this ball, and there is no fly in it. So $(1 - t) \alpha(s) + t P(s)$ is a homotopy in $U$ with fixed ends.

(b) Let $f$ sit in the triangle with the corners $q$, $u$, $v$. It is not on the segment from $u$ to $v$, for this belongs to the loop. So $f$ lies on a segment from $q$ to a point $y$ between $u$ and $v$, and $f \ne y$. Then $q$ is on the line through $f$ and $y$. This line lies in the plane through $f$, $u$ and $v$, or, if these lie on a line, in this line. There are finitely many flies and finitely many segments. Put each of the lines into a plane. Then $q$ only has to avoid finitely many planes. They need not pass through $0$, so take the points $(t, t^2, t^3)$. On a plane $c_1 x + c_2 y + c_3 z = d$ lie at most three of them, for these $t$ are roots of a polynomial that is not zero and has degree at most $3$. So some point $(t, t^2, t^3)$ lies on none of the planes.

(c) Take $q$ as in (b). The map $(1 - t) P(s) + t q$ stays in $U$ and deforms $P$ into standing still at $q$. The beginning moves on the way. So [the class of $P$ is conjugate](/read/dev.top.loops.group.forget-the-timetable) to a neutral element, up to a change of the base point, and it is neutral itself. Any two points $u$ and $v$ of $U$ are joined by a path: choose $q$ outside the finitely many lines through $u$ or $v$ and a fly, and go from $u$ to $q$ and on to $v$.

In the plane a single plane is already everything. So in (b) there may be no point $q$. And indeed one fly in the plane catches a loop.
:::

:::write memory proof | From memory
Prove that every loop on the surface $S^2$ of a ball can be pulled to its base point. You may use uniform continuity, and that the sphere without one point is homeomorphic to the plane.
+++ hint
First replace the loop by finitely many arcs of great circles.
+++
*The sphere without $q$.* It is homeomorphic to the plane, and there $(1 - t) \alpha(s) + t \beta(s)$ is a homotopy with fixed ends between any two paths with the same ends.

*Arcs.* Let $\alpha$ be a loop. Cut $[0, 1]$ into finitely many stretches such that $|\alpha(s) - \alpha(s')| < 1$ within each. Let $p$ be the point at the beginning of a stretch and $p'$ the one at its end. All points of the piece have a distance less than $1$ from $p$, so it misses $-p$, whose distance is $2$. The short arc of the great circle from $p$ to $p'$, or the constant path if $p = p'$, misses $-p$ too. So both are homotopic with fixed ends. By the laws for products, $\alpha$ is homotopic to the loop $\beta$ made of all these arcs.

*A free point.* Each arc lies in a plane through $0$. A plane $c_0 x + c_1 y + c_2 z = 0$ contains $(1, t, t^2)$ for at most two values of $t$. So for some $t$ this vector lies in none of the finitely many planes. Its direction $q$ is a point of the sphere that $\beta$ misses.

In the sphere without $q$ the loop $\beta$ is homotopic to the constant loop. So this holds for $\alpha$.
:::

:::write suspended proof | Two open sets
Let a space $X$ be the union of two open sets $U$ and $V$. Let $U$ and $V$ be simply connected, and let any two points of $U \cap V$ be joined by a path in $U \cap V$, which is not empty. Show that $X$ is simply connected. Then show again that the sphere is simply connected. Why does the argument not apply to the circle?
+++ hint
Cut a loop at a point $b$ of $U \cap V$ into pieces, each in $U$ or in $V$. At each cut go to $b$ and back.
+++
Let $b \in U \cap V$, and let $\alpha$ be a loop at $b$. The sets $\alpha^{-1}(U)$ and $\alpha^{-1}(V)$ are open and cover $[0, 1]$. If one of the two is all of $[0, 1]$, take one stretch. Otherwise the two complements are compact, not empty and disjoint, so they have a positive distance. A stretch that is shorter than this distance does not meet both, so it lies in one of the two sets. So there are finitely many times $0 = s_0 < s_1 < \dots < s_N = 1$ such that $\alpha$ sends each stretch between neighbours into $U$ or into $V$. If two neighbouring stretches go into the same set, leave out the time between them. Then at every remaining time $s_k$ the point $\alpha(s_k)$ lies in $U \cap V$, also for $k = 0$ and $k = N$, where it is $b$. Choose a path $\gamma_k$ in $U \cap V$ from $\alpha(s_k)$ to $b$, for $0 < k < N$, and let $\gamma_0$ and $\gamma_N$ be constant. Let $\alpha_k$ be the piece of $\alpha$ from $s_{k - 1}$ to $s_k$. Then $\alpha$ is homotopic to the product of the loops $\overline{\gamma_{k - 1}} \cdot \alpha_k \cdot \gamma_k$, for each way out is followed by the way back. Each of these loops at $b$ lies in $U$ or in $V$, so it can be pulled to $b$. Hence so can $\alpha$. Any two points of $X$ are joined by a path through $b$.

For the sphere let $U$ and $V$ be the sphere without the north pole and without the south pole. Both are homeomorphic to the plane. Their intersection is the sphere without both poles, and any two of its points are joined by a path there.

If one takes one point out of the circle, and another one for the second set, both sets are simply connected. But their intersection consists of two separate arcs.
:::
