---
id: dev.geo.infinity.duality.off-the-paper
title: What if points and equations change places?
status: draft
commission: the reading "what-if-points-and-equations" of the inquiry "projective" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.infinity.duality.off-the-paper/checks/
mathematics: dev.geo.infinity.duality.off-the-paper/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

You have a sheet of paper, a pencil and a ruler without marks. You can join two points, and you can see where two lines meet. Here are two tasks.

*The point off the paper.* Two lines $l$ and $m$ [meet somewhere beside the sheet][^off]. A point $X$ is given on the sheet. Draw the line from $X$ to the point where $l$ and $m$ meet. You may not leave the sheet.

[^off]: ![off]
  The first task. The lines $l$ and $m$ meet on the right, outside of the sheet.

*The short ruler.* Two points $L$ and $M$ lie so far apart that your ruler does not reach from one to the other. A line $x$ is given. [Find the point][^short] where $x$ meets the line through $L$ and $M$. You may not draw this line.

[^short]: ![short]
  The second task. The line through $L$ and $M$ cannot be drawn.

:::write guess line
Do the two tasks have something to do with each other? Guess in one line.
:::

We shall solve one of them. Then the other will be solved, too, without a new idea.

## Two words change places

Work in [a projective plane](/read/dev.geo.infinity.height.two-rails) over a field $K$, so that any two lines meet. Compare:

- Through two different points there is exactly one line.
- Two different lines have exactly one common point.

The second sentence is the first one, with "point" and "line" exchanged. Is this an accident? Look at the coordinates. A point is $[x : y : z]$, with three numbers that are not all $0$, up to a common factor. A line has an equation

$$ax + by + cz = 0 ,$$

and it is determined by the three numbers $a, b, c$, which are not all $0$, up to a common factor. So one may write *the line* $[a : b : c]$. The point lies on the line if $ax + by + cz = 0$. In this condition nobody can see which three numbers belong to the point, and which to the line.

:::pause
Which line goes through the points $[1 : 0 : 2]$ and $[0 : 1 : 3]$? And where do the lines $x + 2z = 0$ and $y + 3z = 0$ meet?
+++
The line has to satisfy $a + 2c = 0$ and $b + 3c = 0$. So it is $[2 : 3 : -1]$, that is, $2x + 3y - z = 0$.

For the second question one has to solve $x + 2z = 0$ and $y + 3z = 0$. These are the same two equations with other letters. The point is $[2 : 3 : -1]$. *One calculation answers two questions.*
:::

::drills calculate

::live geo-infinity/two-sheets

## The plane of lines

What are the three numbers $a, b, c$? The left side of the equation is a linear function on $W = K^3$. So it is a vector of [the dual space][^dual] $W^*$, and since only its multiples by numbers different from $0$ have the same zeros, a line of $\mathbb P(W)$ is a *point* of the projective plane $\mathbb P(W^*)$.

[^dual]: The space of all linear functions $W \to K$. If $W$ has finite dimension, $W^*$ has the same dimension.

And what is a line of $\mathbb P(W^*)$? Fix a point $P$ of the first plane. All lines through $P$ satisfy one condition, and together they are a line in the plane of lines.

This works in every finite dimension. For a subspace $U$ of $W$ let $U^0$ be the space of all linear functions that are $0$ on $U$. We know [what becomes of subspaces](/read/dev.lin.dual.annihilator.equations-of-a-subspace) under $U \mapsto U^0$. Read this once more, with the words of geometry.

:::atom geo.infinity.duality | Points and hyperplanes change places
Let $W$ be a vector space of dimension $n + 1$ over a field $K$. For a flat $F = \mathbb P(U)$ of $\mathbb P(W)$ let $F^\perp = \mathbb P(U^0)$. This is a flat of $\mathbb P(W^*)$.

- The map $F \mapsto F^\perp$ is a bijection from the flats of $\mathbb P(W)$ to those of $\mathbb P(W^*)$, and $F \subseteq G$ if and only if $G^\perp \subseteq F^\perp$.
- If $F$ has the dimension $d$, then $F^\perp$ has the dimension $n - 1 - d$. So points and flats of dimension $n - 1$, the *hyperplanes*, change places. The empty flat has the dimension $-1$, and its partner is the whole space.
- The join of $F$ and $G$ goes to the intersection of $F^\perp$ and $G^\perp$, and the intersection goes to the join.
:::

:::aloud
$W^*$ | W star, the dual of W
$F^\perp$ | F perp
:::

Now take a theorem on points, lines and "lies on" that holds in *every* projective plane over $K$. Then it holds in $\mathbb P(W^*)$. There the points are the lines of our own plane. So it says something about our plane, too, and this is the *partner* of the theorem: point and line are exchanged, and "lies on" becomes "goes through". The partner needs no new proof. This is called *duality*.

In space, that is for $n = 3$, a point goes to a plane, and a line goes to a line. In a plane, three points that are not on a line become three lines that do not go through one point. So a triangle, with its corners and sides, becomes a triangle.

::drills translate

## Three sums

To solve one of our tasks we need a theorem.

Let $O$ be a point, and take three different lines through $O$. On the first lie two points $A$ and $A'$, on the second $B$ and $B'$, on the third $C$ and $C'$, all different from $O$. If $A, B, C$ are not on one line, and $A', B', C'$ are not either, these are two triangles, and they [are seen from $O$ one behind the other][^desargues]. Let $R$ be the common point of $AB$ and $A'B'$, let $P$ be that of $BC$ and $B'C'$, and $Q$ that of $CA$ and $C'A'$.

[^desargues]: ![desargues]
  Two triangles seen from $O$, and the common points $P$, $Q$ and $R$ of their sides.

:::atom geo.infinity.desargues | Two triangles seen from one point
Let $O$ be a point of a projective space over a field. On three different lines through $O$ let $A, A'$, and $B, B'$, and $C, C'$ be points such that $O, A, A'$ are different, and so are $O, B, B'$ and $O, C, C'$. Then $AB$ and $A'B'$ have exactly one common point $R$, and in the same way $P$ and $Q$ exist, and $P$, $Q$ and $R$ lie on one line.
:::

This is the theorem of Desargues. We have proved it for the affine plane [by leaving the plane](/read/dev.geo.affine.ceva.masses-and-water). In a projective space one can prove it with three sums.

:::write whole-proof proof | The centre, written in three ways
Prove the theorem of Desargues. A point is a vector up to a factor. Choose the factors well.
+++ hint
Let $O = Ko$. Since $O$ is on the line through $A$ and $A'$, the vector $o$ is a sum of a vector for $A$ and a vector for $A'$. Do this three times.
+++ hint
From $o = a + a' = b + b'$ one gets $a - b = b' - a'$. To which lines does the point of this vector belong?
+++
Let $O = Ko$. The point $O$ lies on the line $AA'$, so $o$ is a combination of a vector for $A$ and one for $A'$. No coefficient is $0$, because $O \neq A'$ and $O \neq A$. So we may take the two terms themselves as the vectors: $o = a + a'$ with $A = Ka$ and $A' = Ka'$. In the same way $o = b + b'$ and $o = c + c'$.

Then $a - b = b' - a'$. This vector is not $0$, because $A \neq B$. The left side shows that its point lies on $AB$, the right side that it lies on $A'B'$. The two lines are different: otherwise one line would contain $A, A', B, B'$, and it would be both $OA$ and $OB$. So $R = K(a - b)$. In the same way $P = K(b - c)$ and $Q = K(c - a)$. And

$$(a - b) + (b - c) + (c - a) = 0 .$$

So one of the three vectors is a combination of the others, and the three points lie on one line.
:::

::drills sums

## The short ruler

Now we can find the point where $x$ meets the line through $L$ and $M$. The idea is to build two triangles seen from one point, such that $L$ and $M$ are two of the three points where sides meet. Then the third is on the line $LM$, by the theorem. If one side is on $x$, [the third point is on $x$, too][^solution].

1. Choose two points $B$ and $C$ on $x$.
2. Join $B$ to $L$ and $C$ to $M$. These lines meet in $A$.
3. Draw another line through $L$ and another one through $M$. They meet in $A'$.
4. Choose a point $O$ on the line $AA'$.
5. The line $OB$ meets the second line through $L$ in $B'$. The line $OC$ meets the second line through $M$ in $C'$.
6. The line $B'C'$ meets $x$ in the point that we are looking for.

[^solution]: ![solution]
  The six steps. The hollow point is the one we want. The line $LM$ is dotted, and it was not used. The ruler never had to reach further than five sixths of the way from $L$ to $M$.

The choices are free, as long as nothing falls together: the points $L$ and $M$ are not on $x$, the triangles are triangles, and $O$ is none of their corners and does not lie on $x$. If two points are still too far apart, choose others.

## Read it again

And the point off the paper? Exchange the words. We may do so not only in theorems, but also in instructions, since each step only chooses a point on a line or a line through a point, joins two points, or takes the common point of two lines.

| The short ruler | The point off the paper |
|---|---|
| Given: points $L$, $M$, a line $x$ | Given: lines $l$, $m$, a point $X$ |
| 1. Choose points $B$, $C$ on $x$. | 1. Choose lines $b$, $c$ through $X$. |
| 2. The line $BL$ and the line $CM$ meet in $A$. | 2. The point $b \cap l$ and the point $c \cap m$ are joined by $a$. |
| 3. Another line through $L$ and another one through $M$ meet in $A'$. | 3. Another point on $l$ and another one on $m$ are joined by $a'$. |
| 4. Choose a point $O$ on the line $AA'$. | 4. Choose a line $o$ through the point $a \cap a'$. |
| 5. The line $OB$ meets the second line through $L$ in $B'$. The same for $C'$. | 5. The point $o \cap b$ and the second point on $l$ are joined by $b'$. The same for $c'$. |
| 6. The line $B'C'$ meets $x$ in the point we want. | 6. The point $b' \cap c'$ and $X$ are joined by the line we want. |

The conditions are exchanged, too: $X$ is on neither $l$ nor $m$, the lines $a, b, c$ do not go through one point, nor do $a', b', c'$, and $o$ is none of these six lines and does not go through $X$. [Try it on paper][^paper]. It works also if $l$ and $m$ are parallel. Then their common point is at infinity, and you have drawn the parallel through $X$ with a ruler alone.

[^paper]: ![paper]
  The point off the paper, by the right column of the table. The hollow point is $b' \cap c'$. Everything that is needed is on the sheet.

:::pause
Which theorem says that the second drawing is right? Put the partner of the theorem of Desargues into words. Speak of triangles again.
+++
Two triangles are given, with the sides $a, b, c$ and $a', b', c'$. Suppose that the common points of $a$ and $a'$, of $b$ and $b'$, of $c$ and $c'$ lie on one line $o$. Then the lines that join corresponding corners go through one point.

This is *the converse* of the theorem of Desargues in a plane. For most theorems the converse is a new question. Here it is the same theorem, read in the plane of lines. (As in the theorem itself we assume a little more: corresponding sides are different, the three common points are different, and $o$ is none of the six sides.)
:::

::live geo-infinity/small-sheet

:::recall guess
This was your guess about the two tasks. Compare it with the table.
:::

## What must be known first

Duality is not a rule that turns true sentences into true sentences. It needs two things.

*First, the theorem must speak of nothing but points, lines and "lies on".* The three medians of a triangle meet in one point. This speaks of midpoints, and a midpoint belongs to two points of an affine line. There is no "midpoint of two lines" in the plane of lines.

*Secondly, the theorem must hold in projective planes over $K$*, and not only in an affine plane. In an affine plane two points have one joining line, but two lines may be parallel. So there is no duality there.

It is tempting to say that the plane of lines *is* our plane, since both have three coordinates. But this depends on the choice of the coordinates, and one sees it as soon as somebody moves.

:::pause no
Take $K = \mathbb Q$, and give the point $[x : y : z]$ and the line $[x : y : z]$ the same name. The map $[x : y : z] \mapsto [2x : y : z]$ moves the points, and it carries lines to lines. For every point, does it carry the line with the name of the point to the line with the name of the image?
+++
No. Take the name $[1 : 1 : 1]$. The point goes to $[2 : 1 : 1]$. The line $x + y + z = 0$ goes to the line $\frac x2 + y + z = 0$, which is $[1 : 2 : 2]$ and not $[2 : 1 : 1]$.

If the points move by a matrix $g$, the coordinates of the lines move [by the transpose of $g^{-1}$](/atom/grp.linear.points-and-hyperplanes). The two planes are alike, but to identify them one has to choose coordinates, and a map of the plane need not respect the choice.
:::

::drills allowed

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A linear equation, up to a factor, is a point of another space.
- If a theorem on points, lines and "lies on" holds in every projective plane over $K$, its partner holds, too, and needs no proof of its own. Sometimes the partner is the theorem itself.
- In the plane the partner of the theorem of Desargues is its converse.
- Vectors that are known up to a factor leave you a choice. Choose the factors so that sums become simple.
- A space of finite dimension and its dual are alike, but a map need not move them in the same way.
:::

## Problems

::problem x.geo.infinity.dual-desargues

:::write lines-in-pictures proof | How a program finds a straight line
In a photograph a program has found many small bright points. Some of them lie on a straight line, the edge of a road, and most do not. How can it find the line? It uses a second sheet. For each point $(u, v)$ of the photograph it draws on the second sheet the line

$$c = v - u\,m$$

with the coordinates $m$ and $c$.

1. Show that points of the photograph lie on one line that is not vertical exactly when their lines on the second sheet have a common point. How does one read the line from this point?
2. The points $(0, 1)$, $(1, 3)$, $(2, 5)$, $(3, 1)$ and $(4, 9)$ are given. Which line contains the most of them? Which four lines meet in one point on the second sheet?
3. Which lines on the second sheet belong to two different points of the photograph on a *vertical* line? What is missing on the second sheet?
4. The point $(u, v)$ lies above the line $y = m_0 x + c_0$ if $v > m_0 u + c_0$. What does this mean on the second sheet?
5. Suppose that $k$ of the points are on the edge of the road, with $k \ge 2$, and that the edge is not vertical. The program computes the common point for each pair of lines that meet on the second sheet. How often does it get the same point at least?
+++ hint
The equation $v = u\,m + c$ contains four letters. For the photograph $m$ and $c$ are fixed, and for the second sheet $u$ and $v$ are.
+++
1. The point $(u, v)$ lies on the line $y = m_0x + c_0$ exactly when $v = m_0 u + c_0$, that is, when $c_0 = v - u\,m_0$. This says that $(m_0, c_0)$ lies on the line of $(u, v)$ on the second sheet. So a common point $(m_0, c_0)$ of the lines gives a line through all the points, and conversely. One reads from it the slope $m_0$ and the height $c_0$.

2. The line $y = 2x + 1$ contains all but $(3, 1)$. The four lines $c = 1$, $c = 3 - m$, $c = 5 - 2m$ and $c = 9 - 4m$ meet in $(2, 1)$. Any other line contains at most one of these four points, and so at most two of the five.

3. The points $(u, v)$ and $(u, v')$ belong to the lines $c = v - u\,m$ and $c = v' - u\,m$, which are parallel. The second sheet is an affine plane, and the point at infinity is missing where they would meet. Also no line of the second sheet that is itself vertical belongs to a point of the photograph.

4. It says $c_0 < v - u\,m_0$. So the point $(m_0, c_0)$ is *below* the line of $(u, v)$. The point was above the line, and now its line is above the point.

5. Each two of the $k$ points give the same point, the one of the edge. This is $\frac{k(k-1)}{2}$ times. Points that lie anywhere usually give common points that are spread over the sheet. So the program looks for the place where many of them fall together. In a real photograph the points are not exactly on the line, and it looks for a small region instead.
:::
