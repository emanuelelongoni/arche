---
id: dev.top.morse.heights.seven-summits
title: What do peaks, passes and pits count together?
status: draft
commission: the reading "what-peaks-count" of the inquiry "second-order" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.top.morse.heights.seven-summits/checks/
mathematics: dev.top.morse.heights.seven-summits/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

An island has seven summits. It has no lake, and nowhere on it is there a hollow in which a lake could form. Between the summits one goes over passes: places from which the ground rises on two sides and falls on two others.

You have never seen the island, and I do not show you a map.

:::write guess line
How many passes does it have? If you think that it depends on the island, draw two islands with different numbers.
:::

## Two summits

Begin with one summit and no hollow. A cone of sand is such an island, with no pass at all.

Now two summits. You want to walk from the one to the other, and to climb as little as possible on the way. So choose the walk so that [its lowest point][^two] is as high as it can be. At this lowest point you stand on a pass: behind you and before you the ground rises, and to your left and right it falls, or else you could have walked higher up.

[^two]: ![two]
  Two summits and the pass between them, on a map. The outer line is the coast.

So two summits need a pass. It is tempting to go on like this: each new summit brings one new pass, so seven summits have six.

:::pause
This shows that there are *at least* a certain number of passes. Why could there not be more? Imagine two summits and *two* passes between them, and walk in a ring, over the one pass and back over the other. What is inside the ring?
+++
Along the whole ring you walk on high ground, and at both passes it falls towards the inside. So inside the ring there is low ground without a way out to the sea. At its lowest place there is a hollow. We have said that the island has none.
:::

So hollows play a part. Each additional pass seems to make a lake possible. This smells of a law in which peaks, passes and hollows appear together. But walks and rings are a slippery ground for proofs. Let us find a better way to count.

## A country made of triangles

Mathematicians like smooth hills. But for counting it is better to have only finitely many things. So we build the country from triangles.

Take finitely many triangles in space and put them together along their edges, so that every edge belongs to exactly two triangles, and the triangles at each corner form one closed ring around it. We call this a *closed surface made of triangles*. The surface of a pyramid is one, and also the surface of a ring, if it is built from flat pieces.

Each corner gets a height, and we want all these heights to be different. (If two are equal, raise one of them a little.) On each edge and in each triangle the ground is then a straight slope between the corners.

Let $v$ be a corner. Its *neighbours* are the corners to which an edge leads, and they stand in a ring around $v$. Some are lower than $v$ and some are higher.

:::pause
Go once around $v$ and note for each neighbour whether it is lower or higher. What do you find if $v$ is at the bottom of a hollow? At a summit? On an even slope? On a pass?
+++
In a hollow all neighbours are higher, and at a summit all are lower. [On a slope][^rings] there is one stretch of lower neighbours and one stretch of higher ones. On a pass low and high alternate: low, high, low, high. So there are *two* separate stretches of lower neighbours.
:::

[^rings]: ![rings]
  A corner and its ring. Dark: lower neighbours. Light: higher ones.

There can also be three stretches, or more. A pass at which three valleys meet is called a monkey saddle, since a monkey needs one valley for each leg and one for its tail. We call $v$

- a *pit* if all neighbours are higher,
- a *peak* if all are lower,
- and otherwise, if the lower neighbours form $r$ separate stretches, we count $v$ as $r - 1$ *passes*.

An even slope has $r = 1$ and counts as no pass, an ordinary pass counts once, and a monkey saddle counts twice.

::live top-morse/own-ring

::drills rings

## The water rises

Now it begins to rain, or better, the water rises everywhere at the same height at the same time, as if the ground were full of holes. It reaches one corner after the other, from the lowest to the highest.

We keep a count. Whenever a corner gets wet, we count it, and with it all edges and triangles of which it is the *last* corner. The other corners of such an edge or triangle are lower, so they are already wet. Let

$$N = \#\text{corners} - \#\text{edges} + \#\text{triangles}$$

be the count of all that is wet so far. In the beginning $N = 0$.

:::pause
The water reaches a corner $v$ with $\ell$ lower neighbours. Which edges and triangles come in together with $v$? By how much does $N$ change at a pit, on an even slope, at a pass, and at a peak?
+++
In come $v$ itself, the $\ell$ edges to the lower neighbours, and one triangle for every two lower neighbours that are next to each other in the ring. If $p$ is the number of such pairs, then $N$ changes by $1 - \ell + p$.

At a pit $\ell = p = 0$, so the change is $1$.

A stretch of $k$ lower neighbours contains $k - 1$ pairs. If there are $r$ stretches, then $p = \ell - r$, and the change is $1 - r$. On an even slope this is $0$, at an ordinary pass $-1$.

At a peak the lower neighbours fill the whole ring. Then there are as many pairs as neighbours, and the change is $1$.
:::

::live top-morse/own-ring show=change

That is all. In the end everything is wet, and $N$ is the count of the whole surface. We add up the changes.

:::atom top.morse.heights | The count of a landscape
Let a closed surface be made of finitely many triangles, and let its corners have different heights. Then

$$\begin{aligned}&\#\text{pits} - \#\text{passes} + \#\text{peaks} \\ &\quad= \#\text{corners} - \#\text{edges} + \#\text{triangles} .\end{aligned}$$
:::

Look at the two sides. The left one is about the landscape, about high and low. The right one *does not know the heights at all*. You may choose new heights as wildly as you like, raise valleys and sink summits. New peaks appear, others go. But the number of pits minus passes plus peaks remains the same, always.

::live top-morse/own-country

And the proof is only an exchange of the order. The number on the right was counted corner by corner, and each corner saw only its own ring. You can watch this on your island.

::live top-morse/own-country show=water

::drills water

## The number of a ball

So the surface has a number, and to find it one landscape is enough. We may choose the simplest.

Let the surface be that of a [convex][^convex] body with flat faces, cut into triangles, for example a cube with a diagonal in each face. Hold it in the air and let the height be the ordinary height above the table. If two corners are equally high, turn the body a little.

[^convex]: With any two points it contains the whole segment between them. [What lies between two points, and between many?](/read/dev.geo.between.hull.the-dog-is-home)

:::write convex proof | One pit, one peak, no pass
Show that this landscape has exactly one pit and exactly one peak, and no passes.
+++ hint
For the pit: [when is a lowest place nearby the lowest of all?](/read/dev.ana.optimisation.convex.road-and-land) For the passes: cut off the corner $v$ by a plane close to it. What shape has the cut, and which part of it belongs to lower neighbours?
+++
*Pits.* Let all neighbours of $v$ be higher than $v$. Then no point of the body that is close to $v$ is lower than $v$, since from $v$ one goes into the body only along the edges and between them. The height is a convex function on a convex set. So its lowest value nearby is its lowest value of all. As all corners have different heights, there is only one lowest corner. In the same way there is only one peak.

*Passes.* Let $v$ be neither a pit nor a peak. A plane that cuts off $v$ closely cuts the body in a convex polygon. The edges from $v$ to its neighbours meet the rim of this polygon, in the order of the ring. The directions from $v$ that go downwards lie on one side of a level plane through $v$, and this plane cuts the polygon in a segment. So the rim is divided into *two* pieces, one for the lower neighbours and one for the higher ones. So the lower neighbours form one stretch, and $v$ is not a pass.
:::

So the number is $1 - 0 + 1 = 2$. We get a famous formula for nothing: for each convex body with flat faces

$$\#\text{corners} - \#\text{edges} + \#\text{faces} = 2 .$$

(A diagonal in a face adds one edge and one face, so it does not matter whether the faces are cut into triangles.) This is *Euler's formula*. For the cube, $8 - 12 + 6 = 2$.

Does every surface that is a ball in the sense of topology have the number $2$, also if it has dents and is made of other triangles? Yes. For any two surfaces made of triangles that can be deformed into each other without tearing or gluing, the numbers are equal. This we take on trust here. The number is called the [*Euler characteristic*][^euler] of the surface.

[^euler]: That it does not depend on the triangles is shown with homology, for example in [The Euler characteristic](/atom/top.simplicial.euler).

## Back to the island

An island is not a closed surface. It ends at the coast. But look at it in this way: the sea, with its floor, is one more piece of the surface of the earth. Replace it by a single corner, deep down, that is joined to all corners of the coast. This makes the island into a ball in the sense of topology, and the sea is a pit.

:::pause
How many passes has an island with seven summits and no hollow? And an island with $s$ summits and $k$ hollows?
+++
With seven summits there is one pit, the sea. So $1 - \#\text{passes} + 7 = 2$, and there are *six* passes. In general there are $1 + k$ pits, and $(1 + k) - \#\text{passes} + s = 2$. So there are $s + k - 1$ passes. Each summit after the first brings one, and each hollow brings one more.
:::

We should say with care what has been proved. The island is made of triangles, and it has one coast. A pass where three valleys meet counts twice. And that a ball has the number $2$ for *all* triangles was taken on trust.

For islands there is a second way to see the six. Let the water rise from the sea. Since there is no hollow, all water is connected at every time. What does it do when it reaches a pass? It comes from two sides and meets itself. So it closes a ring, and the ring cuts the dry land in two. At a summit a piece of dry land disappears. In the beginning there is one piece, in the end none:

$$1 + \#\text{passes} - 7 = 0 .$$

:::pause
In this argument one sentence is about the island and not about water. Which one? Where would it fail?
+++
"A ring of water cuts the dry land in two." On a ball it is true that a closed curve that does not meet itself cuts the surface in two pieces. On the surface of a ring it can fail: a curve once around the ring leaves it in one piece.
:::

::proofs two-ways

## The number of a ring

Put [a ring upright][^torus], like a wheel on the road, and let the water rise. It begins at the lowest point. Then it reaches the lower rim of the hole. There it comes from the front and from the back and meets itself, and nothing is cut off. Now two arms of water rise, on the left and on the right. At the upper rim of the hole they meet, and again nothing is cut off. At last it closes over the top.

[^torus]: ![torus]
  A ring that stands upright, with one pit, two passes and one peak.

So there are one pit, two passes and one peak, and the number is $1 - 2 + 1 = 0$. We check it by counting. Draw a net of $m$ times $n$ quadrilaterals on the ring, with $m, n \ge 3$, and cut each by a diagonal.

:::pause
How many corners, edges and triangles are there?
+++
Each quadrilateral has four corners, and each corner belongs to four quadrilaterals. So there are $mn$ corners. For each quadrilateral we count its lower edge, its left edge and its diagonal, and so every edge is counted once: $3mn$ edges. And there are $2mn$ triangles. The number is $mn - 3mn + 2mn = 0$.
:::

So *every* landscape on a ring has as many passes as it has pits and peaks together. There are always a lowest and a highest corner. Hence there are at least two passes, whatever one does. On a ball one can do without passes. On a ring one cannot. The shape of a surface forces something on every function that lives on it.

::live top-morse/own-country on=ring

:::note
*Smooth landscapes.* Let $f$ be a smooth function on a smooth closed surface, and suppose that at each level place the second derivative is of one of the three kinds: positive in every direction, negative in every direction, or of both signs. Then the number of pits minus passes plus peaks is the Euler characteristic, too. The [test by the second derivative](/read/dev.ana.linearise.critical.every-direction-up) recognises the three kinds. We do not prove this here. That in every dimension the shape forces such places is the content of Morse's inequalities. For spaces made of triangles and their relatives in other dimensions there is [a version without derivatives](/atom/top.morse.inequalities).
:::

::drills shapes

## From memory

:::recall guess
Pits minus passes plus peaks is a number that belongs to the surface and not to the landscape. It is $2$ for a ball and $0$ for a ring.
:::

:::note
*One corner at a time.* The proof needs only one thing about a corner: how many stretches of lower neighbours it has. Why does it matter that they form stretches in a *ring*? What would be different at the border of a surface that is not closed?
:::

:::write whole-proof proof | The count
A closed surface is made of finitely many triangles, and its corners have different heights. For a corner $v$ let $c(v) = 1 - \ell + p$, where $\ell$ is the number of lower neighbours and $p$ the number of pairs of lower neighbours that are next to each other in the ring around $v$. Show that the sum of all $c(v)$ is $\#\text{corners} - \#\text{edges} + \#\text{triangles}$. Then calculate $c(v)$ for a pit, for a peak, and for a corner with $r \ge 1$ stretches of lower neighbours that do not fill the ring.
+++ hint
Every edge has exactly one highest corner. And every triangle?
+++
Since all heights are different, every edge has exactly one highest corner, and so has every triangle. The edges with the highest corner $v$ are the $\ell$ edges to its lower neighbours. The triangles with the highest corner $v$ belong to the $p$ pairs. So if we add up all $c(v)$, each corner is counted once with $+1$, each edge once with $-1$, and each triangle once with $+1$.

For a pit $\ell = p = 0$, and $c(v) = 1$. For a peak all neighbours are lower. In a ring there are as many pairs of next neighbours as members, so $p = \ell$ and $c(v) = 1$. Otherwise a stretch of $k$ members contains $k - 1$ pairs. With $r$ stretches $p = \ell - r$, and $c(v) = 1 - r$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let the water rise and note what each corner changes. A pit gives $+1$, a peak $+1$, a pass $-1$, and a slope nothing.
- The sum is corners minus edges plus triangles, and in this the heights do not appear.
- If a quantity does not depend on a choice, calculate it with the most convenient choice. For a convex body this is one pit and one peak.
- An island with $s$ summits and $k$ hollows has $s + k - 1$ passes, if they are counted correctly.
- On a ring every landscape has at least two passes.
:::

## Problems

:::write football proof | Five neighbours
A closed surface is made of $F$ triangles, with $V$ corners and $E$ edges, and $V - E + F = 2$. Show that $2E = 3F$ and that the sum of $6 - n(v)$ over all corners is $12$, where $n(v)$ is the number of neighbours of $v$. Deduce that some corner has at most five neighbours. Is this also true on a ring?
+++ hint
Count the pairs of an edge and a triangle to which it belongs, in two ways.
+++
Every edge belongs to two triangles, and every triangle has three edges. So $2E = 3F$. Every edge has two ends, so the sum of all $n(v)$ is $2E$. The sum of all $6 - n(v)$ is
$$\begin{aligned}6V - 2E &= 6V - 6E + 4E \\ &= 6V - 6E + 6F = 12 ,\end{aligned}$$
since $4E = 6F$. If all corners had six or more neighbours, the sum would be at most $0$.

On a ring the sum is $0$. In the net of this page every corner has exactly six neighbours. So the claim is false there.
:::

:::write middle proof | The corner in the middle
Here is another proof of the count, which uses neither the highest nor the lowest corner. Every triangle has exactly one *middle* corner. Let $m(v)$ be the number of triangles in which $v$ is the middle one. Show that $1 - \frac12m(v)$ is $1$ for pits and peaks and $1 - r$ for a corner with $r$ stretches of lower neighbours that do not fill the ring. Add up over all corners.
+++ hint
When is $v$ the middle corner of a triangle in its ring? How often does one change from low to high and back on the way around $v$?
+++
$v$ is the middle corner of a triangle exactly if of the two other corners one is lower and one is higher. So $m(v)$ is the number of changes between low and high if one goes once around $v$. For a pit or a peak there are none. With $r$ stretches of lower neighbours and $r$ of higher ones in between there are $2r$ changes. So $1 - \frac12m(v) = 1 - r$.

The sum of all $m(v)$ is the number $F$ of triangles. So the sum of all $1 - \frac12m(v)$ is $V - \frac12F$. Since $2E = 3F$, we have $E - F = \frac12F$. Hence $V - \frac12F = V - E + F$.
:::
