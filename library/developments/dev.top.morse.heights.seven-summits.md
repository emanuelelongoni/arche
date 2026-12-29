---
id: dev.top.morse.heights.seven-summits
title: What do peaks, passes and pits count together?
status: draft
commission: the reading "what-peaks-count" of the inquiry "second-order" in docs/proposals/levels
checks: dev.top.morse.heights.seven-summits/checks/
mathematics: dev.top.morse.heights.seven-summits/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

There are seven summits on an island. There is no lake, and no hollow without water either. From the beach on, the rain runs down to the sea from everywhere.

How many passes are there? It depends on the island, one should think. Somebody could draw a long ridge with seven teeth, or seven mountains around a plateau.

:::write guess line
How many passes can the island have? Try to draw two different islands.
:::

## Two summits

Begin with two summits. Walk from the one to the other, and choose the way so that its lowest place is as high as possible. At this lowest place you stand on [a pass][^pass]. On both sides, along your way, it goes up. To the left and to the right it goes down.

[^pass]: ![pass]
  Contour lines near a pass between two summits. The line through the pass crosses itself.

So two summits need at least one pass. Is there *exactly* one?

:::pause
Draw an island with two summits and two passes between them. What do you find in the middle?
+++
Two passes lead from the one summit to the other. They close a ring of high ground, and inside this ring the rain cannot run off to the sea. So there is a hollow or a lake in the middle. We had excluded this.
:::

It is tempting to say: *each new summit brings one new pass, so seven summits have six passes.* This is the right number. But it is no proof. Who says that a new summit does not bring two passes, or remove one? And what do lakes do? We look for a law that counts everything at the same time.

## The water rises

Let the land be made of triangles, as in a computer. Each corner has a height, and all heights are different. Between the corners the ground is straight. We also want no edge. So let the triangles form a closed surface: each edge belongs to exactly two triangles, and around each corner the neighbours form a ring.

The island fits in like this. Take the whole sea as one single corner, lower than all others, and join it to the corners on the beach. Then the land with the sea is a closed surface, namely [a sphere][^sea].

[^sea]: ![sea]
  The island from above. All edges that leave the picture run to one corner, the sea. Think of the island as pulled around a ball, with the sea at the back.

Now let the water rise, from below, over one corner after the other. When it reaches a corner, the corner goes under water, and with it all edges and triangles that lead only to corners already under water. Count the part under water:

$$\chi = \text{corners} - \text{edges} + \text{triangles} .$$

::live ana-second-order/flood

:::pause
The water reaches a corner $v$. It has $n$ lower neighbours. How do the numbers of corners, edges and triangles change? Think of the ring of neighbours. The lower ones among them form some pieces of this ring.
+++
One corner is added, and $n$ edges, one to each lower neighbour. A triangle is added for each two lower neighbours that are next to each other on the ring.

If all neighbours are higher, only the corner is added. If the lower neighbours form $r$ separate pieces, with $k_1, \dots, k_r$ corners, then a piece with $k$ corners has $k - 1$ pairs of neighbours. So $n - r$ triangles are added. If all neighbours are lower, the ring is closed, and $n$ triangles are added.
:::

So the count changes like this.

| The new corner | its lower neighbours | change of $\chi$ |
| --- | --- | --- |
| a pit | none | $1$ |
| an ordinary place | one piece | $1 - n + (n - 1) = 0$ |
| a pass | two pieces | $1 - n + (n - 2) = -1$ |
| a pass with $r$ valleys | $r$ pieces | $1 - r$ |
| a peak | the whole ring | $1 - n + n = 1$ |

Everything here is seen [from near by][^ring]. One looks at a corner and its neighbours, and nothing else. At the end the whole surface is under water, and the count is the number $\chi$ of the surface. This number does not know the heights at all.

[^ring]: ![ring]
  Three corners with their neighbours. The dark ones are lower. One piece, two pieces, three pieces.

::live ana-second-order/around

:::atom top.morse.heights | What peaks, passes and pits count
Let $K$ be a closed surface made of finitely many triangles, with different heights at its corners. If the lower neighbours of a corner form $r \ge 2$ pieces of the ring around it, count this corner as $r - 1$ passes. Then
$$\text{pits} - \text{passes} + \text{peaks} = \chi(K) .$$
:::

::drills around

## The island

The number of corners minus edges plus triangles is [the same however a surface is cut into triangles](/atom/top.singular.simplicial). It is called its [Euler characteristic](/atom/top.simplicial.euler). For the sphere it is $2$. One sees it on the tetrahedron, with $4 - 6 + 4$.

:::pause
Seven summits, no lake and no hollow. How many passes?
+++
The sea is one pit, and there is no other. So $1 - \text{passes} + 7 = 2$. There are six passes, if one counts a pass where three valleys meet twice, and so on.
:::

So the ridge with its seven teeth and the ring of seven mountains agree, whatever one draws. If the island has $s$ summits and $l$ lakes and hollows, and a lake counts as one hollow, however wide it is, then the island has

$$s + l - 1$$

passes. Each summit after the first costs one pass, and each hollow costs one as well. This is what we saw in the beginning: two passes between the same two summits enclose a hollow.

:::write lakes line
An explorer reports: “The island has four summits, one lake, and three passes, at each of which two valleys begin.” What do you answer?
:::

The number of passes was a riddle about mountains. The answer came from something that has no mountains, the way a sphere is put together.

::drills island

## Other worlds

Take a ring, as a swimmer has it, and stand it upright. [Four places are level.][^torus] At the bottom there is a pit, and on top a peak. There are two passes, at the lowest and at the highest point of the hole. The count is $1 - 2 + 1 = 0$.

[^torus]: ![torus]
  The upright ring. From below: a pit, a pass, a pass, a peak.

And so it must be on each ring, whatever landscape one makes on it, since the Euler characteristic of the ring is $0$. In a world of this shape there are always as many passes as pits and peaks together. As a finite landscape has a lowest and a highest corner, there are always at least two.

:::pause
Is there a landscape on the sphere without any pass? Is there one on [a surface with two holes](/atom/top.surfaces.classification), whose Euler characteristic is $-2$?
+++
On the sphere there is: a ball on the table has one pit, one peak and nothing else. On the surface with two holes there are at least one pit and one peak, so $\text{passes} = \text{pits} + \text{peaks} + 2 \ge 4$.
:::

So the shape of a world can force its landscapes to have passes. If somebody on a planet with fog counts all pits, passes and peaks, they know the Euler characteristic of the planet without having seen it from outside.

::drills worlds

## Smooth land

Real land is not made of triangles. For a smooth function on a smooth closed surface the pits, passes and peaks are points at which [the derivative is zero](/read/dev.ana.linearise.level-point.every-line-goes-up). The second derivative decides which of the three it is, if its matrix is invertible. *If this is so at each critical point, then the same law holds:* there are finitely many of them, and

$$\text{pits} - \text{passes} + \text{peaks} = \chi .$$

We do not prove this here. The thought is the same. One lets the water rise, and only at the critical points does the count of the flooded part change.

The condition cannot be left out. There is a smooth landscape on the ring with only three level points: a pit, a peak, and one place where three valleys meet. If one counts this place as one pass, one gets $1 - 1 + 1 = 1$, and not $0$. And on a ring that lies flat on the table the lowest points form a whole circle, so there are no single points to count.

:::pause
At a pass where three valleys meet, as for $x^3 - 3xy^2$ at $(0, 0)$, what is the matrix of the second derivatives? Why did such points not have to be mentioned for smooth land?
+++
All second derivatives are $0$ at this point, so the matrix is $0$ and not invertible. The condition excludes such points. If one lifts the land a little on one side, this pass breaks up into two ordinary ones.
:::

:::recall guess
This was your guess about the island.
:::

:::write whole-proof proof | The law, with nothing in front of you
A closed surface is made of finitely many triangles, and its corners have different heights. Around each corner the neighbours form a ring, in which two that are next to each other form a triangle with the corner. Show that the number of pits minus the number of passes plus the number of peaks is the number of corners minus edges plus triangles. How must passes be counted?
+++ hint
Give each edge and each triangle to its highest corner.
+++
Each edge has one highest corner, and each triangle too. So we can count all of them by corners: the sum over all corners $v$ of
$$c(v) = 1 - e(v) + t(v)$$
is the number of corners minus edges plus triangles. Here $e(v)$ and $t(v)$ are the numbers of edges and triangles with the highest corner $v$.

The edges with the highest corner $v$ lead to the lower neighbours of $v$, so $e(v)$ is their number $n$. The triangles with the highest corner $v$ belong to the pairs of lower neighbours that are next to each other on the ring.

If $n = 0$, then $v$ is a pit, and $c(v) = 1$. If all neighbours are lower, $v$ is a peak. The ring has as many pairs as corners, so $t(v) = n$ and $c(v) = 1$. Otherwise the lower neighbours form $r \ge 1$ separate pieces of the ring. A piece with $k$ corners has $k - 1$ pairs, so $t(v) = n - r$ and $c(v) = 1 - r$. For $r = 1$ this is $0$. For $r \ge 2$ we count $v$ as $r - 1$ passes. The sum of all $c(v)$ is the number of pits plus the number of peaks minus the number of passes.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let the water rise. A pit and a peak add one to the count of the flooded part, a pass takes one away, and all other places change nothing.
- So pits minus passes plus peaks is the Euler characteristic. It does not depend on the landscape.
- An island with $s$ summits and $l$ lakes and hollows has $s + l - 1$ passes, if a pass with $r$ valleys is counted $r - 1$ times.
- On a ring there are as many passes as pits and peaks together.
:::

## Problems

:::write upside-down proof | Upside down
Turn a landscape on a closed surface upside down: replace each height by its negative. What becomes of pits, passes and peaks? Show that a corner that counted as $r - 1$ passes still does. Then conclude: if on a closed surface no corner has more than two pieces of lower neighbours, then the number of corners that are pits, peaks or passes has the same parity as $\chi$.
+++ hint
On a ring, how many pieces do the higher neighbours form?
+++
Pits become peaks and peaks become pits. At any other corner the ring has lower and higher neighbours. Going once around it, one meets pieces of lower ones and pieces of higher ones in turn, so there are $r$ of each kind. After turning upside down the former higher neighbours are the lower ones, and they form $r$ pieces again.

Let $p$, $s$ and $m$ be the numbers of pits, passes and peaks. Now each pass is one corner, so the number of these corners is $p + s + m = (p - s + m) + 2s = \chi + 2s$.
:::

:::write polyhedron proof | Euler’s formula from a height
Let $P$ be a convex solid in space whose faces are triangles. Turn it so that no two corners have the same height. Show that its surface has one pit, one peak and no pass. Conclude that corners minus edges plus faces is $2$. You may use that near a corner $v$ a convex solid looks like a pyramid with the top $v$, and that a plane that meets the inside of a convex polygon cuts its border in exactly two points.
+++ hint
Why must a corner whose neighbours are all higher be the lowest point of the whole solid?
+++
Let $v$ be a corner at which all neighbours are higher. Near $v$ the solid is a pyramid. Its edges at $v$ lead to the neighbours, so they go up, and every point of the solid near $v$, except $v$, is higher than $v$. If the solid had a point $w \ne v$ that is not higher than $v$, then no point of the segment from $v$ to $w$ would be higher than $v$, and it lies in the solid. This is a contradiction. So $v$ is the lowest point, and there is only one pit. In the same way there is only one peak.

Let $v$ be a corner with higher and lower neighbours. Cut the pyramid at $v$ with a plane that meets all its edges at $v$. The section is a convex polygon, and its corners belong to the neighbours of $v$, in the order of the ring. The horizontal plane through $v$ separates the directions that go up from those that go down. It has corners of the polygon on both sides, so it meets the inside of the polygon and cuts its border in two points. These divide the border into two pieces, one with the corners that belong to lower neighbours and one with the others. So the lower neighbours form one piece of the ring, and $v$ is no pass.

Hence corners minus edges plus faces is $1 - 0 + 1 = 2$.
:::

:::write between proof | The lower of two summits
A landscape on a closed surface that hangs together has at least two peaks. Show without the law of this page that there is a corner at which the lower neighbours form at least two pieces, or in other words, that there is a pass.
+++ hint
Let the water *fall*. The land above the water has several pieces for some time. What happens when two of them come together?
+++
Let the water fall from above. Consider the corners above the water, together with the edges between them. When the water has passed all corners, the edges connect everything, since the surface hangs together. In the beginning only the highest corner is dry, one piece.

When a corner $v$ comes out of the water, it is joined to its higher neighbours, which are dry already. If $v$ is a peak, it has none, and the number of pieces grows by one. The surface has at least two peaks, so the number of pieces becomes at least two at some time. At the end it is one. So there is a corner $v$ at which the number of pieces sinks. It has higher neighbours in at least two different dry pieces. Two higher neighbours that are next to each other on the ring are joined by an edge, so they belong to the same dry piece. Hence the higher neighbours of $v$ form at least two pieces of the ring. Between them there are lower neighbours, and these form as many pieces.
:::
