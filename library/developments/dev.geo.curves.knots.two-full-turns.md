---
id: dev.geo.curves.knots.two-full-turns
title: How much must a rope bend to form a knot?
status: draft
commission: the reading "what-does-knot-cost" of the inquiry "curves" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.curves.knots.two-full-turns/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.curves.turn.outer-lane]
---

Walk around a square. At each corner you turn by $90^\circ$, so by $360^\circ$ in all. Now lift one corner. The way has the corners $(0,0,0)$, $(1,0,0)$, $(1,1,0)$, $(0,1,1)$, and its four sides no longer lie in a plane. You turn by $90^\circ$, $90^\circ$, $90^\circ$ and $120^\circ$, so by more than before.

Is there a cleverer closed way through space on which one turns by less than $360^\circ$? And what if the way is to form a knot?

:::write guess line | Write your guess
By how much must one turn at least on a closed way in space? And on a knotted one?
:::

::live geo-curves/own-summits

## What is left of counting turns

A *closed polygon* in space has corners $p_1, \dots, p_n$ with $n \ge 2$ and goes from each one straight to the next and from $p_n$ back to $p_1$. Two consecutive corners are always different, also $p_n$ and $p_1$. The *outer angle* at a corner is the angle between the direction in which one arrives and the direction in which one leaves. It lies between $0$ and $\pi$. Let $K$ be the sum of the outer angles. It is called the *total curvature* of the polygon.

In the plane [a closed way without crossings makes exactly one full turn](/read/dev.geo.curves.turn.outer-lane), if the turns to the left count positive and those to the right negative, or the other way round. (We have shown this for smooth ways. At the corners of a polygon one puts small arcs instead. The direction turns by the same angle on them.)

:::pause
Put five equal squares together to a plus sign and walk around it. What is the sum of the turns with signs? What is the sum $K$ of their sizes?
+++
There are twelve corners. If one walks around to the left, eight are turns to the left and four to the right. With signs the sum is $4 \cdot 90^\circ = 360^\circ$. (In the other sense it is $-360^\circ$.) *Without signs it is $K = 12 \cdot 90^\circ = 1080^\circ$.*
:::

In space nobody can say what "left" is. The person who looks from the other side says the opposite. So only the sizes are left, and with them the idea of a direction that goes around once: a direction in space is a point of a sphere, and there a closed way can lose its turns. Even a round along the equator can be pushed up over the sphere until it shrinks to the north pole.

So the proof for the plane, which follows the angle of the direction, does not help. We need another way to see an angle.

::drills angles

## The shadow on a line

A shadow in a plane need not show the true angles. It may show a larger one or a smaller one. Go one step further and take the shadow on a *line*. That seems to destroy everything: on a line there are only two directions.

Choose a direction $e$ in space and call it "up". Now each corner has only its height. On the way through a corner one of two things happens. Either one goes on in the same sense, up or down, and the shadow turns by $0^\circ$. Or one comes from below and goes down again, or the other way round, and the shadow turns by $180^\circ$. (We leave out the few directions $e$ for which some side is level.)

:::pause
A corner has the outer angle $\alpha$. For which share of all directions $e$ does its shadow turn round? (The directions are the points of a sphere, and a share of them is a share of its area.) Try $\alpha = 0$ and $\alpha = \pi$ first, and make a guess for the rest.
+++
For $\alpha = 0$ for none, for $\alpha = \pi$ for all. *The share is $\frac\alpha\pi$.*
:::

Here is the reason. Let $u$ be the direction in which one arrives and $v$ the one in which one leaves. The shadow turns round if one of them goes up and the other one down, so if $e$ lies on different sides of the two planes that are perpendicular to $u$ and to $v$. (For $\alpha = 0$ and $\alpha = \pi$ the planes are equal, and we have the answer.) These planes cut the sphere of all directions into four pieces, like slices of an orange, and they meet at the same angle as $u$ and $v$. Turn $e$ once around the line in which the planes meet. If its shadow in the plane of $u$ and $v$ makes the angle $t$ with $u$, counted towards $v$, the signs are those of $\cos t$ and $\cos(t - \alpha)$. They are different for $-\frac\pi2 < t < \alpha - \frac\pi2$ and on the opposite side. So two opposite slices with the angle $\alpha$ belong to the directions that we look for. The area of a slice is proportional to its angle, so the two have the share $\frac{2\alpha}{2\pi}$ of the sphere.

:::figure lunes
A corner with the outer angle $\alpha$ and the sphere of all directions. The green circle is perpendicular to $u$ and the other one to $v$. For $e$ in the two shaded slices between them the corner is higher than both neighbours or lower than both.
:::

So the mean of the shadow's turn over all directions, $180^\circ \cdot \frac\alpha\pi$, is exactly the angle $\alpha$ itself. *A single shadow says almost nothing, and all together say everything.*

::drills shadow

## Counting summits

Now add up over all corners. A corner that is higher than both neighbours is a *summit* for the direction $e$, and one that is lower than both is a *valley*. Let $\mu(e)$ be the number of summits.

:::pause
How many valleys are there? How many corners turn round in the shadow?
+++
If one goes around once, summits and valleys alternate. So there are $\mu(e)$ valleys, too, *and $2\mu(e)$ corners turn round*.
:::

The mean of $2\mu(e)$ over all directions is the sum of the shares $\frac{\alpha_i}\pi$, and this is $\frac K\pi$.

:::atom geo.roads.summits | Bending counts summits
For a closed polygon in space the mean number of summits, over all directions, is $\frac K{2\pi}$.
:::

Hold the polygon in your hand in all possible ways, count the summits each time, and take the mean. This gives the total curvature in full turns, without measuring an angle.

:::pause
Why does it follow that $K \ge 2\pi$ for every closed polygon?
+++
If no side is level, a highest corner is a summit. So $\mu(e) \ge 1$ for all directions but those that we leave out. So the mean is at least $1$. *No closed way through space turns by less than $360^\circ$.*
:::

For smooth closed ways the same is true, with $\int|T'|\,ds$ in place of the sum. This was proved by Fenchel in 1929.

:::atom geo.curves.fenchel | Fenchel's theorem
Let a closed curve in space of length $L > 0$ be parametrised by arc length, with a continuous second derivative, and let it have the same direction at the end as at the start. Then its total curvature is $\int_0^L|\gamma''(s)|\,ds \ge 2\pi$.
:::

::drills summits

## What it means to undo a knot

Take a closed polygon that does not meet itself. When is it knotted? Our first idea may be: it is not knotted if it can be moved to a square without passing through itself. But this is too generous. Tie a small knot into one side of a square, and let this knotted piece shrink, always in the same form, and with it the share of the rope that it takes. At the end one point of the square is left of it. At each moment, also at the end, the way does not meet itself, and it has moved continuously to the square. That should not count.

So one asks that *the whole space* moves, as if the rope lay in clear jelly. A closed polygon is *not knotted* if there is a continuous motion $H_t$ of the whole space, $0 \le t \le 1$, that begins with $H_0$ at rest, in which each $H_t$ is continuous and has a continuous inverse, and which carries the polygon to the border of a flat square. In this motion one may pull a knot as tight as one likes. But it cannot vanish in a point, because the jelly around it cannot vanish.

## One summit is not enough for a knot

:::pause
Let $K < 4\pi$. What does the mean number of summits say about single directions?
+++
The mean is less than $2$. If there were at least two summits for all directions without a level side, the mean would be at least $2$. *So there is a direction with exactly one summit.* And then there is only one valley.
:::

Hold the polygon in this direction. Then it consists of two arms that go from the lowest corner to the highest one, and on both of them the way always leads up. So at each height strictly between them there is exactly one point on each arm. The polygon does not meet itself, so these are two different points.

:::pause
The two arms may wind around each other many times. How can one untwist them?
+++
Height by height. On each level between the ends there are just two different points. *Shift the level so that their middle comes to a fixed line, turn it so that the two points lie in a fixed plane, and stretch it until they lie on the border of a fixed square that stands on its corner.* The heights do not change, so different levels never disturb each other.
:::

:::figure untangle
A polygon with one summit. Each level between the lowest and the highest corner holds two points of it. Shift, turn and stretch each level by itself, and one gets a square.
:::

One lets the shift, the turn and the stretching grow slowly from nothing to the full amount, all levels at the same time. As they depend continuously on the height, the whole space moves continuously. At the lowest corner and at the highest one the two points come together. There one has to look more closely: near these corners both arms are straight, so the direction from one point to the other does not change at all, and the turn does not become wild. [This is worked out here.](/atom/geo.roads.knot.proof)

:::atom geo.roads.knot | A knot needs two full turns
If a closed polygon in space without crossings has $K < 4\pi$, it is not knotted. So a knotted one has $K \ge 4\pi$, that is, at least $720^\circ$.
:::

This is the theorem of Fáry and Milnor, from 1949 and 1950. Milnor was a student at the time. It is true for smooth knots as well, which we do not prove.

Is $720^\circ$ far too low? The polygon with the corners
$$\begin{gathered}(3,2,2),\ (3,3,0),\ (-1,-2,-1), \\ (1,1,3),\ (3,2,-3),\ (-3,-3,-2)\end{gathered}$$
is knotted, and its outer angles add up to about $723.7^\circ$. As three of six corners can be summits at most, the mean $\frac{723.7}{360} \approx 2.01$ says that in about 99 of 100 positions it has exactly two summits. That it cannot be undone is a different matter, for the bound says only what a knot would need. [Seen along the first axis][^axis] it gives a drawing with three crossings, like the following one of a trefoil.

The [drawing of a trefoil][^trefoil] has three crossings, and it consists of three arcs, since the lower rope is interrupted at each crossing. Give the arcs the numbers $0$, $1$, $2$. At each crossing the three arcs meet, and *twice the number of the upper one is the sum of the two lower ones modulo $3$*. [The number of such colourings stays the same](/atom/top.knots.colouring) if one changes the drawing by certain small moves, and by a theorem of Reidemeister these are enough for every motion in which the space around the rope moves along. A ring without crossings has only one arc, so it has $3$ colourings. The trefoil has at least $4$, these three with one number for all arcs and ours. *So nobody will ever undo it.*

[^axis]: Number the sides from $1$ to $6$, beginning at the first corner. Look from the side where the first coordinate is large. In the drawing side $4$ passes over side $2$, side $2$ over side $6$, and side $6$ over side $4$, and there are no other crossings. (At these three places the first coordinates differ by $\frac8{31}$, $\frac23$ and $\frac{10}{17}$. From the other side one sees the mirror image, with over and under exchanged.) On the way around one meets these three in turn, twice, and goes alternately under and over. So at each crossing all three arcs meet.

[^trefoil]: ![trefoil]
  A trefoil with its three arcs. At each crossing all three meet.

::drills knots

## The other direction

:::pause
A closed polygon has $K \ge 4\pi$. Is it knotted?
+++
No. Think of the plus sign, with $K = 1080^\circ$. It lies in a plane, and each ray from its middle meets it once. So [one can stretch the space along these rays][^rays] until it is the border of a square. *Whoever bends much need not tie a knot.* The same is true for a star with $m$ tips, and with thin tips it turns by almost $180^\circ$ at each of them. So $K$ can be as large as one likes for a simple ring.
:::

[^rays]: Let the ray in the direction $u$ meet the way at the distance $r(u)$ from the middle, and the square around the middle at the distance $q(u)$. Going from the way to the directions is a continuous map that takes each direction once, on a closed and bounded set. So its inverse is continuous, too, and so is $r$. The same holds for $q$. At the time $t$, at every height, multiply the distance from the axis through the middle in the direction $u$ by $(1 - t) + t\,\frac{q(u)}{r(u)}$. These factors are continuous and lie between two positive numbers, so the maps and their inverses are continuous, also on the axis. A star with $m$ tips has its corners at the distances $1$ and $2$ by turns, in $2m$ directions with equal angles. If $m$ grows, the turn at a tip goes to $180^\circ$.

:::write whole-proof proof | The mean of the summits
Let $P$ be a closed polygon in space with the outer angles $\alpha_1, \dots, \alpha_n$ and the sum $K$. Prove without looking back that the mean number of summits over all directions is $\frac K{2\pi}$, and that $P$ has a direction with exactly one summit if $K < 4\pi$. You may use that the area of a slice of the sphere is proportional to its angle.
+++ hint
For one corner, find the share of the directions for which it is a summit or a valley.
+++
Leave out the directions that are perpendicular to some side. They form finitely many great circles, of area $0$.

Let $u$ and $v$ be the directions of the sides before and after the corner $i$. It is a summit or a valley for $e$ exactly if $\langle u, e\rangle$ and $\langle v, e\rangle$ have different signs. For $v = u$ this never happens, and for $v = -u$ always, so the share is $0$ or $1$. Otherwise let $t$ be the angle from $u$ to the shadow of $e$ in the plane of $u$ and $v$, counted towards $v$. The signs are those of $\cos t$ and $\cos(t - \alpha_i)$. They are different exactly for $-\frac\pi2 < t < \alpha_i - \frac\pi2$ and for the opposite directions. These are two slices of the sphere with the angle $\alpha_i$. So the share is $\frac{2\alpha_i}{2\pi} = \frac{\alpha_i}\pi$.

If one goes around the polygon, the height rises and falls in turn, so there are as many valleys as summits. So $2\mu(e)$ corners are one or the other. The mean of $2\mu$ is the sum of the shares, $\sum\frac{\alpha_i}\pi = \frac K\pi$. So the mean of $\mu$ is $\frac K{2\pi}$.

If $K < 4\pi$, this mean is less than $2$. So $\mu(e) \ge 2$ cannot hold for all $e$ that we have not left out. And $\mu(e) \ge 1$, because a highest corner is a summit. So $\mu(e) = 1$ for some $e$.
:::

:::recall guess
Every closed way in space needs at least $360^\circ$, and a knotted one at least $720^\circ$. The reason is a count: a knot has at least two summits, however one holds it, as long as no side is level. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a quantity is hard to handle, write it as a mean of simple counts. Then use what is known of each count.
- If a mean is less than $2$, some value is less than $2$. For whole numbers this is much.
- Before you prove that something cannot be done, say exactly which moves are allowed. Here a knot may be pulled tight, but it may not vanish in a point.
- A bound that a knot must satisfy does not recognise a knot. The converse is a new question.
:::

## Problems

:::write four-sides proof | Four sides make no knot
(a) Show that a closed polygon with $n$ corners has $K \le 2\pi\lfloor\frac n2\rfloor$. (The bracket means: round down.)

(b) Conclude that a closed polygon without crossings with at most four corners is not knotted. Why is the bound in (a) not quite enough for this?
+++ hint
Can two neighbours both be summits? When is an outer angle equal to $\pi$?
+++
(a) If a corner is a summit, its neighbours are lower and are no summits. So at most half of the corners are summits, $\mu(e) \le \frac n2$, and as $\mu(e)$ is whole, $\mu(e) \le \lfloor\frac n2\rfloor$. The same holds for the mean $\frac K{2\pi}$.

(b) For $n = 4$ this gives only $K \le 4\pi$, and one needs $K < 4\pi$. But an outer angle $\pi$ would mean that one goes back on the same line, and then two neighbouring sides have more than a corner in common. So each angle is less than $\pi$, and $K < 4\pi$ for $n \le 4$. *So the theorem applies.*
:::

:::write leave-out proof | Leave out a corner
From a closed polygon with at least three corners one leaves out one corner and joins its two neighbours directly. (They are different points.) Show that $K$ does not become larger.
+++ hint
What happens to the number of summits for a fixed direction?
+++
Fix a direction $e$ in which no side is level, before and after. Let $q$ be the corner that is left out, between $p$ and $r$. In a round the heights form a sequence that rises and falls, and $2\mu(e)$ is the number of its changes between rising and falling. If one leaves out the value at $q$, there are two cases. If $q$ lies between $p$ and $r$ in height, nothing changes for any other corner, and $q$ was no summit and no valley. If $q$ is a summit, and for example $r$ is lower than $p$, then afterwards one goes down from $p$ to $r$. So $q$ is no longer counted as a summit, $r$ is what it was, and $p$ is a summit now if one came to it from below, and otherwise it is not. Before, $p$ was a valley in the second case and nothing in the first. *So the number of summits stays the same or falls by one.* The other cases are the same, upside down or backwards.

So $\mu$ does not grow for almost any $e$, and neither does its mean $\frac K{2\pi}$.
:::

:::write short-way proof | Gentle bends need room
A closed way in space is parametrised by arc length, with a continuous second derivative and the same direction at the end as at the start. It has nowhere a radius of curvature smaller than $1$, that is, $|\gamma''(s)| \le 1$ everywhere.

(a) How long is it at least? (b) How long is it at least if it is knotted? Use that $4\pi$ is the bound for smooth knots.

(c) Give a way for which the bound in (a) is reached.
+++ hint
Compare the integral of $|\gamma''|$ with the length.
+++
(a) By Fenchel's theorem $2\pi \le \int_0^L|\gamma''|\,ds \le L$. So the length is at least $2\pi$.

(b) In the same way $L \ge 4\pi$. (A rope with a given thickness has to satisfy one more condition. We do not ask here how much this costs.)

(c) The circle of radius $1$, run through once, has $|\gamma''| = 1$ and the length $2\pi$.
:::
