---
id: dev.geo.triangle.turns.gallows-are-gone
title: Why do strange triangles come out equilateral?
status: draft
commission: the reading "why-strange-triangles-come-out" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.turns.gallows-are-gone/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.motions.isometry.seven-trees, dev.geo.motions.centre.impossible-brooch]
---

A letter from an island:

> Walk from the gallows to the oak, turn right by a right angle, walk as far again, and drive in a stake. Go back to the gallows, walk to the pine, turn left by a right angle, walk as far again, and drive in a second stake. The treasure lies in the middle between the stakes.

The oak is there, and the pine is there. The gallows are gone.

*Dig anyway.*

::live geo-triangle/own-treasure

:::write guess line | Write your guess
Pull the gallows about, and the treasure stays where it is. The stakes move. Why does their middle not move?
:::

## Forget the figure, follow the point

One can put coordinates on the island and calculate, and the gallows cancel. Then one knows *that* it is so. We want a reason that also tells us which other letters would work.

Do not look at the figure, look at what is done to a point. From the gallows $G$ one walks to the oak $E$ and then as far again to the right. Seen from the oak, the gallows and the stake $S$ are equally far away and at a right angle. So a quarter turn about $E$ carries $G$ to $S$. (If the gallows stand at a tree, both walks for this tree have the length $0$, and the stake is at the tree. A turn about the tree leaves it there, so this fits, too.)

:::pause
In which direction does it turn? Draw it once. And which turn carries the second stake $T$ to the gallows?
+++
Come from the south to the oak and turn right, to the east. The gallows are south of the oak and the stake is east of it. From south to east one turns against the clock. So $S$ is the image of $G$ under the quarter turn about $E$ against the clock.

At the pine $K$ one turns left. So $T$ is the image of $G$ under the quarter turn with the clock. Read backwards: *the quarter turn about $K$ against the clock carries $T$ to $G$.*
:::

And if $M$ is the middle of $S$ and $T$, half a full turn about $M$ carries $S$ to $T$. So there are three turns, all against the clock:

$$T \xrightarrow{\text{about } K, \, 90^\circ} G \xrightarrow{\text{about } E, \, 90^\circ} S \xrightarrow{\text{about } M, \, 180^\circ} T .$$

*The point $T$ has gone once around and is home again.*

## When turns cancel

What is the result of several turns, one after the other? [Every map that keeps distances](/read/dev.geo.motions.centre.impossible-brooch) has a part that is seen in the arrows. A turn by the angle $\theta$ turns every arrow by $\theta$, whatever its centre is. So a product of turns turns each arrow by the sum of the angles.

- If the sum is not a multiple of $360^\circ$, the product is again a turn, about some new centre. It leaves exactly one point in its place.
- If the sum is a multiple of $360^\circ$, no arrow is turned. The product is a shift. A shift moves all points or none.

Here $90^\circ + 90^\circ + 180^\circ = 360^\circ$. So the product is a shift. And $T$ comes home. *So nothing moves at all:* the product is the identity, for all points of the plane.

:::pause
Read this as a statement about $M$. Why does it not depend on the gallows?
+++
The half turn about $M$ undoes the two quarter turns about $K$ and $E$. So it is determined by $K$ and $E$, and so is $M$, the only point that it leaves in its place. The gallows do not occur in this sentence.
:::

So one may start anywhere: choose any point as the gallows and follow the letter. But *where* is $M$, seen from the trees?

## Two mirrors for each turn

A turn can be made from two reflections. If a line $\ell'$ comes from $\ell$ by turning about a common point by the angle $\alpha$, then the reflection in $\ell$ followed by the reflection in $\ell'$ is the turn about this point by $2\alpha$. [The picture][^mirrors] shows it: a point at the angle $\varphi$ from $\ell$ goes to $-\varphi$, and from there to $\alpha + (\alpha + \varphi) = 2\alpha + \varphi$.

[^mirrors]: ![mirrors]
  Two mirrors at the angle $\alpha$. Together they turn by $2\alpha$.

*For each turn one mirror may be chosen freely among the lines through the centre.* The other one is then determined. We use this freedom.

:::pause
Let $p, q, r$ be the corners of a triangle, in the order against the clock, with the angles $\alpha, \beta, \gamma$. Consider the turns about $p$ by $2\alpha$, about $q$ by $2\beta$ and about $r$ by $2\gamma$, all against the clock. Choose the mirrors among the three side lines. What is the product, if one first turns about $r$, then about $q$, then about $p$?
+++
The line $rp$ comes from $pq$ by turning by $\alpha$ about $p$. So the turn about $p$ is: first the mirror $pq$, then the mirror $rp$. In the same way the turn about $q$ is first $qr$, then $pq$, and the turn about $r$ is first $rp$, then $qr$. In order:

$$rp, \; qr \;\mid\; qr, \; pq \;\mid\; pq, \; rp .$$

Equal mirrors stand next to each other and cancel: $qr$ with $qr$, then $pq$ with $pq$, then $rp$ with $rp$. *Nothing is left.*
:::

So the three turns by twice the angles of a triangle cancel. We have six mirrors, and two and two are the same. The converse is what we need.

:::atom geo.shapes.three-turns | Three turns that cancel
Let $\alpha, \beta, \gamma > 0$ with $\alpha + \beta + \gamma = 180^\circ$, and let $\rho_p, \rho_q, \rho_r$ be the turns against the clock about the points $p, q, r$ by $2\alpha, 2\beta, 2\gamma$. Then $\rho_p \circ \rho_q \circ \rho_r$ is the identity if and only if

- $p = q = r$, or
- $p, q, r$ are, against the clock, the corners of a triangle with the angles $\alpha, \beta, \gamma$.
:::

(The product is read from the right: first $\rho_r$.)

:::pause
Let the product be the identity and $p \ne q$. Show that $r$ is the third corner of that triangle. You know already what the third corner does.
+++
As $\alpha + \beta < 180^\circ$, there is a point $r'$ such that $p, q, r'$ are, against the clock, the corners of a triangle with the angles $\alpha$ and $\beta$ at $p$ and $q$. Its third angle is $\gamma$. By the calculation with the mirrors the turn about $r'$ by $2\gamma$ is the inverse of $\rho_p \circ \rho_q$. By assumption the turn about $r$ by $2\gamma$ is this inverse, too. So the two turns are equal, and so are the points that they leave in their places: $r = r'$.
:::

If $p = q$, then $\rho_p \circ \rho_q$ is a turn about $p$ and not the identity, and its inverse has the same centre. So $r = p$. This is the first case. Conversely, if $p = q = r$, all three turns leave this point in its place, and their angles add up to $360^\circ$. So the product is the identity.

*Now dig.* The product $\rho_M \circ \rho_E \circ \rho_K$ is the identity, with the half angles $90^\circ$, $45^\circ$, $45^\circ$. The oak and the pine are different. So $M$, $E$, $K$ are, against the clock, the corners of a triangle with a right angle at the treasure and two equal sides. Stand in the middle between the trees, look from the oak towards the pine, turn left, and walk half the distance of the trees.

::drills products

## Triangles on the sides of a triangle

If the gallows and the two stakes are not on one line, they form a triangle. On two of its sides stand isosceles triangles with a right angle at the trees, and the treasure is the middle of the third side. Every triangle occurs in this way, if one may also [choose the trees][^trees]. This has a generalisation.

[^trees]: Call the corners $G, T, S$, against the clock. Take the centre of the square outside on $GS$ as the oak $E$ and that of the square outside on $GT$ as the pine $K$. The quarter turns against the clock about them carry $G$ to $S$ and $T$ to $G$. The trees are at different places: with one common centre the points $T, G, S$ would follow each other against the clock on a circle, a quarter turn apart, and this is the other order.

:::pause
Let $A, B, C$ be any triangle, with its corners against the clock, and let $\alpha, \beta, \gamma$ be between $0^\circ$ and $180^\circ$. Let $P, Q, R$ be the points such that the turn about $P$ by $2\alpha$ carries $C$ to $B$, the turn about $Q$ by $2\beta$ carries $A$ to $C$, and the turn about $R$ by $2\gamma$ carries $B$ to $A$, all against the clock. (If $2\alpha < 180^\circ$, then $P$ is the tip of an isosceles triangle that stands outside on $BC$. If $2\alpha = 180^\circ$, it is the middle of $BC$. If $2\alpha > 180^\circ$, it is on the same side of $BC$ as $A$.) What must be true of the angles so that something cancels?
+++
Follow $B$: it goes to $A$, to $C$ and back to $B$. If $2\alpha + 2\beta + 2\gamma$ is a multiple of $360^\circ$, the product is a shift with a fixed point, and so it is the identity. Otherwise it is a turn about $B$ and not the identity. We use the case of one full turn, $2\alpha + 2\beta + 2\gamma = 360^\circ$.
:::

:::atom geo.shapes.on-the-sides | Isosceles triangles on the sides
Let $\alpha + \beta + \gamma = 180^\circ$, all positive, and let $P, Q, R$ be these points for a triangle $A, B, C$ against the clock. Then $P, Q, R$ are, against the clock, the corners of a triangle with the angles $\alpha, \beta, \gamma$.
:::

[^sides]: ![sides]
  Tips with $120^\circ$ on the three sides of a crooked triangle. The three tips form an equilateral one.

What remains is that the three tips are not all one point. If they were, $A, B, C$ would lie on a circle around it, and one would come from $C$ to $B$, from $B$ to $A$ and from $A$ to $C$ in one full turn against the clock. Then $C, B, A$ would be the order against the clock. But we have assumed the other order.

*The triangle in the middle does not occur in the result.* It may be as crooked as it likes. [The angles of $PQR$][^sides] are half the angles of the turns.

## Napoleon

Take all three angles at the tips equal to $120^\circ$. A tip with $120^\circ$ over a side is the centre of the equilateral triangle on this side. So:

*Put equilateral triangles outside on the sides of any triangle. Their centres are the corners of an equilateral triangle.*

This is called **Napoleon's theorem**. That Napoleon Bonaparte found it is only a tradition, and there is no evidence for it.

:::pause
Somebody tries squares on all three sides and hopes for a beautiful triangle of the three centres. What do the turns say?
+++
The angles at the tips are $90^\circ$, and three quarter turns make $270^\circ$. The product carries $B$ home, but it is no shift. It is a turn about $B$. *Nothing cancels, and our proof promises nothing.* And one example shows that nothing of the kind is true: for $A = (0, 0)$, $B = (2, 0)$, $C = (0, 2)$ the centres of the squares outside are $(2, 2)$, $(-1, 1)$ and $(1, -1)$, and the squares of their distances are $10$, $10$ and $8$. With squares on two sides one needs the angle $180^\circ$ at the third one, and this is its middle. That is the treasure.
:::

::drills tips

What did the proof use? The reflections in the sides show that the turns about the corners of a triangle with the right angles cancel. For the three tips the full sum gives a shift, and this shift leaves one corner in its place. The order of the corners excludes that all tips are one point. And a turn has only one centre, so the third tip is the third corner of the triangle that we compare with. For the calculation with six mirrors one does not even need to know that the angles of a triangle add up to $180^\circ$. This calculation holds in the same words on a sphere, with reflections in great circles. But our proof of Napoleon's theorem does not carry over. On the sphere a product of turns with the full sum may be a proper turn: two half turns about axes at a right angle make a half turn about the third axis at right angles to both.

:::write whole-proof proof | Napoleon, from memory
Let $A, B, C$ be, against the clock, the corners of a triangle, and let $P, Q, R$ be the centres of the equilateral triangles put outside on $BC$, $CA$, $AB$. Show without looking back that the triangle $PQR$ is equilateral. You may use that the turns by $2\alpha, 2\beta, 2\gamma$ about the corners of a triangle with the angles $\alpha, \beta, \gamma$ cancel in the right order.
+++ hint
Which turns about $R$, $Q$, $P$ carry $B$ to $A$, $A$ to $C$ and $C$ to $B$?
+++ hint
Take the equilateral triangle on the side $PQ$ and compare its third corner with $R$.
+++
The turns by $120^\circ$ against the clock about $R$, $Q$, $P$ carry $B$ to $A$, $A$ to $C$ and $C$ to $B$. The angles have the sum $360^\circ$, so $\rho_P \circ \rho_Q \circ \rho_R$ is a shift. It leaves $B$ in its place, so it is the identity.

*Not all three points are equal.* Otherwise $A, B, C$ would lie on a circle around $P$ in the order $C, B, A$ against the clock. If two of them were equal, say $P = Q$, then $\rho_R$ would be the inverse of a turn about $P$ and $R = P$, so all would be equal. So $P \ne Q$.

Let $R'$ be the point such that $P, Q, R'$ are, against the clock, the corners of an equilateral triangle. The turns by $120^\circ$ about its corners cancel, so $\rho_{R'}$ is the inverse of $\rho_P \circ \rho_Q$. So is $\rho_R$. Equal turns have the same centre, and $R = R'$.
:::

:::recall guess
The whole way around is two quarter turns and a half turn. The angles add up to a full turn, so the way is a shift. It brings one point home, so it moves nothing. So the half turn undoes the two quarter turns, and its centre depends only on the trees. This was your guess about the treasure:
:::

Turns that cancel also show [where three towns should dig one well](/read/dev.geo.triangle.well.where-it-was), and why the [thirds of the angles of any triangle](/read/dev.geo.triangle.thirds.seven-pieces) make an equilateral one.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a construction carries a point from place to place, forget the figure and compose the moves.
- A product of turns turns each arrow by the sum of the angles. If the sum is a full turn and one point comes home, all points are at home.
- Write a turn with two mirrors, and choose them so that equal ones meet.
- If a chain of known moves and one unknown move is the identity, the known moves determine the unknown one. The point with which one began does not matter then.
:::

## Problems

:::write other-letters proof | Other letters
The gallows are gone, and other letters turn up. All angles are measured as in the first one: at the oak one turns right, at the pine left.

(a) "At the oak turn right by $60^\circ$, at the pine turn left by $60^\circ$, both times walk as far again." Is there a rule that finds one fixed point from the two stakes? Use the turn angle about the trees, not the angle by which the walker turns.

(b) "Turn right by a right angle at *both* trees." Show that the middle between the stakes now depends on the gallows, but that the arrow from the first stake to the second does not.
+++ hint
Someone who walks to a tree, turns right by $\delta$ and walks as far again has been carried by a turn about the tree by $180^\circ - \delta$.
+++
(a) If one walks to $E$, turns right by $60^\circ$ and walks as far again, then $S - E$ is the arrow $E - G$, turned by $60^\circ$ with the clock. And $E - G$ is $G - E$, turned by $180^\circ$. So $S - E$ is $G - E$, turned by $180^\circ - 60^\circ = 120^\circ$ against the clock. (This is true for $G = E$, too, where both arrows are $0$.) So $S$ is the image of $G$ under the turn by $120^\circ$ against the clock about $E$. In the same way $T$ is the image of $G$ under the turn by $120^\circ$ with the clock about $K$, and so the turn by $120^\circ$ against the clock about $K$ carries $T$ to $G$. A third turn by $120^\circ$ closes the chain: let $M$ be the point such that the turn by $120^\circ$ about $M$ against the clock carries $S$ to $T$. If $S = T$, this is $M = S$. Otherwise it is the tip of an isosceles triangle on $ST$ with the angle $120^\circ$, to the left if one looks from $S$ to $T$. Then $\rho_M \circ \rho_E \circ \rho_K$ is a shift that leaves $T$ in its place, so it is the identity, and $M, E, K$ are, against the clock, the corners of an equilateral triangle. *So the letter should say: the treasure is at the tip of the triangle with $120^\circ$ over the stakes, to the left if one looks from the first stake to the second. If the stakes are at the same place, it is there.*

(b) Now $S = \rho_E(G)$ and $T = \rho_K(G)$ with quarter turns against the clock. So $T = \rho_K\rho_E^{-1}(S)$, and $\rho_K \circ \rho_E^{-1}$ turns by $90^\circ - 90^\circ = 0$. It is a shift, and the arrow from $S$ to $T$ is always the same. If the gallows move by an arrow $v$, both stakes move by the arrow $v$, turned by $90^\circ$, and so does their middle.
:::

:::write five-middles proof | Only the middles are left
(a) Of a pentagon only the middles $m_1, \dots, m_5$ of its sides are left (in this order). Show that the pentagon can be found again, and that there is only one. (The corners may be any five points.)

(b) What happens with a quadrilateral?
+++ hint
Half a turn about the middle of a side carries one end to the other.
+++
(a) Let $\sigma_i$ be the half turn about $m_i$. If $a_1, \dots, a_5$ are the corners and $m_i$ is the middle of $a_i$ and $a_{i+1}$, with $a_6 = a_1$, then $\sigma_5\sigma_4\sigma_3\sigma_2\sigma_1$ carries $a_1$ to $a_1$. The sum of the angles is $5 \cdot 180^\circ = 900^\circ = 2 \cdot 360^\circ + 180^\circ$. So this product is a half turn, and it has exactly one fixed point. So $a_1$ must be this point, and the other corners follow. Conversely, if one starts with this point and applies the half turns one after the other, one comes home, and the $m_i$ are the middles.

To find it, take any point $x$ and its image $x'$ under the five half turns. The fixed point of a half turn is the middle of $x$ and $x'$.

(b) The product of four half turns is a shift, because $4 \cdot 180^\circ = 2 \cdot 360^\circ$. Either it moves all points, and there is no quadrilateral. Or it moves none, and *each* point of the plane can be the first corner. The product of the first two half turns is the shift by $2(m_2 - m_1)$, and that of the last two the shift by $2(m_4 - m_3)$. So there are quadrilaterals exactly if $m_2 - m_1 = m_3 - m_4$, that is, if the middles are the corners of a parallelogram, perhaps a flat one.
:::
