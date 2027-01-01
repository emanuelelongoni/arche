---
id: dev.geo.triangle.arcs.ring-and-coin
title: How are the circles of a triangle placed?
status: draft
commission: the reading "how-circles-placed" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.arcs.ring-and-coin/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.line.three-coins, dev.geo.triangle.parts.two-that-run-round, dev.geo.motions.right-angle.squared-paper]
---

A ring has the radius $8$. A coin with the radius $3$ lies in it. You want a triangle with its three corners on the ring that fits closely around the coin, so that each side touches it.

Where must the coin lie?

::live geo-triangle/own-ring

:::write guess line | Write your guess
Is there one place for the coin, or are there several, or a whole circle of them? And what about a coin with the radius $5$?
:::

## On the circle the mirror image is the inverse

A triangle has two circles of its own. The *circumcircle* goes through its corners. The *incircle* touches its sides from inside, and its centre, the **incentre**, is the common point of the three bisectors of the angles. Their centres are easy to define and hard to compare. The circumcentre knows only the corners. The incentre knows the angles.

So we need a good way to speak of angles on a circle. Take the circumcircle as the unit circle, with its centre at $0$, and the corners as [complex numbers](/read/dev.geo.triangle.parts.two-that-run-round) $a$, $b$, $c$ with the absolute value $1$. For such numbers $\bar x = \frac1x$. This is a small thing, and it is everything that we need.

:::pause
Let $x \ne y$ be on the unit circle. Two chords are parallel or perpendicular if the quotient of their arrows is real or a real multiple of $i$. Compute $\frac{x - y}{\overline{x - y}}$.
+++
$\overline{x - y} = \frac1x - \frac1y = -\frac{x - y}{xy}$. So the quotient is $-xy$. *The direction of a chord is known from the product of its ends.*
:::

:::atom geo.shapes.chords | Directions of chords
Let $x \ne y$ and $z \ne w$ be complex numbers of absolute value $1$. The chords $xy$ and $zw$ are parallel (or on one line) if and only if $xy = zw$, and perpendicular if and only if $xy = -zw$.

Let $a, b, c$ be three different points of the circle. If $\theta$ is the angle by which one must turn the arrow from $a$ to $b$, against the clock, to give it the direction of the arrow from $a$ to $c$, then $\frac cb = e^{2i\theta}$.
:::

The second part follows in the same way: the number $\frac{c - a}{b - a}$ divided by its mirror image is $\frac{-ca}{-ba} = \frac cb$. *From the circle one sees a chord under half the angle under which one sees it from the centre.* (From a point of the shorter arc one must take the other angle at the centre, that is, $360^\circ$ minus the first one.) So a triangle with the circumradius $R$ and the angle $A$ at $a$ has the opposite side $2R\sin A$.

::drills chords

## Halve the arcs

The bisector at $a$ halves the angle under which one sees $b$ and $c$. By the theorem on angles it also halves the arc. So it goes through the point $m_a$ in the middle of the arc from $b$ to $c$ that does not contain $a$. In the same way there are $m_b$ and $m_c$, and

$$m_a^2 = bc, \qquad m_b^2 = ca, \qquad m_c^2 = ab .$$

*To halve an arc is to take a square root.* Each number of the unit circle has two square roots, and one has to be careful with the signs.

:::pause
Let $a = e^{i\alpha}$, $b = e^{i\beta}$, $c = e^{i\gamma}$ with $\alpha < \beta < \gamma < \alpha + 2\pi$. Find the three middles of the arcs. What is their product?
+++
$m_c = e^{i(\alpha + \beta)/2}$ and $m_a = e^{i(\beta + \gamma)/2}$. The arc from $c$ to $a$ goes on to $\alpha + 2\pi$, so $m_b = e^{i(\gamma + \alpha + 2\pi)/2} = -e^{i(\gamma + \alpha)/2}$. The product is $-e^{i(\alpha + \beta + \gamma)} = -abc$. *The minus sign comes from going once around.*
:::

Now look at the triangle $m_am_bm_c$. Is the line $am_a$ something special in it?

:::pause
Compare the products of the ends of the chords $am_a$ and $m_bm_c$. Use $m_am_bm_c = -abc$ and $m_a^2 = bc$.
+++
$m_bm_c = -\frac{abc}{m_a} = -\frac{a\,m_a^2}{m_a} = -a\,m_a$. So the chords are perpendicular. *The bisector at $a$ is an altitude of the triangle $m_am_bm_c$.*
:::

[^arcs]: ![arcs]
  The bisectors of the triangle are the altitudes of the triangle of the middles of the arcs.

The same holds for the two others. The incentre is the common point of the bisectors, so it is [the orthocentre of the triangle of the middles][^arcs]. And [the orthocentre is easy](/read/dev.geo.triangle.line.three-coins): if the circumcentre is $0$, it is the sum of the corners.

:::atom geo.shapes.arcs | The incentre is a sum
Let $a, b, c$ be three different points of the unit circle, and let $m_a, m_b, m_c$ be the middles of the arcs. The incentre is

$$j = m_a + m_b + m_c .$$

The points $b$, $c$ and $j$ have the same distance from $m_a$. The point $2m_a - j$ is the excentre opposite to $a$: the centre of the circle that touches the side $bc$ from outside and the two other side lines.
:::

*The difficult centre of one triangle is the easy centre of another one.*

The equal distances one can compute. Take the square roots $u = e^{i\alpha/2}$, $v = -e^{i\beta/2}$, $w = e^{i\gamma/2}$ of $a, b, c$, with the angles from above. Then $m_a = -vw$, $m_b = -wu$ and $m_c = -uv$, all three at once. So one has $j = -(uv + vw + wu)$, and

$$\begin{gathered}
|m_a - j| = |uv + wu| = |v + w|, \\[2pt]
|m_a - b| = |vw + v^2| = |v + w| .
\end{gathered}$$

## Cut a chord in two ways

Let the circumradius be $R$ again, and let $O$ be the circumcentre, $I$ the incentre and $r$ the radius of the incircle. The bisector at the corner $A$ is a chord from $A$ through $I$ to the middle $M$ of the arc. The incentre cuts it into two pieces.

:::pause
Let $P$ be a point inside a circle with the centre $O$ and the radius $R$, on a chord. What is the product of the two pieces of the chord? Use the middle of the chord.
+++
Let the half chord be $h$ and let $x$ be the distance of $P$ from the middle $N$ of the chord. The pieces are $h + x$ and $h - x$, with the product $h^2 - x^2$. And $|ON|^2 = R^2 - h^2$, $|OP|^2 = R^2 - h^2 + x^2$. So the product is $R^2 - |OP|^2$. *It does not depend on the chord.*
:::

So $|AI| \cdot |IM| = R^2 - |OI|^2$. This contains the distance that we are looking for. Now a second way to compute the same product. Let $\alpha$ be the angle at $A$.

:::pause
Find $|AI|$ from the radius $r$. Find $|IM|$ from the equal distances and the length of a chord.
+++
The perpendicular from $I$ to the side $AB$ has the length $r$, and the angle at $A$ is $\frac\alpha2$. So $r = |AI|\sin\frac\alpha2$. And $|IM| = |BM|$. The chord $BM$ is seen from $A$ under the angle $\frac\alpha2$. So its length is $2R\sin\frac\alpha2$. In the product the sine cancels: $|AI| \cdot |IM| = 2Rr$.
:::

:::atom geo.shapes.radii | Two radii know the distance
In each triangle $|OI|^2 = R^2 - 2Rr$. For given numbers $R, r > 0$ there is a triangle with the circumradius $R$ and the inradius $r$ if and only if $R \ge 2r$.
:::

Euler published this formula in 1767, and William Chapple had already found it in 1746. For the ring and the coin it gives $64 - 48 = 16$. *The centre of the coin must lie exactly $4$ from the centre of the ring.*

A square is never negative. So $R \ge 2r$ in every triangle, and the coin with the radius $5$ has no place at all, although it lies easily in the ring. It needs a ring with a radius of at least $10$. If $R = 2r$, then $O = I$, and all three sides have the distance $r$ from the centre $O$ of the ring. So each has the length $2\sqrt{R^2 - r^2}$, and the triangle is equilateral.

:::pause
Now the converse. Let $R \ge 2r > 0$. Construct a triangle with two equal sides. Put $A = (0, R)$ at the top of the ring, the coin at $J = (0, -d)$ with $d = \sqrt{R^2 - 2Rr}$, and draw the third side as the level line that touches the coin from below. What has to be shown?
+++
The line has the height $-d - r$. It meets the ring in $B$ and $C$, because $d + r < R$: we have $(R - r)^2 - d^2 = r^2 > 0$. The middle of the lower arc is $M = (0, -R)$. The incentre of the triangle $ABC$ is on the segment $AM$, at the distance $|BM|$ from $M$. So one has to show $|BM| = |JM| = R - d$. A point $(x, y)$ of the ring has from $M$ the distance with the square $x^2 + (y + R)^2 = 2R(R + y)$. So $|BM|^2 = 2R(R - d - r) = 2R^2 - 2Rd - 2Rr = R^2 - 2Rd + d^2 = (R - d)^2$.
:::

If $R > 2r$ and one takes $-d$ instead of $d$, one gets [a second triangle][^two] with two equal sides. (For $R = 2r$ we have $d = 0$, and it is the same one.) For the ring and the coin the sides are in the ratio $2 : 2 : 1$ and $2 : 2 : 3$.

[^two]: ![two]
  Ring $8$, coin $3$, distance $4$. Two of the triangles that fit.

The tool shows more: if the coin lies at the right distance, *every* point of the ring is a corner of such a triangle. This is no longer a statement on one triangle, and [it has a proof of another kind](/read/dev.geo.conics.triangles.five-tangents).

::drills radii

## A square appears

The orthocentre, the centroid and the circle of the nine points came from sums of the corners. The incentre comes from square roots. Do the two worlds have anything to do with each other?

Take $R = 1$ and the roots $u, v, w$ from above. The centre of the circle of the nine points is $n = \frac{a + b + c}2 = \frac{u^2 + v^2 + w^2}2$, and its radius is $\frac12$.

:::pause
Compute $n - j$, with $j = -(uv + vw + wu)$.
+++
$n - j = \frac{u^2 + v^2 + w^2 + 2uv + 2vw + 2wu}2 = \frac{(u + v + w)^2}2$.
:::

So $|n - j| = \frac12|u + v + w|^2$. And $|u + v + w| = |j|$, because on the unit circle $\overline{u + v + w} = \frac1u + \frac1v + \frac1w = \frac{uv + vw + wu}{uvw}$. By the formula for the distance $|j|^2 = 1 - 2r$. Together

$$|n - j| = \tfrac12(1 - 2r) = \tfrac12 - r .$$

*The distance of the centres is the difference of the radii.* If two circles are not equal and this holds, they touch, and the smaller one is inside.

:::atom geo.triangles.feuerbach | Feuerbach's theorem
In each triangle that is not equilateral the incircle lies inside the circle of the nine points and touches it in exactly one point. The three excircles touch the circle of the nine points from outside.
:::

For the excircles one changes the sign of one root, say of $u$. Then $j$ becomes $uv + wu - vw = 2m_a - j$, and this is the excentre $j_a$ opposite to $a$. The centre $n$ stays, because it contains only the squares. So $|n - j_a| = \frac12|j_a|^2$, as before. Now $j_a$ lies outside the circle, on the line from $a$ through $m_a$ and beyond $m_a$. Let $r_a$ be the radius of the excircle. The distance from $a$ to $j_a$ is $r_a$ divided by $\sin\frac\alpha2$, where $\alpha$ is again the angle at the corner $a$. The distance from $m_a$ to $j_a$ is that from $m_a$ to $j$, so it is $2\sin\frac\alpha2$. The product is $2r_a$.

:::pause
For a point $P$ outside the circle, on the line of a chord, what is the product of its distances from the two ends of the chord?
+++
With the half chord $h$ and the distance $x > h$ from the middle of the chord it is $(x + h)(x - h) = x^2 - h^2$, and this is $|OP|^2 - R^2$.
:::

So $|j_a|^2 = 1 + 2r_a$, and $|n - j_a| = \frac12 + r_a$. This is the sum of the radii, and the circles touch from outside.

Karl Wilhelm Feuerbach found this in 1822 by computing the distances from the sides. In the triangle with the sides $13, 14, 15$ the altitude to the side $14$ is $12$, and it cuts this side into $5$ and $9$. So the area is $84$. The inradius is the area divided by half the sum of the sides, $\frac{84}{21} = 4$. The circumradius is $\frac{13 \cdot 14 \cdot 15}{4 \cdot 84} = \frac{65}8$. So the two circles have the radii $\frac{65}{16}$ and $4$, and their centres are $\frac1{16}$ apart. In a small drawing they look like one circle.

::drills touching

:::write whole-proof proof | The distance, from memory
A triangle $ABC$ has the circumcentre $O$, the circumradius $R$, the incentre $I$ and the inradius $r$. The line $AI$ meets the circumcircle a second time in $M$. You may use that $|IM| = |BM|$. Show without looking back that $|OI|^2 = R^2 - 2Rr$.
+++ hint
Compute the product $|AI| \cdot |IM|$ in two ways.
+++
The incentre is inside the triangle, so it is inside the circle and between $A$ and $M$. Let $N$ be the middle of the chord $AM$, $h = |AN|$ and $x = |NI|$. Then $|AI| \cdot |IM| = (h + x)(h - x) = h^2 - x^2$. As $ON$ is perpendicular to the chord (or $O = N$), $|ON|^2 = R^2 - h^2$ and $|OI|^2 = R^2 - h^2 + x^2$. So $|AI| \cdot |IM| = R^2 - |OI|^2$.

Let $\alpha$ be the angle at $A$. The perpendicular from $I$ to $AB$ has the length $r$, so $r = |AI|\sin\frac\alpha2$. The chord $BM$ is seen from $A$ under the angle $\frac\alpha2$, so $|BM| = 2R\sin\frac\alpha2$. So $|AI| \cdot |IM| = \frac r{\sin\frac\alpha2} \cdot 2R\sin\frac\alpha2 = 2Rr$. Together this is the claim.
:::

:::recall guess
The coin with the radius $3$ may lie anywhere at the distance $4$ from the centre of the ring, on a whole circle of places. The coin with the radius $5$ has no place. This was your guess about the coin:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On the unit circle the mirror image of a number is its inverse. So questions on directions of chords become questions on products.
- If a point is hard to reach, look for a triangle in which it is easy. The incentre is the orthocentre of the middles of the arcs.
- Compute one quantity in two ways, one that contains what you know and one that contains what you want.
- Two different circles touch exactly if the distance of their centres is the sum or the difference of the radii. So a theorem on touching is a calculation of one length.
:::

## Problems

::problem x.geo.triangles.two-radii

::problem x.geo.shapes.excentres
