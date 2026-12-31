---
id: dev.geo.triangle.rounds.crooked-quadrilateral
title: How does one make any polygon regular?
status: draft
commission: the reading "every-polygon-regular" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.rounds.crooked-quadrilateral/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.parts.two-that-run-round, dev.geo.triangle.turns.gallows-are-gone]
---

Draw a crooked quadrilateral, without a corner that points inwards. Put a square outside on each of its four sides, and mark the centres of the squares. Then mark the middles between neighbouring centres.

*They are the corners of a square, whatever you have drawn.*

::live geo-triangle/own-rounds

:::write guess line | Write your guess
Is there something like this for five corners? What would you put on the sides?
:::

## A round

Both steps are of the same kind. In a *round* one puts on each side an isosceles triangle, always with the same angle at the tip, and the tips are the new corners. The centre of a square is the tip of a triangle with the angle $90^\circ$. The middle of a side is the "tip" of a flat triangle with the angle $180^\circ$.

Let $n \ge 3$ be the number of corners and $\zeta = e^{2\pi i/n}$, the turn by the $n$-th part of a full turn. The polygon is a list $z_0, z_1, \dots, z_{n-1}$ of complex numbers, and after $z_{n-1}$ comes $z_0$ again. A round has a number $k$ with $1 \le k < n$. The new corner $w_j$ is the point about which the turn by $k$ times $\frac{360^\circ}n$, against the clock, carries $z_j$ to $z_{j+1}$. For $2k \le n$ this is also the angle at the tip. For $2k > n$ the angle at the tip is the rest, $360^\circ$ minus the turn, and the tip is on the other side. (If a side is only a point, the tip is this point.)

:::pause
Write this as an equation and solve it for $w_j$. Which $k$ belongs to the squares outside, if $n = 4$ and the corners run against the clock?
+++
$z_{j+1} - w_j = \zeta^k(z_j - w_j)$, so $w_j = \dfrac{z_{j+1} - \zeta^kz_j}{1 - \zeta^k}$, since $\zeta^k \ne 1$.

If one walks around a polygon without inward corners against the clock, the outside is on the right of each side. The turn about a point on the right that carries $z_j$ forwards to $z_{j+1}$ runs *with* the clock, by $90^\circ$. This is $270^\circ$ against the clock. So $k = 3$. For $k = 1$ each square stands on the left of its side, where the quadrilateral is, and $k = 2$ gives the middles.
:::

:::pause
Let $z = (0,\ 4,\ 6 + 4i,\ 2i)$. Compute the round with $k = 3$, that is $w_j = \frac{z_{j+1} + iz_j}{1 + i}$, and then the middles.
+++
$w = (2 - 2i,\ 7 + i,\ 2 + 6i,\ -1 + i)$. The middles are $\frac12(9 - i)$, $\frac12(9 + 7i)$, $\frac12(1 + 7i)$, $\frac12(1 - i)$. This is a square with the side $4$.
:::

After the first round we do not have a square yet. But the diagonals of $w$ are $w_2 - w_0 = 8i$ and $w_3 - w_1 = -8$, equally long and perpendicular. (This is the theorem of van Aubel.) So the polygon does not simply become "a little more regular" in each round. In this example two rounds of squares do not give a square, and two rounds of middles do not either. Try it.

::drills rounds

## Take the polygon apart

A triangle was [the sum of its centroid and two equilateral triangles](/read/dev.geo.triangle.parts.two-that-run-round). A polygon with $n$ corners has $n$ parts. For $l = 0, 1, \dots, n - 1$ let $e_l$ be the polygon with the corners

$$1,\ \zeta^l,\ \zeta^{2l},\ \dots,\ \zeta^{(n-1)l} .$$

:::pause
Draw $e_0, e_1, e_2, e_3$ for $n = 4$.
+++
$e_0 = (1, 1, 1, 1)$ is one point. $e_1 = (1, i, -1, -i)$ is a square against the clock, and $e_3 = (1, -i, -1, i)$ is the same square with the clock. $e_2 = (1, -1, 1, -1)$ goes forwards and backwards between two points.
:::

[^parts]: ![parts]
  The four parts of a quadrilateral.

Each polygon with $n$ corners can be written in exactly one way as $c_0e_0 + c_1e_1 + \dots + c_{n-1}e_{n-1}$ with complex numbers $c_l$. (This is [the Fourier transform](/atom/ana.finfourier.transform) for the group $\mathbb Z/n$. The number $c_l$ is the mean of the numbers $z_j\zeta^{-lj}$.) In particular $c_0$ is the mean of the corners. [Four parts belong to a quadrilateral.][^parts]

What does a round do to a part?

:::pause
Each corner of $e_l$ is $\zeta^l$ times the one before. Put this into the formula for $w_j$.
+++
$w_j = \dfrac{\zeta^l - \zeta^k}{1 - \zeta^k}\,z_j$. The part $e_l$ is only multiplied by a number, $\lambda_{k,l} = \frac{\zeta^l - \zeta^k}{1 - \zeta^k}$.
:::

And now look at the numerator. If $l = k$, it is $0$.

*The round with the number $k$ deletes the part with the number $k$.* It leaves the mean alone, because $\lambda_{k,0} = 1$. The other parts it turns and stretches, but it does not mix them. [This is no accident.][^shift]

[^shift]: If one begins to count one corner later, $e_l$ is multiplied by $\zeta^l$. The numbers $\zeta^l$ are different, so only the multiples of $e_l$ are multiplied by $\zeta^l$ in this way. Take a rule that respects sums and complex multiples and does the same at each corner. It carries $e_l$ to a list that is again multiplied by $\zeta^l$, so to a multiple of $e_l$. For complex multiples this is needed: the mirror $z \mapsto \bar z$ respects sums and treats all corners alike, and it carries $e_1$ to $e_{n-1}$.

:::pause
Which rounds are enough, whatever the polygon is, so that only the mean and the part $e_1$ remain? Does their order matter?
+++
The rounds with $k = 2, 3, \dots, n - 1$, each once. These are $n - 2$ rounds. The order does not matter, because each part is multiplied by all the numbers, and numbers may be multiplied in any order.
:::

:::atom geo.shapes.polygons | Every polygon becomes regular
Let $n \ge 3$ and $1 \le m \le n - 1$. Apply to a polygon with $n$ corners all the rounds with the numbers $1, \dots, n - 1$ except $m$, each once and in any order. The result is the polygon with the corners

$$g + C\zeta^{mj} \qquad (j = 0, \dots, n - 1),$$

where $g$ is the mean of the corners and $C$ is a complex number that does not depend on the order. For $m = 1$ and $m = n - 1$ this is a regular polygon with $n$ corners, or a single point.
:::

For $n = 3$ one round is enough, $k = 2$. This is [Napoleon's theorem](/read/dev.geo.triangle.turns.gallows-are-gone). For $n = 4$ there are two rounds, squares and middles, and one may begin with the middles. For $n = 5$ there are three, with the turns $144^\circ$, $216^\circ$ and $288^\circ$ about the tips. (A turn by $216^\circ$ against the clock is a turn by $144^\circ$ with the clock. So these triangles have the angle $144^\circ$, too, but they stand on the other side.)

::drills parts

## When only a point is left

What if $C = 0$? The result is then the mean, taken $n$ times. Now $C$ is $c_m$ times the numbers $\lambda_{k,m}$ for all $k \ne m$ from $1$ to $n - 1$. None of these is $0$, because $\zeta^k \ne \zeta^m$. So $C = 0$ means $c_m = 0$. *A single point remains exactly if the part that one wanted to keep was never there.*

:::pause
Find a quadrilateral that becomes a point if one does the rounds $k = 3$ and $k = 2$.
+++
For instance $e_3 = (1, -i, -1, i)$, a square that runs with the clock. Its "outside" squares with $k = 3$ stand inside, and all four centres are at $0$.
:::

So do we really get a square at the beginning, or can it be a point? The quadrilateral there had no corner that points inwards, and we name its corners against the clock.

:::pause
The area of such a quadrilateral, with its sign, is $\frac12\operatorname{Im}(\bar dh)$ with the diagonals $d = z_2 - z_0$ and $h = z_3 - z_1$. Write $4c_1$ with $d$ and $h$. Why is it not $0$?
+++
$4c_1 = z_0 - iz_1 - z_2 + iz_3 = -d + ih$. If this were $0$, then $h = -id$, and the area would be $\frac12\operatorname{Im}(-i|d|^2) = -\frac12|d|^2 \le 0$. But the area is positive, because the corners run against the clock.
:::

So the promise holds. For a triangle that runs against the clock $c_1 \ne 0$, too, because $|Q| > |P|$.

:::write whole-proof proof | Squares and middles, from memory
Let $z_0, z_1, z_2, z_3$ be any four complex numbers. Put $w_j = \frac{z_{j+1} + iz_j}{1 + i}$ and then $v_j = \frac12(w_j + w_{j+1})$, where the indices are taken modulo $4$. Show without looking back that $v_0, v_1, v_2, v_3$ are the corners of a square against the clock or all equal. You may use that each list of four numbers is a sum of multiples of the lists $e_l = (1, i^l, i^{2l}, i^{3l})$ for $l = 0, 1, 2, 3$.
+++ hint
What do the two steps do to one list $e_l$?
+++
Both steps are linear. So it is enough to know what they do to $e_l$, in which each number is $i^l$ times the one before. The first step multiplies $e_l$ by $\frac{i^l + i}{1 + i}$. This is $0$ for $l = 3$, since $i^3 = -i$, and $1$ for $l = 0$. The second step multiplies $e_l$ by $\frac{1 + i^l}2$. This is $0$ for $l = 2$ and $1$ for $l = 0$.

Let $z = c_0e_0 + c_1e_1 + c_2e_2 + c_3e_3$. Then $v = c_0e_0 + Ce_1$ with $C = c_1 \cdot \frac{2i}{1 + i} \cdot \frac{1 + i}2 = ic_1$. So $v_j = c_0 + Ci^j$. If $C \ne 0$, these are the corners of a square around $c_0$, against the clock. If $C = 0$, all four are equal to $c_0$.
:::

:::recall guess
For five corners there are three rounds, with isosceles triangles on the sides. After them the pentagon is regular, or only a point. This was your guess about five corners:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a rule respects sums and complex multiples and treats all corners alike, take the polygon apart into pieces that the rule only multiplies by a number.
- A step that makes one of these numbers $0$ deletes a piece. To get what one wants, delete everything else.
- Steps that only multiply the pieces may be done in any order.
- Do not expect that each step brings one nearer to the aim. After the first round the quadrilateral does not look more regular.
:::

## Problems

::problem x.geo.shapes.parallelogram

:::write middles-again proof | Middles, again and again
Take a polygon with $n$ corners, replace it by the middles of its sides, and do this again and again.

(a) Which numbers multiply the parts in one step? How large is the absolute value of the number for the part $e_l$?

(b) Show that the polygon shrinks to its mean.

(c) Let $n = 5$. Which parts shrink most slowly? What does a pentagon look like after many steps, if one enlarges it?
+++ hint
The middle is $\frac12(z_j + z_{j+1})$. This works for every $n$, also if $n$ is odd.
+++ hint
$|1 + e^{i\theta}| = 2|\cos\frac\theta2|$.
+++
(a) In $e_l$ the next corner is $\zeta^l$ times the last one. So the number is $\frac{1 + \zeta^l}2$, with the absolute value $|\cos\frac{\pi l}n|$.

(b) For $l = 0$ the number is $1$, so the mean stays. For $1 \le l \le n - 1$ we have $0 < \frac{\pi l}n < \pi$, so $|\cos\frac{\pi l}n| < 1$. After $s$ steps the part $c_le_l$ has been multiplied by the $s$-th power of a number with an absolute value below $1$. So it tends to $0$, and what remains is the mean.

(c) $|\cos\frac{\pi l}5|$ is $\cos 36^\circ \approx 0.81$ for $l = 1$ and $l = 4$, and $\cos 72^\circ \approx 0.31$ for $l = 2$ and $l = 3$. So the parts $e_1$ and $e_4$ shrink most slowly. Let $r = \cos36^\circ$ and $t = \cos72^\circ$. Subtract the mean and divide by $r^s$ after $s$ steps.

If $c_1$ and $c_4$ are not both $0$, the enlarged pentagon is a sum $c_1'e_1 + c_4'e_4$ with $|c_1'| = |c_1|$ and $|c_4'| = |c_4|$, up to an error of at most $(|c_2| + |c_3|)\bigl(\frac tr\bigr)^s$ at each corner. The corners of the sum are $Qz + P\bar z$ for the fifth roots of unity $z$. So the sum is an affine image of a regular pentagon, with its corners on an ellipse, or on a segment if both parts are equally large. To see this, write $Q = Ae^{i\sigma}$ and $P = Be^{i\tau}$ with $A, B \ge 0$, and $z = e^{i\theta}$. With $u = \theta + \frac{\sigma - \tau}2$ we get $Qz + P\bar z = e^{i(\sigma + \tau)/2}\bigl((A + B)\cos u + i(A - B)\sin u\bigr)$. The enlarged pentagon comes as close to such pentagons as one likes.

If $c_1 = c_4 = 0$, only $e_2$ and $e_3$ are there, and one divides by $t^s$. Then the corners are exactly $c_2'z^2 + c_3'\bar z^2$. This is an affine image of the star with five points, or a flat one if both parts are equally large, by the same formula with $z^2$ in the place of $z$. If $c_2$ and $c_3$ are $0$, too, the pentagon was one point from the beginning.
:::
