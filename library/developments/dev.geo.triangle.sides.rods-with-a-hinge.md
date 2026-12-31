---
id: dev.geo.triangle.sides.rods-with-a-hinge
title: What do the three sides know?
status: draft
commission: the reading "three-sides" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.sides.rods-with-a-hinge/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.motions.isometry.seven-trees]
---

Two rods of length $5$ are joined by a hinge. Open them until the free ends are $6$ apart, and stretch a thread between the ends. The triangle has the area $12$.

Open them further, until the ends are $8$ apart. The area is $12$ again.

::live geo-triangle/own-hinge

:::write guess line | Write your guess
Two sides do not know the area of a triangle, as the hinge shows. Do all three sides know it? And at which opening is the area largest?
:::

## The same two halves

:::pause
Why is the area $12$ both times? Cut each of the two triangles along [its axis][^halves].
+++
The first triangle has the base $6$. Half of it is $3$, and the height is $\sqrt{25 - 9} = 4$. The second one has the base $8$. Half of it is $4$, and the height is $\sqrt{25 - 16} = 3$. Both consist of two right triangles with the sides $3$, $4$, $5$. They are only put together in another way.
:::

[^halves]: ![halves]
  Four copies of one right triangle. Two of them make each triangle.

So the area does not simply grow while the hinge opens. It grows, reaches its largest value, and falls to $0$ when the rods lie in one line.

The three sides together are another matter. [Two triangles with the same three sides](/read/dev.geo.motions.isometry.seven-trees) can be laid on each other, if one may also turn them over. So everything that stays the same under such moves is determined by the three sides: the angles, the altitudes, and the area. *Determined* does not yet mean that we can compute it. How does one get from three lengths to an area?

## Two squares with a known sum

Put the corner between the sides $a$ and $b$ at $0$, and let $u$ and $v$ be the arrows from there to the two other corners. So $|u| = a$, $|v| = b$ and $|u - v| = c$. Two numbers belong to the arrows, and each one is known for something:

$$\langle u, v\rangle = u_1v_1 + u_2v_2, \qquad \det(u, v) = u_1v_2 - u_2v_1 .$$

*The first one is a matter of lengths.* If one multiplies out $|u - v|^2$, one finds $c^2 = a^2 + b^2 - 2\langle u, v\rangle$. *The second one is a matter of area.* The vector $n = \frac1a(-u_2, u_1)$ has the length $1$ and is perpendicular to $u$. So the height of the triangle over the side $u$ is $|\langle n, v\rangle| = \frac{|\det(u, v)|}a$. If $F$ is the area of the triangle, then $2F = |\det(u, v)|$.

:::pause
We know the first number and want the second. Compute the sum of their squares.
+++
$(u_1v_1 + u_2v_2)^2 + (u_1v_2 - u_2v_1)^2$. The mixed terms $2u_1v_1u_2v_2$ cancel, and what is left is $u_1^2v_1^2 + u_2^2v_2^2 + u_1^2v_2^2 + u_2^2v_1^2 = (u_1^2 + u_2^2)(v_1^2 + v_2^2)$. So

$$\langle u, v\rangle^2 + \det(u, v)^2 = |u|^2|v|^2 .$$
:::

Multiply by $4$ and insert $2\langle u, v\rangle = a^2 + b^2 - c^2$ and $\det(u, v)^2 = 4F^2$:

$$16F^2 = 4a^2b^2 - (a^2 + b^2 - c^2)^2 .$$

This is a formula, and it explains the hinge. The rods $a$ and $b$ are fixed. The area is largest if the square that is taken away is $0$, that is, for $c^2 = a^2 + b^2$. *Then the angle is right.* And two openings $c$ and $c'$ give the same area if the two brackets differ only in their sign. For the rods of length $5$ the bracket is $50 - 36 = 14$ in the one case and $50 - 64 = -14$ in the other.

## Which side was first?

The formula has a blemish. The area does not know from which corner we started, but the formula treats $c$ in another way than $a$ and $b$. If the result is the same for all three corners, there should be a way to write it in which nobody can see the difference.

:::pause
The right side is a difference of two squares, $X^2 - Y^2 = (X + Y)(X - Y)$. Factor it. Then look at each factor again.
+++
$X + Y = 2ab + a^2 + b^2 - c^2 = (a + b)^2 - c^2$, and $X - Y = 2ab - a^2 - b^2 + c^2 = c^2 - (a - b)^2$. Both are differences of squares again. So

$$16F^2 = (a + b + c)(a + b - c)(c + a - b)(c - a + b) .$$
:::

*Now the three sides have equal rights.* With half the perimeter $s = \frac{a + b + c}2$ the four factors are $2s$, $2(s - c)$, $2(s - b)$ and $2(s - a)$, and the powers of two cancel.

:::atom geo.plane.heron | Heron's formula
Let a triangle in the plane have the sides $a, b, c$ and the area $F$, and let $s = \frac{a + b + c}2$. Then

$$F^2 = s(s - a)(s - b)(s - c) .$$
:::

Heron of Alexandria proved it almost two thousand years ago. For the sides $13$, $14$, $15$ it gives $s = 21$ and $F^2 = 21 \cdot 8 \cdot 7 \cdot 6 = 7056 = 84^2$. So the altitude on the side $14$ is $\frac{2 \cdot 84}{14} = 12$, and it cuts this side into $5$ and $9$.

::drills heron

## Which three numbers?

Not every three positive numbers are the sides of a triangle. With $1$, $1$ and $3$ the thread is too long for the rods. Write

$$D = (a + b + c)(-a + b + c)(a - b + c)(a + b - c) .$$

In a triangle this is $16F^2$, so it is positive. Is the converse true? Heron's formula cannot tell, since it begins with "Let a triangle be given". And there is a reason to be careful. *A product of four factors is also positive if two of them are negative and the other two positive.*

:::pause
Can two of the three factors $-a + b + c$, $a - b + c$, $a + b - c$ be negative at the same time, if $a, b, c > 0$?
+++
No. Then their sum would be negative. But the sum of two of them is $2a$, $2b$ or $2c$.
:::

So if $D > 0$, then all three factors are positive. This says that each of the three numbers is smaller than the sum of the two others. Now one has to *build* the triangle.

:::pause
Put $A = (0, 0)$ and $B = (c, 0)$. Where must $C = (p, q)$ be, if $|AC| = b$ and $|BC| = a$? Where do you need $D > 0$?
+++
From $p^2 + q^2 = b^2$ and $(p - c)^2 + q^2 = a^2$ one gets $p = \frac{b^2 + c^2 - a^2}{2c}$ by subtraction. Then $q^2 = b^2 - p^2 = \frac{4b^2c^2 - (b^2 + c^2 - a^2)^2}{4c^2}$. The numerator is $D$, by the same two factorisations as before. So there is such a real number $q$ exactly if $D \ge 0$, namely $q = \frac{\sqrt D}{2c}$ or $q = -\frac{\sqrt D}{2c}$. With these $p$ and $q$ both equations hold. The three points are not on one line exactly if $D > 0$, and then there are two places for $C$, above and below the line $AB$. For the construction one of them is enough.
:::

:::atom geo.shapes.from-sides | One product decides
Let $a, b, c > 0$. There is a triangle in the plane with the sides $a, b, c$ if and only if $D > 0$.
:::

*So the number $D$, which is $16F^2$ in a triangle, also says whether there is a triangle at all.* If $D = 0$, the three points are on one line. If $D < 0$, two rods cannot reach each other, or one is too long.

::drills which-numbers

## A fence of given length

A fence has the length $p$ and is to enclose a triangle. How large can the area be? By the formula

$$16F^2 = p \cdot (p - 2a)(p - 2b)(p - 2c) .$$

The first factor is given. The three others are positive.

:::pause
What is the sum of the three factors in brackets? How large can their product be?
+++
The sum is $3p - 2(a + b + c) = p$. The [geometric mean][^means] of positive numbers is at most their arithmetic mean, with equality only if all are equal. So the product is at most $\left(\frac p3\right)^3$.
:::

[^means]: Write the three positive numbers as $r^3$, $t^3$, $w^3$. Then $r^3 + t^3 + w^3 - 3rtw = \frac12(r + t + w)\bigl((r - t)^2 + (t - w)^2 + (w - r)^2\bigr) \ge 0$. So $rtw$ is at most the arithmetic mean, and it is equal only for $r = t = w$.

So $16F^2 \le \frac{p^4}{27}$, and

$$F \le \frac{p^2}{12\sqrt3},$$

with equality exactly if $p - 2a = p - 2b = p - 2c$. *The equilateral triangle encloses the most, and only this one.* That a largest area exists did not have to be assumed. It came out of the inequality.

## The squares of the sides

One more look at $D$. If one multiplies out, only even powers are left. So $D$ is a formula in the squares $x = a^2$, $y = b^2$, $z = c^2$:

$$\begin{aligned}
D &= 2xy + 2yz + 2zx - x^2 - y^2 - z^2 \\
&= (x + y + z)^2 - 2(x^2 + y^2 + z^2) .
\end{aligned}$$

Take $(x, y, z)$ as a point of space, and allow for a moment all real coordinates. Its distance from $0$ has the square $x^2 + y^2 + z^2$, and $|x + y + z|$ is $\sqrt3$ times the length of its shadow on the line $x = y = z$. So $D > 0$ says that the arrow from $0$ to the point is less than $\sqrt{\frac32}$ times as long as its shadow. [This is a round double cone][^cone] around the line $x = y = z$. We take the half with $x + y + z > 0$. All points inside it have three positive coordinates. For $D = 4xy - (x + y - z)^2$, so $D > 0$ needs $xy > 0$, and in the same way $yz > 0$ and $zx > 0$. So all three have the same sign, and as their sum is positive, all are positive.

[^cone]: ![cone]
  The cone, seen from the side. The points of the axis other than $0$ belong to the equilateral triangles. The points of the boundary with positive coordinates belong to three different points on one line. If a coordinate is $0$, some of the three points coincide.

*The squares of the sides of all triangles fill the inside of a round cone.* On the axis are the equilateral triangles. Three linear inequalities have become one of degree two (with $x + y + z > 0$), and the region has no edges any more. Only the tip at $0$ is left. What the direction around the axis means is not yet clear.

:::write whole-proof proof | Heron's formula, from memory
A triangle has the sides $a$, $b$, $c$ and the area $F$. Show without looking back that $16F^2 = (a + b + c)(a + b - c)(c + a - b)(c - a + b)$.
+++ hint
Which two numbers belong to two arrows $u$ and $v$ from one corner? What is the sum of their squares?
+++
Let $u$, $v$ be the arrows from one corner to the others, with $|u| = a$, $|v| = b$, $|u - v| = c$. Multiplying out shows $\langle u, v\rangle^2 + \det(u, v)^2 = |u|^2|v|^2$. Here $2\langle u, v\rangle = a^2 + b^2 - c^2$, by multiplying out $|u - v|^2$, and $|\det(u, v)| = 2F$. So

$$16F^2 = 4\det(u, v)^2 = 4a^2b^2 - (a^2 + b^2 - c^2)^2 .$$

This is a difference of two squares, so it is $\bigl((a + b)^2 - c^2\bigr)\bigl(c^2 - (a - b)^2\bigr)$. Each factor is a difference of squares again, and this gives the four factors.
:::

:::recall guess
The three sides know the area, by Heron's formula. With two given sides the area is largest at the right angle. This was your guess about the hinge:
:::

The sides do not lie, but [a drawing of a triangle may](/read/dev.geo.triangle.drawing.every-triangle-isosceles). For triangles with corners on squared paper there is another way to the area: [one counts points](/read/dev.geo.incidence.area.nine-and-four).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a triangle is known up to moves, everything that moves respect is a function of its sides. Then one may ask for the formula.
- The scalar product and the determinant of two arrows are two views of one thing. The sum of their squares is known, so each gives the other up to its sign. For given lengths, the other sign of the scalar product gives the second opening of the hinge with the same area, if the angle is not right. The other sign of the determinant gives the mirror image.
- If an answer cannot depend on a choice, look for a form in which the choice is not seen.
- Heron's formula shows that three numbers with $16F^2 \le 0$ do not come from a triangle. It does not show that three numbers with a positive value do. The converse needs a construction.
:::

## Problems

::problem x.geo.shapes.twins

:::write perimeter-and-area proof | Do perimeter and area know the triangle?
(a) Find the area of the triangle with the sides $7, 7, 12$ and of the one with the sides $4, 11, 11$. What do you notice?

(b) Show that the perimeter, the area and *one* side together determine the two other sides, up to their order.

(c) How can one find pairs of different triangles with whole sides, the same perimeter and the same area, as in (a)?
+++ hint
Use the three numbers $s - a$, $s - b$, $s - c$ instead of the sides.
+++ hint
Two numbers are known, up to their order, if one knows their sum and their product.
+++
(a) Both perimeters are $26$, so $s = 13$. The first area has the square $13 \cdot 6 \cdot 6 \cdot 1$, the second $13 \cdot 9 \cdot 2 \cdot 2$. Both are $13 \cdot 36$, so both triangles have the area $6\sqrt{13}$. *Perimeter and area do not know the triangle.*

(b) Let $s$, $F$ and $c$ be known. Put $x = s - a$ and $y = s - b$. Then $x + y = 2s - a - b = c$, and $xy = \frac{F^2}{s(s - c)}$, where $s - c > 0$. So the sum and the product of $x$ and $y$ are known, and $x, y$ are the two solutions of the quadratic equation $T^2 - cT + \frac{F^2}{s(s - c)} = 0$, or both are its only solution. With them $a = s - x$ and $b = s - y$ are known up to their order.

(c) Look for two triples of positive whole numbers with the same sum and the same product, as $6, 6, 1$ and $9, 2, 2$. They must differ in more than the order. The sum is $s$, and $s$ times the product is $F^2$. The sides are the sums of two of the numbers, and any three positive numbers give a triangle in this way, since each sum of two is smaller than the two other sums together. Different triples give different triangles, because the numbers are $s$ minus the sides. If one multiplies both triples by the same whole number $k \ge 2$, one gets a new pair, with $k$ times the perimeter and $k^2$ times the area.
:::
