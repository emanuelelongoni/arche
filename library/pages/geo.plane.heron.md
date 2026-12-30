---
id: geo.plane.heron
status: draft
reading:
  - id: dev.geo.triangle.sides.rods-with-a-hinge
    says: From two rods with a hinge to the formula, and to the triangle with the largest area.
needs: 'The theorem of Pythagoras, scalar product and determinant of two vectors in the plane. For the second proof: that the bisectors of a triangle meet.'
techniques:
  - name: Square, and get rid of the angle
    says: 'An area contains a sine and the sides give a cosine. The squares of both add up to one, so the square of the area is a polynomial in the sides.'
  - name: Factor before you calculate
    says: 'A difference of two squares is a product. Here two such steps give four factors. Three of them watch over one inequality each.'
  - name: Compute one product in two ways
    says: 'If two unknown lengths have a known product and a known quotient, neither of them has to be found first.'
neighbours:
  same:
    items:
      - name: With the squares of the sides
        says: '$16F^2 = 4a^2b^2 - (a^2 + b^2 - c^2)^2$. This form needs no roots if one knows only the squares of the sides, for example from coordinates.'
  stronger:
    items:
      - name: Quadrilaterals in a circle
        says: 'With four sides one has $F^2 = (s - a)(s - b)(s - c)(s - d)$. For $d = 0$ it is Heron''s formula. It is proved above.'
  weaker:
    items:
      - name: Two sides and a right angle
        says: 'For $c^2 = a^2 + b^2$ the square that is taken away is zero, and $F = \frac{ab}2$.'
  elsewhere:
    items:
      - name: Two vectors in any space
        how: lengths instead of coordinates
        says: 'The square of the area of the parallelogram of $u$ and $v$ is $|u|^2|v|^2 - \langle u, v\rangle^2$. So the formula holds for a triangle in a space of any dimension, for it lies in a plane.'
  confused:
    items:
      - name: A formula for the area from the perimeter
        says: 'The number $s$ alone does not know the area. Triangles with the same perimeter may have any area between zero and that of the equilateral one.'
      - name: Four sides of any quadrilateral
        says: 'Four rods with hinges are not stiff. Their lengths do not determine the area. The formula with four factors needs the circle.'
  next:
    items:
      - atom: geo.shapes.radii
        name: The two radii
        says: 'With $F = rs$ and $4RF = abc$ the area gives the radii of the incircle and of the circumcircle.'
---

## A field with a barn

:::note
![barn]
*Three fences and a barn.* The altitude cannot be walked. The sides can.
:::

A field has the shape of a triangle. In the middle stands a barn, and you have nothing but a measuring tape. "Half of the side times the altitude" does not help: the altitude goes through the barn, and to find it one would need a right angle. But you can walk along the three fences. They are $25$, $39$ and $56$ steps long.

*This must be enough.* Three rods of these lengths form a stiff triangle. So the area is determined. How do three lengths tell it?

Half of the perimeter is $s = 60$. Subtract the sides: $35$, $21$, $4$. Now multiply all four numbers:

$$60 \cdot 35 \cdot 21 \cdot 4 = 176\,400 = 420^2 .$$

The field has $420$ square steps.

::drills fields

## What the four factors say

Walk from one end of the side $a$ to the other along $b$ and $c$. The detour is $b + c - a$, and $s - a$ is half of it. If it is zero, the triangle is flat. *So each of the three factors watches over one inequality.*

:::claim converse | Three lengths make a triangle exactly if the product is positive
Let $a, b, c > 0$ and $s = \frac{a + b + c}2$. There is a triangle with these sides, not on one line, if and only if $s(s - a)(s - b)(s - c) > 0$.
+++
There is such a triangle exactly if each of the three numbers is less than the sum of the two others, that is, if $s - a$, $s - b$ and $s - c$ are positive. Then the product is positive.

Conversely let the product be positive. As $s > 0$, an even number of the three factors is negative and none is zero. Two of them cannot be negative, because $(s - a) + (s - b) = c > 0$, and in the same way for the other pairs. So all three are positive.
:::

## Two proofs

**With a scalar product.** Let $u$ and $v$ be the arrows from one corner to the two others, with the lengths $a$ and $b$. Then $2F = |\det(u, v)|$, and

$$\begin{gathered}
\det(u, v)^2 + \langle u, v\rangle^2 = |u|^2|v|^2, \\[2pt]
2\langle u, v\rangle = a^2 + b^2 - |u - v|^2 = a^2 + b^2 - c^2 .
\end{gathered}$$

So $16F^2 = (2ab)^2 - (a^2 + b^2 - c^2)^2$. This is a difference of squares, so it is $\big((a + b)^2 - c^2\big)\big(c^2 - (a - b)^2\big)$, and both factors are differences of squares again.

This is quick, and every step is clear. But why does one get a product of four *lengths*? One would like to see them in the picture.

**With two circles.** Here they are visible. Heron himself used the first of the two circles, about two thousand years ago.

:::claim circles | Incircle and excircle
Let the triangle have the corners $A, B, C$ and the area $F$. Let $r$ be the radius of the incircle, and $r_A$ that of the circle that touches the side $BC$ from outside and the two other side lines. Then

$$F = r\,s, \qquad F = r_A\,(s - a), \qquad r\,r_A = (s - b)(s - c) .$$

So $F^2 = s(s - a)(s - b)(s - c)$.
+++
Let $I$ and $J$ be the centres of the two circles.

*The areas.* The triangles $IBC$, $ICA$, $IAB$ fill the triangle and have the altitude $r$. So $F = \frac r2(a + b + c) = rs$. The triangles $JCA$ and $JAB$ together cover the triangle and also $JBC$. All three have the altitude $r_A$. So $F = \frac{r_A}2(b + c - a) = r_A(s - a)$.

*The points of contact.* The two tangents from a corner to a circle are equally long. Let the incircle leave the lengths $x, y, z$ from $A, B, C$. Then $x + y = c$, $y + z = a$, $z + x = b$, and so $x + y + z = s$ and $y = s - b$, $z = s - c$. Let the excircle touch the line $AB$ in $T$ and the side $BC$ in $U$. The two tangents from $A$ have together the length $c + |BU| + |UC| + b = 2s$, so $|AT| = s$ and $|BT| = s - c$.

*The product.* Let $S$ be the point where the incircle touches $AB$, so $|BS| = s - b$. The lines $BI$ and $BJ$ bisect the angle at $B$ and the angle beside it. These two angles add up to $180^\circ$, so the angle $IBJ$ is right. So in the right triangles $ISB$ and $BTJ$ the angle at $I$ is equal to the angle at $B$: both and the angle $SBI$ make $90^\circ$. So the two are similar, and

$$\frac{|IS|}{|BS|} = \frac{|BT|}{|JT|}, \qquad\text{that is,}\qquad \frac r{s - b} = \frac{s - c}{r_A} .$$

*Together.* $F^2 = rs \cdot r_A(s - a) = s(s - a)(s - b)(s - c)$.
:::

:::note
![four-lengths]
*The four lengths.* From $A$ to the far point of contact it is $s$. The near one leaves $s - a$, and between them lie $s - b$ and $s - c$.
:::

*Here $s$, $s - a$, $s - b$, $s - c$ are pieces of one line.* From $A$ to the point where the incircle touches it is $s - a$, from there to $B$ it is $s - b$, then $s - c$ to the point where the excircle touches, and altogether $s$.

| | Scalar product | Two circles |
|---|---|---|
| What it computes | the square of the area at once | the area twice, with two radii |
| Where the four factors come from | two differences of squares | four pieces of one line |
| Where it works | for two vectors in any space with a scalar product | in the plane |
| What it gives besides | the form with $a^2, b^2, c^2$ | $r$ and $r_A$ |

::proofs one-area-two-ways

::drills pieces

## One side more

Put four rods together with hinges. They are not stiff. But among all positions there is one in which the four corners lie on a circle, and for this one the formula has the most beautiful form.

:::claim brahmagupta | Four corners on a circle
Let a convex quadrilateral with the sides $a, b, c, d$ (in this order) have its corners on a circle. Let $s$ be half of its perimeter. Its area satisfies $F^2 = (s - a)(s - b)(s - c)(s - d)$.
+++
Let $\beta$ be the angle between $a$ and $b$. The angle between $c$ and $d$ is opposite to it, and so it is $180^\circ - \beta$, because the corners lie on a circle. The diagonal cuts the quadrilateral into two triangles. So

$$2F = ab\sin\beta + cd\sin(180^\circ - \beta) = (ab + cd)\sin\beta .$$

Compute the square of the diagonal in both triangles: $a^2 + b^2 - 2ab\cos\beta = c^2 + d^2 + 2cd\cos\beta$. So $2(ab + cd)\cos\beta = a^2 + b^2 - c^2 - d^2$. Square both equations and add them, the first one multiplied by $2$ before:

$$16F^2 = 4(ab + cd)^2 - (a^2 + b^2 - c^2 - d^2)^2 .$$

This is the product of $2ab + 2cd + a^2 + b^2 - c^2 - d^2 = (a + b)^2 - (c - d)^2$ and $2ab + 2cd - a^2 - b^2 + c^2 + d^2 = (c + d)^2 - (a - b)^2$. The four factors are $a + b + c - d = 2(s - d)$, $a + b - c + d = 2(s - c)$, $c + d + a - b = 2(s - b)$ and $c + d - a + b = 2(s - a)$.
:::

Brahmagupta gave this formula in India in the seventh century. If the side $d$ shrinks to a point, Heron's formula remains.

::drills four

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write area-is-perimeter proof | When the numbers agree
Find all triangles with whole numbers as sides whose area is the same number as their perimeter.
+++ hint
Put $x = s - a$, $y = s - b$, $z = s - c$. What is $x + y + z$? What does the condition say?
+++ hint
Let $x \le y \le z$ and show $xy \le 12$.
+++
With $x = s - a$, $y = s - b$, $z = s - c$ we have $x + y + z = s$, and the sides are $y + z$, $z + x$, $x + y$. The condition $F = 2s$ says $s\,xyz = 4s^2$, so
$$xyz = 4(x + y + z) .$$

*The numbers $x, y, z$ are whole.* They are half of whole numbers with the same parity, because $2x$, $2y$, $2z$ differ by even numbers. If all three $2x, 2y, 2z$ were odd, then $(2x)(2y)(2z) = 16(2x + 2y + 2z)$ would be odd and even.

*Few cases.* Let $x \le y \le z$. From $z(xy - 4) = 4(x + y)$ we get $xy > 4$, and since $y \le z$ also $y(xy - 4) \le 4(x + y) \le 8y$. So $xy \le 12$, and $x \le 3$.

- $x = 1$: $z = \frac{4(y + 1)}{y - 4}$ with $5 \le y \le 12$. Whole and at least $y$ for $y = 5, 6, 8$, with $z = 24, 14, 9$.
- $x = 2$: $z = \frac{2(y + 2)}{y - 2}$ with $3 \le y \le 6$. This gives $y = 3, 4$ with $z = 10, 6$.
- $x = 3$: $z = \frac{4(y + 3)}{3y - 4}$ with $3 \le y \le 4$. This gives $\frac{24}5$ and $\frac72$, so nothing.

So there are exactly five triangles: $(6, 25, 29)$, $(7, 15, 20)$, $(9, 10, 17)$, $(5, 12, 13)$ and $(6, 8, 10)$. *The last two have a right angle.*
:::

:::write stiffest-frame proof | The largest frame
Four rods with the lengths $a, b, c, d$ are joined by hinges to a quadrilateral. Show that a convex position with the four corners on a circle has a larger area than every other convex position.
+++ hint
Let $\beta$ and $\delta$ be the angles between $a, b$ and between $c, d$. Repeat the proof for four sides without assuming $\delta = 180^\circ - \beta$.
+++
As before $2F = ab\sin\beta + cd\sin\delta$, and the diagonal gives $a^2 + b^2 - c^2 - d^2 = 2ab\cos\beta - 2cd\cos\delta$. Square $4F = 2ab\sin\beta + 2cd\sin\delta$ and add the square of the second equation:

$$\begin{aligned}
16F^2 + (a^2 + b^2 - &c^2 - d^2)^2 = 4a^2b^2 + 4c^2d^2 \\
&- 8abcd\,(\cos\beta\cos\delta - \sin\beta\sin\delta) .
\end{aligned}$$

The bracket is $\cos(\beta + \delta)$. It is at least $-1$, and it is $-1$ exactly for $\beta + \delta = 180^\circ$, since both angles are between $0^\circ$ and $180^\circ$. So $F$ is largest exactly if two opposite angles add up to $180^\circ$. For a convex quadrilateral this means that its corners lie on a circle.
:::
