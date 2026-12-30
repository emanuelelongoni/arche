---
id: geo.inversion.descartes
status: draft
reading:
  - id: dev.geo.circles.radii.never-a-quarter
    says: Where the vectors come from, and why a whole family of circles has whole curvatures.
  - id: dev.geo.circles.balls.always-six
    says: The same idea in space, where instead of two places there is a ring.
says: |-
  *Four circles touch each other in six different points. If $k_1, k_2, k_3, k_4$ are their curvatures, one over the radius, then*

  $$(k_1 + k_2 + k_3 + k_4)^2 = 2\,(k_1^2 + k_2^2 + k_3^2 + k_4^2) .$$

  (A circle that contains the three others gets a minus sign, and a line has the curvature $0$.) The same equation holds for the four complex numbers "curvature times centre", if no line is among the circles.
needs: 'Circles as vectors with a product, or, for the second proof, the area of a triangle from its sides.'
techniques:
  - name: Read coordinates as products
    says: 'Each coordinate of a vector is its product with a fixed vector. An identity for all fixed vectors gives one for each coordinate.'
  - name: Exchange one of the two solutions
    says: 'A quadratic equation with one known solution has a second one, and their sum is a coefficient. So one goes from solution to solution without a root.'
neighbours:
  same:
    items:
      - atom: geo.circles.fourth-circle
        name: Solved for the fourth curvature
        says: '$k_\pm = k_1 + k_2 + k_3 \pm 2\sqrt{k_1k_2 + k_2k_3 + k_3k_1}$, one solution for each of the two places.'
  stronger:
    items:
      - name: In space
        says: 'For five balls that touch each other $\bigl(\sum k_j\bigr)^2 = 3\sum k_j^2$, and in dimension $n$ there are $n + 2$ balls and the factor $n$.'
  weaker:
    items:
      - name: Three circles and a line
        says: 'With $k_4 = 0$ and radii $a \ge b \ge c$ the equation becomes $\frac1{\sqrt c} = \frac1{\sqrt a} + \frac1{\sqrt b}$ for the small circle between two others on a table.'
  elsewhere:
    items:
      - atom: geo.circles.residues
        name: Whole numbers
        how: the equation as a machine
        says: 'From four whole solutions one gets infinitely many, and their remainders are restricted.'
  confused:
    items:
      - atom: geo.inversion.apollonius
        name: Circles that touch three given ones
        says: 'If the three do not touch each other, there may be eight, and there is no such simple formula.'
  next:
    items:
      - atom: geo.circles.six-balls
        name: Six balls around three
        says: 'Three balls in space leave a whole circle of places.'
---

## A letter to a princess

:::note
![kissing-four]
*Four circles, twice.* Three circles are the same in both. The fourth one lies in the gap or around them.
:::

In November 1643 René Descartes set Elisabeth of Bohemia, a princess in exile who studied mathematics, a problem: find a circle that touches three given circles. She solved it in her own way. He wrote back about the case in which the three touch each other, and gave an equation without a full proof. It was found again several times. In 1936 the chemist Frederick Soddy published it as a poem, with the word *bend* for one over the radius: the sum of the squares of all four bends is half the square of their sum.

Try it with three equal coins of radius $1$. Then $(3 + k)^2 = 2(3 + k^2)$, so $k^2 - 6k - 3 = 0$ and $k = 3 \pm 2\sqrt3$. One solution is positive and one is negative. *The equation does not forget the circle around the three.*

::drills solve

## Every coordinate obeys

The equation speaks of radii only. Is there one for the places? There is, and it is the same one.

Write each circle as [a vector $v = (k, w, m)$](/read/dev.geo.circles.vectors.circle-and-line), with $\langle v, v\rangle = 1$. For four circles that touch each other, with sides that do not overlap, $\langle v_i, v_j\rangle = -1$ for $i \ne j$.

:::claim every | One identity for all coordinates
Let $v_1, v_2, v_3, v_4$ be a basis of a space of dimension $4$ with a product, $\langle v_i, v_i\rangle = 1$ and $\langle v_i, v_j\rangle = -1$ for $i \ne j$. For every vector $p$ the four numbers $f_i = \langle v_i, p\rangle$ satisfy

$$f_1^2 + f_2^2 + f_3^2 + f_4^2 - \tfrac12(f_1 + f_2 + f_3 + f_4)^2 = 2\,\langle p, p\rangle .$$
+++
Write $p = c_1v_1 + \dots + c_4v_4$ and $C = c_1 + \dots + c_4$. Then $f_i = c_i - (C - c_i) = 2c_i - C$. Add the four: $F = 2C - 4C = -2C$, where $F$ is the sum of the $f_i$. So $C = -\frac F2$ and $c_i = \frac12(f_i + C) = \frac{f_i}2 - \frac F4$. Now

$$\langle p, p\rangle = \sum c_if_i = \tfrac12\sum f_i^2 - \tfrac14F^2 .$$

Multiply by $2$.
:::

Now choose $p$.

- For $p = (0, 0, -2)$ we get $\langle v, p\rangle = -\frac12k \cdot (-2) = k$, and $\langle p, p\rangle = 0$. *This is Descartes' equation.*
- For $p = (0, 1, 0)$ the number $f_i$ is the real part $x_i$ of $w_i$, for $p = (0, i, 0)$ the imaginary part $y_i$. Both times $\langle p, p\rangle = 1$, and the right side is $2$.
- For $p = (0, \cos t, 0) + (0, i\sin t, 0)$ it is $2$ again, for all $t$. So also the mixed terms cancel: $\sum x_iy_i = \frac12\sum x_i\sum y_i$.

Put the last two together. The real part of $\sum w_i^2 - \frac12\bigl(\sum w_i\bigr)^2$ is $2 - 2 = 0$, and the imaginary part is $0$. So

$$(w_1 + w_2 + w_3 + w_4)^2 = 2(w_1^2 + w_2^2 + w_3^2 + w_4^2) ,$$

where $w_i$ is the curvature times the centre. *One solves the same quadratic equation once more, with complex numbers, and has the centre of the fourth circle.*

(The four vectors are a basis: if $\sum c_iv_i = 0$, then all $f_i$ are $0$ for $p = 0$, and the formula gives $c_i = 0$.)

::drills places

## Three proofs

**With vectors.** The claim above. It gives radii and centres, and in space it needs only another number of balls.

**With an exchange.** For three circles the two places are $n + 2d$ and $n - 2d$ with $n = v_1 + v_2 + v_3$ and $\langle d, d\rangle = 1$. So $k_4 = k_1 + k_2 + k_3 + 2d_0$, where $d_0$ is the first entry of $d$, and one has to compute it.

**With areas.** Let the four circles lie outside of each other, with the fourth in the gap. The centres of the first three form a triangle with the sides $a + b$, $b + c$, $c + a$. Its half perimeter is $a + b + c$, and by [Heron's formula](/atom/geo.plane.heron) its area is $\sqrt{abc(a + b + c)}$. The centre of the fourth circle cuts it into three triangles with areas of the same kind. *So the sum of three square roots is a fourth one.* Then one has to remove the roots by squaring several times. This is correct, long, and says nothing about the centres.

| | Vectors | Exchange | Areas |
|---|---|---|---|
| What one must see | that a curvature is a product | that two solutions belong together | that three areas add up |
| Lines and circles around the others | included | included | need cases of their own |
| Centres | the same formula | the same formula | not included |
| In space | same proof | the same for four balls; three balls leave a ring | volumes, and much longer |

## From one solution to all

:::claim tree | Every whole solution comes from a smallest one
Let $k_1, k_2, k_3, k_4$ be whole numbers that satisfy the equation, with $k_1 + k_2 + k_3 + k_4 > 0$. If one exchanges the largest one, $k_4 \mapsto 2(k_1 + k_2 + k_3) - k_4$, as long as the sum becomes smaller, one arrives after finitely many steps at four numbers for which no exchange makes the sum smaller.
+++
The exchange gives a solution again, because the two values are the two roots of the equation for $k_4$. The new sum is $3(k_1 + k_2 + k_3) - k_4$. We show that it is again positive. Let $s = k_1 + k_2 + k_3$. From $(s + k_4)^2 = 2(k_1^2 + k_2^2 + k_3^2 + k_4^2)$ and $k_1^2 + k_2^2 + k_3^2 \ge \frac{s^2}3$ we get $(s + k_4)^2 \ge \frac23s^2 + 2k_4^2$. For $s \le 0$ and $k_4 > -s$ the left side is at most $k_4^2$ and the right one is at least $2k_4^2$, which is impossible. So $s > 0$. And for $k_4 = 3s$ the inequality would say $16s^2 \ge \frac{56}3s^2$, for larger $k_4$ it is even further from true. So $k_4 < 3s$.

So all sums are positive whole numbers. A sequence of them that becomes smaller in each step ends. At the end no exchange helps: exchanging $k_i$ changes the sum by $2(k_1 + \dots + k_4) - 4k_i$. So if any exchange helps, that of the largest one does.
:::

For $15, 2, 2, 3$ one step gives $-1, 2, 2, 3$, and there the largest one, $3$, is exchanged with $3$. So this is a smallest solution. *Every figure of this kind with whole curvatures has such a root*, and the whole figure grows from it.

::drills tree

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write table-top proof | Coins on a table
Two coins with the radii $a$ and $b$ stand upright on a table and touch each other. A small one with the radius $c$ stands between them and touches both and the table.

(a) Derive $\frac1{\sqrt c} = \frac1{\sqrt a} + \frac1{\sqrt b}$ from Descartes' equation.

(b) Now go on: put a coin between $a$ and $c$, then between $a$ and that one, and so on. Find the radii for $a = b = 1$.
+++ hint
(a) With $k_4 = 0$ solve for one curvature and look for a square.
+++
(a) Let $\alpha = \frac1a$, $\beta = \frac1b$ and $\gamma = \frac1c$. The table has the curvature $0$, so $\gamma = \alpha + \beta \pm 2\sqrt{\alpha\beta} = (\sqrt\alpha \pm \sqrt\beta)^2$. Between the two stands the smaller coin, with the larger curvature. So $\sqrt\gamma = \sqrt\alpha + \sqrt\beta$. (The other sign is the coin that touches both from the side of the smaller one.)

(b) Each time $\frac1{\sqrt a} = 1$ is added. So the roots of the curvatures are $1, 2, 3, 4, \dots$ and the radii $1, \frac14, \frac19, \frac1{16}, \dots$
:::

:::write in-space proof | Five balls
Five balls in space touch each other from outside, or one contains the others. Their vectors in a space of dimension $5$ have $\langle v_i, v_i\rangle = 1$ and $\langle v_i, v_j\rangle = -1$. Repeat the proof of the claim and find the equation for the five curvatures. Check it with four equal balls and the one in the middle.
+++ hint
Now $F = 2C - 5C$.
+++
$f_i = 2c_i - C$ gives $F = -3C$ and $c_i = \frac{f_i}2 - \frac F6$. So $\langle p, p\rangle = \frac12\sum f_i^2 - \frac16F^2$. The curvature is again the product with a vector of length $0$. So $\bigl(\sum k_i\bigr)^2 = 3\sum k_i^2$.

Four balls of radius $1$ that touch each other have their centres at the corners of a regular tetrahedron with the edge $2$. Its middle is at the distance $\sqrt{\frac32}$ from the corners. So the ball in the middle has the radius $\sqrt{\frac32} - 1$ and the curvature $\frac1{\sqrt{3/2} - 1} = 2 + \sqrt6$. Check: $(4 + k)^2 = 3(4 + k^2)$ is $k^2 - 4k - 2 = 0$ with the solution $k = 2 + \sqrt6$. The other one, $2 - \sqrt6$, belongs to the ball around the four.
:::

:::write roots proof | Smallest solutions
(a) Show that a smallest solution other than $0, 0, k, k$ has exactly one negative number.

(b) Find all smallest solutions with the negative number $-2$.
+++ hint
(b) Let the others be $a \le b \le c$ with $c \le a + b - 2$. Write the equation as one for $a - 2$ and $b - 2$.
+++
(a) *At most one is negative.* For each three of the numbers $k_1k_2 + k_3(k_1 + k_2)$ is a square over $4$, so not negative. If $k_1$ and $k_2$ were negative, then $k_3 \le \frac{k_1k_2}{|k_1 + k_2|} \le \frac{|k_1 + k_2|}4$, and the same for $k_4$. So the sum of all four would be negative.

*At least one is negative.* Suppose that all are $\ge 0$, with the largest one $k_4$ and the sum $s$ of the others. As no exchange makes the sum smaller, $k_4 \le s$. The solutions for $k_4$ are $s \pm 2\sqrt{k_1k_2 + k_2k_3 + k_3k_1}$, and so $k_4$ is the smaller one, $k_4 = s - 2\sqrt e$ with $e = k_1k_2 + k_2k_3 + k_3k_1$. Let $k_3$ be the largest of the first three. Then $k_3 \le k_4$ says $k_1 + k_2 \ge 2\sqrt e$, so $(k_1 + k_2)^2 \ge 4k_1k_2 + 4k_3(k_1 + k_2)$. As $k_3 \ge \frac{k_1 + k_2}2$, the right side is at least $4k_1k_2 + 2(k_1 + k_2)^2$. So $k_1 + k_2 = 0$, that is $k_1 = k_2 = 0$ and $k_4 = k_3$.

(b) With $k_1 = -2$ the two values for the largest number $c$ are $a + b - 2 \pm 2\sqrt{ab - 2a - 2b}$, and $c$ is the smaller one. Put $x = a - 2$ and $y = b - 2$. Then $ab - 2a - 2b = xy - 4$, and this must be a square $q^2$ with $q \ge 0$. So $xy = q^2 + 4$ and $c = x + y + 2 - 2q$. The condition $c \ge b$ says $x \ge 2q$. As $y \ge x$, we get $q^2 + 4 \ge 4q^2$, so $q \le 1$. For $q = 0$ we have $xy = 4$ with $(x, y) = (1, 4)$ or $(2, 2)$, and for $q = 1$ we have $xy = 5$ with $x \ge 2$, which is impossible. So the solutions are $-2, 3, 6, 7$ and $-2, 4, 4, 6$. (The second one is twice $-1, 2, 2, 3$.)
:::
