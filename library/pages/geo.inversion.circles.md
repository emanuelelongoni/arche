---
id: geo.inversion.circles
status: draft
reading:
  - id: dev.geo.circles.keeps.chain-of-coins
    says: A chain of circles becomes a stack of coins, and why the radii are one over whole numbers.
  - id: dev.geo.circles.four.three-marks
    says: How one number tells whether four points lie on a circle or a line.
  - id: dev.geo.circles.maps.everything-moved
    says: Why all maps that keep circles are made of inversions.
says: |-
  *An inversion carries circles and lines to circles and lines.* What goes through the centre $c$ becomes straight, and what is straight comes back through $c$.

  (A circle with the centre $a$ and the radius $s$ that misses $c$ goes to a circle. The arrow from $c$ to its centre and its radius are multiplied by $\frac{r^2}{|a - c|^2 - s^2}$, the radius without the sign.)
needs: 'The equation of a circle. For the proof with triangles: similar triangles, and the right angle in a half circle.'
techniques:
  - name: Send a point to infinity
    says: 'If several circles go through one point, invert around this point. They become lines, and what touches only there becomes parallel.'
  - name: One equation for two kinds of figures
    says: 'If circles and lines have one equation, one proof is enough for all cases. The map only exchanges two coefficients.'
  - name: Carry a length along with its factor
    says: 'An inversion changes lengths, but in a known way: $|I(z) - I(w)| = \frac{r^2|z - w|}{|z - c||w - c|}$. In a suitable quotient the factors cancel.'
neighbours:
  same:
    items:
      - atom: geo.inversion.oriented
        name: Circles as vectors
        says: 'With the coefficients of the equation as a vector, an inversion is a reflection.'
  stronger:
    items:
      - atom: geo.circles.circle-maps
        name: Nothing else does it
        says: 'Every bijection that carries circles and lines to such is a product of inversions.'
  weaker:
    items:
      - name: Mirrors in lines
        says: 'A mirror also carries circles to circles, and lines to lines. It is the case in which the circle of inversion has become a line.'
  elsewhere:
    items:
      - atom: geo.inversion.stereographic
        name: From the sphere to the plane
        how: the same with one dimension more
        says: 'An inversion in space around the north pole carries the sphere to a plane, and circles to circles and lines.'
      - atom: geo.inversion.mohr-mascheroni
        name: Drawing without a ruler
        how: lines are replaced by circles
        says: 'What one draws with ruler and compass can be inverted into a drawing with the compass alone.'
  confused:
    items:
      - atom: geo.inversion.false-centre
        name: The centre goes to the centre
        says: 'It does not. The ends of a diameter through $c$ go to the ends of a diameter, but the middle does not stay in the middle.'
  next:
    items:
      - atom: geo.inversion.steiner
        name: Rings of beads
        says: 'An inversion gives two circles one centre, and then one sees that a ring of beads closes for every first bead or for none.'
---

## Rods that draw a straight line

:::note
![seven-rods]
*Seven rods.* The hinge $P$ can only move on a circle through $O$. Then $Q$ moves on a line.
:::

A wheel makes it easy to move something on a circle. But how can one move something on a *straight line*, if one has no straight rail to begin with? James Watt needed it for his steam engine and found a way that is almost right. The first exact solution with rods and hinges in the plane is due to Charles Peaucellier, in 1864.

Fix a point $O$. Two long rods of the length $a$ lead from $O$ to the hinges $A$ and $B$. Four short rods of the length $b < a$ join $A$ and $B$ to two further hinges $P$ and $Q$. *However one moves the rods, $|OP| \cdot |OQ|$ stays the same.*

:::pause
Why? Let $M$ be the middle of the rhombus $APBQ$, and use the theorem of Pythagoras twice.
+++
The points $O$, $P$, $M$, $Q$ lie on one line, the perpendicular bisector of $A$ and $B$. With $x = |OM|$, $y = |PM| = |MQ|$ and $h = |AM|$ we have $x^2 + h^2 = a^2$ and $y^2 + h^2 = b^2$. So $|OP| \cdot |OQ| = (x - y)(x + y) = a^2 - b^2$. This is positive, so $P$ and $Q$ lie on the same side of $O$.
:::

So $Q$ is the image of $P$ under the inversion with the centre $O$ and the radius $\sqrt{a^2 - b^2}$. Now hold $P$ with a seventh rod on a circle that goes through $O$. By the theorem $Q$ moves on a line. *A theorem about circles has become a machine.*

::drills rods

## Two proofs

**With an equation.** Circles and lines are the figures $k|z|^2 - 2\operatorname{Re}(\bar wz) + m = 0$ with $|w|^2 > km$. For the unit circle put $z = \zeta/|\zeta|^2$ and multiply by $|\zeta|^2$. The numbers $k$ and $m$ change places, and the condition does not notice it.

**With triangles.** Let a circle go through $c$, and let $cd$ be its diameter. Let $z$ be another point of it, and $d'$ and $z'$ the images. From $|cz||cz'| = |cd||cd'|$ we get $\frac{|cz|}{|cd|} = \frac{|cd'|}{|cz'|}$. So the triangles $czd$ and $cd'z'$, which have the angle at $c$ in common, are similar. The angle at $z$ is a right one, because it stands over a diameter. *So the angle at $d'$ is a right one, too*, and $z'$ lies on the perpendicular to $cd$ in $d'$.

| | With an equation | With triangles |
|---|---|---|
| Which cases? | all at once | one after the other: through $c$, not through $c$, lines |
| What one sees | an exchange of two numbers | where the line stands |
| What one gets besides | centre, radius, a product that stays | the way to draw the image |
| In space | the same formula | the same triangles, turned about $cd$ |

## How far apart are the images?

:::claim lengths | What happens to a distance
Let $I$ be the inversion with the centre $c$ and the radius $r$. For points $z, w \ne c$ of the plane

$$|I(z) - I(w)| = \frac{r^2\,|z - w|}{|z - c|\,|w - c|} .$$
+++
Let $z \ne w$. If $c, z, w$ do not lie on a line, the triangles $czw$ and $cw'z'$ with $z' = I(z)$, $w' = I(w)$ have the angle at $c$ in common, and $|cz||cz'| = |cw||cw'|$ gives $\frac{|cw'|}{|cz|} = \frac{|cz'|}{|cw|}$. So they are similar, with the factor $\frac{|cw'|}{|cz|} = \frac{r^2}{|cw||cz|}$. This is also the factor from $zw$ to $w'z'$.

With complex numbers no case is needed: $\overline{I(z) - I(w)} = \frac{r^2}{z - c} - \frac{r^2}{w - c} = \frac{r^2(w - z)}{(z - c)(w - c)}$.
:::

So a distance is not kept. But each point brings its own factor. In an expression in which every point occurs equally often above and below, the factors cancel.

:::claim cross | A quotient of distances that is kept
Let $x, y, z, w$ be different points of the plane, none of them $c$. Then

$$\frac{|x - z|\,|y - w|}{|x - w|\,|y - z|}$$

is the same for the images.
+++
Write $f(p) = \frac r{|p - c|}$. By the claim before, each distance $|p - q|$ is multiplied by $f(p)f(q)$. Above and below stands the product $f(x)f(y)f(z)f(w)$.
:::

This explains why in a figure of circles the good questions are asked with quotients of this kind.

::drills lengths

## A gear for one inequality

What is a formula for distances good for? Take four points $a, b, c, d$ of the plane and invert around $a$. The images of the other three satisfy the triangle inequality $|b' - d'| \le |b' - c'| + |c' - d'|$. Put the formula in and multiply by the distances from $a$:

$$|a - c|\,|b - d| \le |a - d|\,|b - c| + |a - b|\,|c - d| .$$

*This is Ptolemy's inequality.* It was the triangle inequality, seen in a crooked mirror. And one knows at once when equality holds: when $c'$ lies on the segment from $b'$ to $d'$. Then the points $a, b, c, d$ lie on one circle in this order (or on one line).

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write tangents proof | The same factor
A circle with the centre $a$ and the radius $s$ does not contain $c$ and does not go through it. Let $t$ be the length of a tangent from $c$ to the circle.

(a) Show that every line through $c$ that meets the circle in two points $p$ and $q$ satisfies $|cp||cq| = t^2$.

(b) Conclude that the inversion with the centre $c$ and the radius $t$ carries the circle to itself. What does it do with the arc that is nearer to $c$?

(c) Use this for a third proof that the image of the circle under any inversion around $c$ is a circle.
+++ hint
(a) Compute $|cp||cq|$ with the middle of $p$ and $q$. (c) Two inversions with the same centre.
+++
(a) Let $f$ be the middle of $p$ and $q$. Then $|cp||cq| = |cf|^2 - |fp|^2$, because $p$ and $q$ lie on the same side of $c$. With the right angles at $f$ this is $(|ca|^2 - |af|^2) - (s^2 - |af|^2) = |ca|^2 - s^2 = t^2$.

(b) So the inversion exchanges $p$ and $q$. If the line is a tangent, the point of contact stays. So the circle goes to itself, and the nearer arc and the farther one change places.

(c) Let $I$ have the radius $r$. Do first the inversion with the radius $t$ and then $I$. A point at the distance $x$ from $c$ goes to the distance $\frac{t^2}x$ and then to $\frac{r^2x}{t^2}$, on the same ray. So together this is the stretching by $\frac{r^2}{t^2}$. As the first step carries the circle to itself, its image under $I$ is its image under a stretching, so a circle with the centre $c + \frac{r^2}{t^2}(a - c)$. *This also gives the formula.* It needs that $c$ lies outside.
:::

:::write almost-straight proof | How to draw an arc of a large circle
The machine at the beginning has rods with $a^2 - b^2 = 16$ and $O$ at the origin.

(a) The seventh rod holds $P$ on the circle with the centre $1$ and the radius $1$. On which line does $Q$ move?

(b) By a mistake the centre of the circle is at $1.01$, and its radius is $1$. On which curve does $Q$ move now? How large is it?
+++ hint
The radius of inversion is $4$.
+++
(a) The circle goes through $0$, and its farthest point is $2$. This goes to $\frac{16}2 = 8$. So $Q$ moves on the line $\operatorname{Re}z = 8$.

(b) Now $|a|^2 - s^2 = 1.0201 - 1 = 0.0201$. The factor is $\frac{16}{0.0201} \approx 796$. So $Q$ moves on a circle of radius about $796$, with its centre at about $804$. Near the real axis it cannot be told from a line with the eye: at the height $1$ it differs by about $\frac1{2 \cdot 796} \approx 0.0006$. *So one can also use the machine to draw arcs of circles whose centres are far beyond the edge of the paper.*
:::

:::write midpoint proof | The middle, with a compass alone
Points $c$ and $a$ are given. Somebody has constructed the point $p$ with $p - c = 2(a - c)$ with a compass alone.

(a) Show that the image of $p$ under the inversion in the circle around $c$ through $a$ is the middle of $c$ and $a$.

(b) Let $p$ lie outside a circle around $c$ with the radius $r$, and let the circle around $p$ through $c$ meet it in $u$ and $v$. Show that the circles around $u$ and $v$ through $c$ meet again in the image of $p$. Why do the circles meet for the $p$ in (a)?
+++ hint
(b) Compare two isosceles triangles with a common angle at $c$.
+++
(a) With $r = |a - c|$ the point $p$ has the distance $2r$, so its image has the distance $\frac{r^2}{2r} = \frac r2$ on the same ray.

(b) The circles around $u$ and $v$ through $c$ meet again in the mirror image $q$ of $c$ in the line $uv$. By symmetry $q$ lies on the line $cp$. The triangles $pcu$ (with $|pc| = |pu|$) and $ucq$ (with $|uc| = |uq|$) are isosceles and have the angle at $c$ in common, so they are similar. So $\frac{|cq|}{|cu|} = \frac{|cu|}{|cp|}$, that is $|cq||cp| = r^2$. The circle around $p$ through $c$ meets the circle around $c$ if $r < 2|p - c|$, and here $|p - c| = 2r$.
:::
