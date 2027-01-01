---
id: geo.conics.focal
status: draft
reading:
  - id: dev.geo.conics.cone.same-at-both-ends
    says: The two points are found in a cone, with two balls.
  - id: dev.geo.conics.light.forty-folds
    says: What the two points have to do with light and with folded paper.
says: |-
  *An ellipse consists of all points of the plane whose distances from two given points have a given sum. For a hyperbola the difference is given. A parabola consists of all points that are as far from a given point as from a given line. Each of these conditions is an equation of degree two.*
needs: 'The theorem of Pythagoras, and equations of lines.'
techniques:
  - name: Use the difference of squares
    says: 'Two unknown roots $d_1$, $d_2$, and one knows their sum or their difference. If $d_2^2 - d_1^2$ is simple, divide by what is known. Then both are known without roots.'
  - name: Put the origin where the symmetry is
    says: 'In the middle between the foci for an ellipse and a hyperbola. In one focus if only this focus matters.'
neighbours:
  same:
    items:
      - atom: geo.conics.dandelin
        name: Cuts of a cone
        says: 'The foci are the points in which two balls in the cone touch the cutting plane.'
      - name: One point, one line, one quotient
        says: 'All three kinds at once, with the quotient of two distances. This is a claim below.'
  stronger:
    items:
      - atom: geo.table.by-motion
        name: Every equation of degree two
        says: 'After a motion each of them is one of these three curves, or at most two lines, one point or nothing.'
  weaker:
    items:
      - name: The circle
        says: 'If the two foci fall together, the sum is twice the distance from one point.'
  elsewhere:
    items:
      - atom: geo.conics.reflection
        name: Light
        how: the same two points
        says: 'A ray from one focus of an ellipse is reflected to the other one.'
      - name: Orbits
        how: one focus only
        says: 'The orbit of a planet is an ellipse with the sun in one focus. Nothing is in the other one.'
  confused:
    items:
      - name: A given product
        says: 'The points whose distances from two points have a given *product* form a curve of degree four, in general.'
      - name: Foci and ends
        says: 'The foci lie on the long axis inside the ellipse, at the distance $\sqrt{a^2 - b^2}$ from the centre, and not at its ends.'
  next:
    items:
      - atom: geo.table.folds
        name: Tangents by folding
        says: 'The sum of the distances turns into the radius of a circle.'
---

## Where was the bang?

:::note
![bang]
*Two listeners, two kilometres apart.* The bang came from a point of the thick curve.
:::

You stand in a field, and a friend stands two kilometres away. There is a bang. Your friend hears it three seconds after you. Sound covers one kilometre in about three seconds. *Where was the bang?*

You do not know when it happened. So you do not know how far away it was, and your friend does not know it either. But together you know one thing: it was one kilometre farther from your friend than from you. All points of the field with this property form a curve. It passes between you, nearer to you, and it bends around you and runs away to both sides.

Put yourselves at $(1, 0)$ and $(-1, 0)$. The equation of the curve will turn out to be

$$4x^2 - \tfrac43 y^2 = 1, \qquad x > 0 .$$

A third listener gives a second curve of this kind, and the bang was at a point where the two meet. There are only a few such points, often just one. *This is how one finds a storm, and how a telephone finds its place from the signals of several masts.*

:::pause
Your friend hears the bang exactly at the same time as you. Where was it? And what if the delay is six seconds or more?
+++
With no delay it is the line in the middle between you. With a delay of six seconds the difference is two kilometres, as much as your distance. So the bang was on the line through both of you, on your side or where you stand. A longer delay is impossible, by the triangle inequality.
:::

## Three conditions

Let $c > 0$, and let the two foci be $(c, 0)$ and $(-c, 0)$, or let the only focus be $(f, 0)$ and the line $x = -f$.

| | Ellipse | Hyperbola | Parabola |
|---|---|---|---|
| The condition | the sum of the distances is $2a$ | the difference is $2a$ or $-2a$ | the distances from a point and a line are equal |
| When it makes sense | $a > c$ | $0 < a < c$ | the point is not on the line |
| The equation | $\frac{x^2}{a^2} + \frac{y^2}{b^2} = 1$ | $\frac{x^2}{a^2} - \frac{y^2}{b^2} = 1$ | $y^2 = 4fx$ |
| The numbers | $a^2 = b^2 + c^2$ | $c^2 = a^2 + b^2$ | |
| Light from a focus | goes to the other focus | seems to come from the other focus | becomes parallel |

::drills conditions

## How the roots go away

Let $d_1$ and $d_2$ be the distances of $(x, y)$ from $(c, 0)$ and $(-c, 0)$. Do not square the condition. *First look at the difference of the squares:*

$$d_2^2 - d_1^2 = (x + c)^2 - (x - c)^2 = 4cx .$$

The left side is $(d_2 - d_1)(d_2 + d_1)$. If one factor is known, so is the other one. For the ellipse $d_1 + d_2 = 2a$, so $d_2 - d_1 = \frac{2cx}a$, and

$$d_1 = a - \frac cax, \qquad d_2 = a + \frac cax .$$

*On an ellipse the distance from a focus is a function of degree one of $x$.* Now a single squaring gives the equation. For the hyperbola the difference is known and the sum comes out.

Read backwards, the calculation shows that every point of the curve satisfies the condition. This has to be checked, for squaring can add solutions. Here it adds none: on the ellipse $|x| \le a$ and $c < a$, so $a - \frac cax$ is positive.

## One condition for all three

The formula for $d_1$ says more. Write it as $d_1 = \frac ca\left(\frac{a^2}c - x\right)$. The bracket is the distance of the point from the line $x = \frac{a^2}c$. *So the distance from a focus and the distance from a certain line have a fixed quotient.*

:::claim one-quotient | A point, a line and a quotient
Let $F$ be a point, $\ell$ a line that does not contain it, and $e > 0$. The points whose distance from $F$ is $e$ times their distance from $\ell$ form an ellipse for $e < 1$, a parabola for $e = 1$ and a hyperbola for $e > 1$. The point $F$ is a focus, and $e = \frac ca$ in the first and in the third case.
+++
Put $F$ at $0$ and let $\ell$ be the line $x = -q$ with $q > 0$. The condition is $x^2 + y^2 = e^2(x + q)^2$, since both sides of the condition are not negative. So
$$(1 - e^2)x^2 - 2e^2q\,x + y^2 = e^2q^2 .$$

*For $e = 1$* this is $y^2 = 2qx + q^2 = 2q\left(x + \frac q2\right)$. After a shift by $\frac q2$ it is $y^2 = 4fx$ with $f = \frac q2$, and $F$ becomes $(f, 0)$, the focus.

*For $e \ne 1$* put $m = \frac{e^2q}{1 - e^2}$. Then the equation is $(1 - e^2)(x - m)^2 + y^2 = e^2q^2 + (1 - e^2)m^2 = \frac{e^2q^2}{1 - e^2}$. Divide by the right side. With $a^2 = \frac{e^2q^2}{(1 - e^2)^2}$ this is
$$\frac{(x - m)^2}{a^2} + \frac{y^2}{(1 - e^2)a^2} = 1 .$$
For $e < 1$ this is an ellipse with $b^2 = (1 - e^2)a^2$, so $c^2 = a^2 - b^2 = e^2a^2$. For $e > 1$ it is a hyperbola with $b^2 = (e^2 - 1)a^2$, so $c^2 = a^2 + b^2 = e^2a^2$. In both cases $c = ea$. The centre is $(m, 0)$, and $|m| = \frac{e^2q}{|1 - e^2|} = ea = c$. So $F = 0$ is a focus.
:::

:::pause
Which value of $e$ belongs to a circle? Which circles does the claim give?
+++
$e = \frac ca = 0$, and this is excluded. With $e = 0$ only the point $F$ itself would satisfy the condition. The claim gives no circle. One can come as near to a circle as one likes, but then the line runs away to infinity.
:::

From the same calculation one gets the form of the curve as it is seen from a focus. An astronomer uses this one.

:::claim seen-from-the-focus | Seen from a focus
Let $F$ be at $0$ and $\ell$ the line $x = -q$, $q > 0$, and let $p = eq$. The points of the curve on the side of $\ell$ on which $F$ lies are those at the distance
$$r = \frac p{1 - e\cos\theta}$$
from $F$ in the direction $\theta$, for all $\theta$ with $e\cos\theta < 1$.
+++
A point at the distance $r$ in the direction $\theta$ has the first coordinate $r\cos\theta$. On the side of $F$ its distance from $\ell$ is $r\cos\theta + q > 0$. The condition is $r = e(r\cos\theta + q)$, so $r(1 - e\cos\theta) = p$. As $r$ and $p$ are positive, so is $1 - e\cos\theta$. Conversely, if $1 - e\cos\theta > 0$, then $r = \frac p{1 - e\cos\theta}$ is positive, and $r\cos\theta + q = \frac re > 0$. So the point is on the right side of $\ell$ and satisfies the condition.
:::

::drills quotient

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write third-listener proof | A third listener
Three listeners stand at $(1, 0)$, $(-1, 0)$ and $(0, 2)$, in kilometres. The first one hears a bang three seconds before the second one, and at the same time as the third one. Sound covers one kilometre in three seconds. Where was the bang? How many places are possible?
+++ hint
The first and the third listener give a line.
+++
The points with equal distances from $(1, 0)$ and $(0, 2)$: $(x - 1)^2 + y^2 = x^2 + (y - 2)^2$, so $-2x + 1 = -4y + 4$ and $x = 2y - \frac32$.

The first and the second listener: the difference is one kilometre, so $2a = 1$, $2c = 2$, $b^2 = c^2 - a^2 = \frac34$. The curve is $4x^2 - \frac43y^2 = 1$ with $x > 0$. Insert:
$$\begin{gathered}
4\left(2y - \tfrac32\right)^2 - \tfrac43y^2 = 1, \\[2pt]
\text{so}\quad \tfrac{44}3y^2 - 24y + 8 = 0, \\[2pt]
11y^2 - 18y + 6 = 0 .
\end{gathered}$$
So $y = \frac{9 \pm \sqrt{15}}{11}$, about $1.170$ and $0.466$. The first one gives $x = 2y - \frac32 \approx 0.841 > 0$. The second one gives $x \approx -0.568 < 0$, which belongs to the other branch, where the second listener would have heard it first.

So there is one place, about $(0.84, \, 1.17)$. *Without the sign one would have found two.*
:::

:::write focal-chords proof | Lines through a focus
A line through a focus $F$ of an ellipse meets it in $P$ and $Q$. Show that
$$\frac1{|F - P|} + \frac1{|F - Q|}$$
is the same number for all lines through $F$. Which number is it for the ellipse with the half axes $a$ and $b$?
+++ hint
In which directions from $F$ are $P$ and $Q$?
+++
Let first $a > b$. Then $e = \frac ca$ is positive. Take the line $\ell$ as in the text, and turn the picture so that $F$ is at $0$ and $\ell$ is the line $x = -q$. If $P$ is in the direction $\theta$, then $Q$ is in the direction $\theta + 180^\circ$, because $F$ is inside the ellipse. By the claim
$$\frac1{|F - P|} + \frac1{|F - Q|} = \frac{1 - e\cos\theta}p + \frac{1 + e\cos\theta}p = \frac2p .$$
This does not depend on $\theta$. For $\theta = 90^\circ$ one sees that $p$ is the distance from $F$ to the point of the ellipse straight above it. Insert $x = c$ into the equation: $\frac{y^2}{b^2} = 1 - \frac{c^2}{a^2} = \frac{b^2}{a^2}$, so $p = \frac{b^2}a$. The number is $\frac{2a}{b^2}$.

For $a = b$ the ellipse is a circle with the centre $F$, and the number is $\frac2a$. This is the same formula.
:::
