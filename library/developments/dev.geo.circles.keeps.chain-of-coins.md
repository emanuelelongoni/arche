---
id: dev.geo.circles.keeps.chain-of-coins
title: What does inversion keep?
status: draft
commission: the reading "what-inversion-keep" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.keeps.chain-of-coins/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.parts.two-that-run-round]
---

In a circle of radius $1$ lie two circles of radius $\frac12$ side by side. Above them is a gap. Put a circle into it that touches all three. Then put one between this circle, the large one and the left half. Then the next one into the new gap, and so on.

[The radii are $\frac13, \frac16, \frac1{11}, \frac1{18}$.][^chain] One can calculate each of them from the ones before, with square roots on the way. The roots always disappear. *Why should all these radii be one divided by a whole number?*

[^chain]: ![chain]
  The chain between the large circle and the left half. The numbers are one divided by the radius.

:::write guess line | Write your guess
What is the next radius after $\frac13, \frac16, \frac1{11}, \frac1{18}$? And how high above the middle line is the centre of a circle of this chain, if one measures with its own diameter?
:::

## Turning a circle inside out

We look for another picture of the same figure, one that is easy. A mirror gives no easier picture. But there is something like a mirror for a circle.

Take a circle with the centre $c$ and the radius $r$. The *inversion* in this circle sends a point $z \ne c$ to the point $I(z)$ on the same ray from $c$ with

$$|z - c| \cdot |I(z) - c| = r^2 .$$

What is near the centre goes far away, and what is far goes near. The points of the circle stay. If one does it twice, everything is back.

The centre itself has no place to go. So we add one point $\infty$ to the plane, and say that $c$ and $\infty$ are exchanged. *Each line goes through $\infty$, and no circle does.*

In complex numbers $I(z) = c + \dfrac{r^2}{\overline{z - c}}$. For the unit circle this is $\dfrac1{\bar z} = \dfrac z{|z|^2}$.

::live geo-circles/own-invert

:::pause
Pull the circle until it goes through the centre of the inversion. What becomes of its image? And what happens to the image of the centre?
+++
The image becomes larger and larger, and in the end it is a straight line. It has to be so: the circle contains $c$, and so its image contains $\infty$.

The small ring is the image of the centre. It stays at a finite place, at the distance $\frac{r^2}s$ from $c$, if $s$ is the radius of the circle. The line crosses the way from $c$ to the ring in its middle, at the distance $\frac{r^2}{2s}$. A line has no centre at all, and as long as the image is a circle, the ring is not its centre. (If the circle has the centre $c$, its image has this centre, too, and the ring has gone to $\infty$.) *An inversion does not know what a centre is.* This is the trap on this page.
:::

## One equation for circles and lines

Why is the image of a circle again a circle, or a line? One can do it with similar triangles, in several cases. It is shorter to write circles and lines with *one* equation:

$$\alpha|z|^2 - 2\operatorname{Re}(\bar wz) + \gamma = 0 \qquad\text{with real } \alpha, \gamma \text{ and } |w|^2 > \alpha\gamma .$$

:::pause
Which circle is this for $\alpha \ne 0$? Which line is it for $\alpha = 0$? What does it mean for the figure that $\gamma = 0$?
+++
For $\alpha \ne 0$ divide by $\alpha$ and complete the square. This gives $\bigl|z - \frac w\alpha\bigr|^2 = \frac{|w|^2 - \alpha\gamma}{\alpha^2}$. So it is the circle with the centre $\frac w\alpha$ and the radius $\frac{\sqrt{|w|^2 - \alpha\gamma}}{|\alpha|}$. Every circle can be written in this way.

For $\alpha = 0$ we have $w \ne 0$, and $\operatorname{Re}(\bar wz) = \frac\gamma2$ is a line perpendicular to the arrow $w$. And $\gamma = 0$ means that $z = 0$ satisfies the equation, so the figure goes through $0$.
:::

Now take the inversion in the unit circle. A point $\zeta \ne 0$ of the plane is in the image exactly if $z = \frac\zeta{|\zeta|^2}$ satisfies the equation. Put it in and multiply by $|\zeta|^2$:

$$\alpha - 2\operatorname{Re}(\bar w\zeta) + \gamma|\zeta|^2 = 0 .$$

*The inversion only exchanges $\alpha$ and $\gamma$.* That is the whole proof. The condition $|w|^2 > \alpha\gamma$ does not notice the exchange. The two points left out fit, too. The new equation holds for $0$ exactly if $\alpha = 0$, that is, if the old figure is a line and contains $\infty$. And the new figure is a line and contains $\infty$ exactly if $\gamma = 0$, that is, if the old one contains $0$. So the image is again a circle or a line. A figure through $0$ becomes one through $\infty$, and the other way round.

Every other inversion is this one between a shift with a stretching and the way back: apply $T(z) = \frac{z - c}r$, invert in the unit circle, and apply $T^{-1}$. These carry circles to circles and lines to lines. So the result holds for all inversions.

:::atom geo.inversion.circles | Where the centre and the radius go
Let $I$ be the inversion with the centre $c$ and the radius $r$. A line through $c$ goes to itself, and another line goes to a circle through $c$. A circle through $c$ goes to a line. A circle with the centre $a$ and the radius $s \ne |a - c|$ goes to the circle with the centre and the radius

$$c + \frac{r^2}{|a - c|^2 - s^2}\,(a - c), \qquad \frac{r^2}{\bigl||a - c|^2 - s^2\bigr|}\,s .$$
:::

One gets the formula from the equation with $\alpha = 1$, $w = a$ and $\gamma = |a|^2 - s^2$, if one takes $c = 0$ and $r = 1$.

:::pause
Look at the two results side by side. What happens to the arrow from $c$ to the centre, and what happens to the radius? Where does the *point* $a$ go?
+++
Both are multiplied by the same number $\frac{r^2}{|a - c|^2 - s^2}$, only that the radius loses the sign. The sign is minus if $c$ lies inside the circle.

The point $a$ goes to $c + \frac{r^2}{|a - c|^2}(a - c)$. In this the $s^2$ is missing. So the centre never goes to the centre. (For $a = c$ it goes to $\infty$.) But we do not need it: *seen from $c$, the length of the arrow to the centre and the radius get the same positive factor. The arrow is turned round if $c$ lies inside.*
:::

A line at the distance $h > 0$ from $c$ goes to a circle through $c$. Its point opposite to $c$ comes from the nearest point of the line. So the diameter is $\frac{r^2}h$, and the radius is $\frac{r^2}{2h}$.

::drills image

## What may be carried back

What else survives? Two things that we shall use, and three that one would like to use and may not.

- **Touching survives.** Two circles touch if they have exactly one common point, and an inversion is a bijection. With $\infty$ this also holds for lines: *two parallel lines touch at $\infty$.*
- **Angles survive** up to the sense of turning. Let $z \ne c$. For a small step $h$ the difference $I(z + h) - I(z)$ is almost $-r^2\,\bar h / \overline{(z - c)}^{\,2}$. So small steps are mirrored, turned and stretched, all in the same way. ([The proof](/atom/geo.inversion.circles.proof) is Step 4 there.)
- **Lengths** do not survive, **centres** do not, and **straightness** does not.

::drills survive

## The chain becomes a stack of coins

In our figure the large circle and the left half are in every step. They touch at the point $-1$. This is where it becomes tight. *So send this point to infinity.*

Take the inversion with the centre $-1$ and the radius $1$. We measure all distances from $-1$.

:::pause
The large circle cuts the middle line at the distances $0$ and $2$, the left half at $0$ and $1$, and the right half at $1$ and $2$. What are the images of the three circles?
+++
The first two go through the centre, so they become lines. By symmetry these are perpendicular to the middle line, at the distances $\frac12$ and $1$. The right half goes to the circle with the diameter from $\frac12$ to $1$. *It stands between two parallel walls and touches both.* Its radius is $\frac14$ and its centre is at the distance $\frac34$.
:::

Each circle of the chain touches the large circle, the left half and the one before. So its image touches both walls and the coin before. [It is not a line.][^no-line] Between two walls only one size of circle fits, and next to a coin there are two places, one above and one below. The first circle of the chain lies in the upper gap. As the centre of the inversion is on the middle line, points above this line stay above it. So the first new coin stands on the image of the right half. From then on the lower place is taken by the coin before the last, and the next coin goes on top. *All images are equal coins of radius $\frac14$, one on top of the other.*

[^no-line]: A line that touches both walls is parallel to them, since then its only common point with each of them is $\infty$. The only lines in this direction that touch the coin before are the two walls. And the image is neither of them, because the circle is different from the two fixed ones.

::live geo-circles/own-chain

Count the coins upwards from the image of the right half, which gets the number $0$. [The coin with the number $n$][^stack] has its centre at $\frac34 + \frac n2i$, seen from $-1$. Now go back with the same inversion. The factor is

[^stack]: ![stack]
  The same figure before and after the inversion with the centre at the point on the left. The two circles that touch there become two walls.

$$\frac1{\bigl(\frac34\bigr)^2 + \bigl(\frac n2\bigr)^2 - \bigl(\frac14\bigr)^2} = \frac4{n^2 + 2} .$$

So the circle with the number $n$ has the radius

$$\rho_n = \frac4{n^2 + 2} \cdot \frac14 = \frac1{n^2 + 2} .$$

:::pause
Check this for $n = 0, 1, 2, 3, 4$. How high above the middle line is its centre, in units of the diameter of the circle?
+++
$\frac12, \frac13, \frac16, \frac1{11}, \frac1{18}$, as it should be. The next one is $\frac1{27}$.

The height of the coin is $\frac n2$, and it gets the same factor. So the height of the centre is $\frac{2n}{n^2 + 2} = 2n\rho_n$. *The centre of the circle with the number $n$ is exactly $n$ of its own diameters above the middle line.* In a stack of equal coins nobody would be surprised by that.
:::

The point $-1$ lies outside every circle of the chain, so all factors are positive, and we need not think of the sign.

::drills choose-centre

:::write whole-proof proof | From one equation to the chain
Show without looking back that an inversion in the unit circle carries circles and lines to circles and lines. Then find the image of the circle with the centre $a$ and the radius $s \ne |a|$, and derive the radii of the chain.
+++ hint
Begin with $\alpha|z|^2 - 2\operatorname{Re}(\bar wz) + \gamma = 0$. For the chain use the point where two circles touch.
+++
The circles and the lines are the figures $\alpha|z|^2 - 2\operatorname{Re}(\bar wz) + \gamma = 0$ with $|w|^2 > \alpha\gamma$. For $z \ne 0$ put $z = \zeta/|\zeta|^2$ and multiply by $|\zeta|^2$. This gives $\gamma|\zeta|^2 - 2\operatorname{Re}(\bar w\zeta) + \alpha = 0$ with the same condition. The point $0$ lies on the figure exactly for $\gamma = 0$, when the image is a line, and $\infty$ lies on it exactly for $\alpha = 0$, when the image goes through $0$. So the image is the whole new figure.

The circle with the centre $a$ and the radius $s$ has $\alpha = 1$, $w = a$, $\gamma = |a|^2 - s^2$. Its image has the centre $\frac a\gamma$ and the radius $\frac{\sqrt{|a|^2 - \gamma}}{|\gamma|} = \frac s{|\gamma|}$.

For the chain put the point of contact of the large circle and the left half at $0$. The inversion in the unit circle turns these two into the lines $\operatorname{Re}z = \frac12$ and $\operatorname{Re}z = 1$, and the right half into the coin with the centre $\frac34$ and the radius $\frac14$. The images of the others touch both lines and the coin before. They are not lines themselves: such a line would be parallel to the two walls and touch the coin before, so it would be one of the walls. So they are circles with the radius $\frac14$, too. The first is above the middle line, because the inversion keeps the sign of the height, and each further one is not the one before the last. So the centres are $\frac34 + \frac n2i$. Here $\gamma = \frac9{16} + \frac{n^2}4 - \frac1{16} = \frac{n^2 + 2}4$, and the radius is $\frac14 : \gamma = \frac1{n^2 + 2}$.
:::

:::recall guess
The next radius is $\frac1{27}$, because the radius with the number $n$ is $\frac1{n^2 + 2}$. The centre is $n$ of its own diameters above the middle line. This was your guess:
:::

The whole numbers have not been explained away. They come from the squares of the heights in a stack. If one fills *all* gaps of the figure and not only one chain, there are again only whole numbers, and then [one needs another reason](/read/dev.geo.circles.radii.never-a-quarter).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Circles and lines are one kind of figure, with one equation. Together one may call them *generalised circles*. Those that go through $\infty$ are exactly the lines.
- The inversion in the unit circle exchanges the first and the last coefficient of this equation, and every other inversion is this one between a shift with a stretching and the way back. So each inversion carries this kind of figure to itself.
- It keeps touching and angles. It does not keep lengths, centres or straightness.
- If circles that make trouble go through one point, send this point to infinity. They become lines, and one may carry back everything that is said by touching alone.
:::

## Problems

:::write knife proof | The shoemaker's knife
Cut a circle and two smaller ones in it along their common diameter. The region between the three half circles was called a shoemaker's knife, *arbelos*, by the Greeks. Let $0 < p < 1$. Divide a diameter of length $1$ of a large circle into two pieces of the lengths $p$ and $1 - p$. They are the diameters of two circles, which touch each other from outside and the large one from inside. A chain begins with the second circle, which gets the number $0$. The circle with the number $1$ lies in the upper gap and touches all three. Each further circle touches the large one, the first one and the one before, and it is not the one before the last.

(a) Show that the centre of the circle with the number $n$ is $n$ of its own diameters above the line, whatever $p$ is.

(b) Compute the radius with the number $n$ for $p = \frac23$.
+++ hint
Put the point where the large circle and the first one touch at $0$, and use the inversion in the unit circle.
+++
(a) The large circle becomes the wall $\operatorname{Re}z = 1$, the first one the wall $\operatorname{Re}z = \frac1p$. The images of the others touch both walls and the one before. As in the chain above none of them is a line, so they are coins with the radius $s = \frac12\bigl(\frac1p - 1\bigr)$. The coin with the number $0$ has its centre on the middle line, the next one is above it, and no coin is the one before the last. So they are stacked upwards, and that with the number $n$ has its centre at the height $2ns$. Going back multiplies the radius and the height by the same positive number, as $0$ is outside of the coins. So the height is still $2n$ times the radius. Pappus of Alexandria knew this about 1700 years ago, and he had no inversions.

(b) For $p = \frac23$ the walls are at $1$ and $\frac32$, so $s = \frac14$ and the centres are $\frac54 + \frac n2i$. The factor is $1 : \bigl(\frac{25}{16} + \frac{n^2}4 - \frac1{16}\bigr) = \frac4{n^2 + 6}$, and the radius is $\frac1{n^2 + 6}$. These are $\frac16, \frac17, \frac1{10}, \frac1{15}, \dots$ Again they are one over whole numbers.
:::

:::write ptolemy proof | Four points and six distances
(a) Show that for the inversion in the unit circle $|I(z) - I(w)| = \dfrac{|z - w|}{|z||w|}$ for $z, w \ne 0$.

(b) Let $a, b, c, d$ be four different points. Show that $|a - c||b - d| \le |a - b||c - d| + |b - c||d - a|$.

(c) When does equality hold?
+++ hint
(b) Put $d$ at $0$. The triangle inequality holds for three points of the image.
+++
(a) $\overline{I(z) - I(w)} = \frac1z - \frac1w = \frac{w - z}{zw}$. Take absolute values.

(b) Shift the figure so that $d = 0$. For the images $a', b', c'$ we have $|a' - c'| \le |a' - b'| + |b' - c'|$. By (a) this says $\frac{|a - c|}{|a||c|} \le \frac{|a - b|}{|a||b|} + \frac{|b - c|}{|b||c|}$. Multiply by $|a||b||c|$, and write $|a| = |d - a|$ and so on.

(c) Exactly if $b'$ lies on the segment from $a'$ to $c'$. Then $a, b, c$ lie on the image of a line. So $a, b, c, d$ are on one circle or line $K$. Let $K$ be a line together with $\infty$, or a circle. The inversion with the centre $d$ carries $K$ without $d$ to a line, one to one and continuously in both directions, where the image of $\infty$ is $d$ itself. If one takes $b$ and $d$ out of $K$, two pieces are left. They go to the two sides of $b'$ on this line. So $b'$ lies between $a'$ and $c'$ exactly if $a$ and $c$ lie on different pieces.

*Equality holds exactly if all four points lie on one circle or line and $b$ and $d$ separate $a$ and $c$ on it.* On a line this means that exactly one of $b$, $d$ lies between $a$ and $c$, for the way over $\infty$ joins the two ends of the line. For a circle this is Ptolemy's theorem: *if four points on a circle are joined in their order around it, the product of the diagonals is the sum of the products of opposite sides.*
:::

:::write rods proof | Seven rods that draw a line
A point $O$ is fixed. Two rods of the length $a$ lead from $O$ to the hinges $A$ and $B$. Four rods of the length $b < a$ form a rhombus $APBQ$.

(a) Show that $O, P, Q$ lie on one line and that $|OP| \cdot |OQ| = a^2 - b^2$ in each position. (Take $A \ne B$ and $P \ne Q$.)

(b) A seventh rod holds $P$ on a circle that goes through $O$. On which curve does $Q$ move?
+++ hint
(a) All three points have equal distances from $A$ and $B$. Let $M$ be the middle of the rhombus.
+++
(a) $O$, $P$ and $Q$ have the same distance from $A$ and from $B$, so they lie on the line of all such points. Let $M$ be the middle of $PQ$ and of $AB$. With signs along this line $OP \cdot OQ = (OM - MP)(OM + MP) = |OM|^2 - |MP|^2$. By Pythagoras this is $(a^2 - |AM|^2) - (b^2 - |AM|^2) = a^2 - b^2$. It is positive, so $P$ and $Q$ are on the same side of $O$. So $Q$ *is the image of $P$ under the inversion with the centre $O$ and the radius $\sqrt{a^2 - b^2}$.*

(b) On a part of a straight line, because the circle of $P$ goes through the centre of the inversion. Charles-Nicolas Peaucellier found this machine in 1864. It was the first one with rods and hinges in a plane that draws a line exactly. James Watt's rods draw a curve that is almost straight.
:::
