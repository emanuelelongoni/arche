---
id: dev.geo.conics.chains.another-measure
title: When does a chain of tangents close?
status: draft
commission: the reading "when-chain-tangents-close" of the inquiry "conics" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.conics.chains.another-measure/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.conics.triangles.five-tangents, dev.geo.conics.box.always-twenty, dev.ana.deriv.mean-value.two-cameras, dev.ana.integral.fundamental-one.broken-milometer]
---

Around our table, $8$ long and $6$ wide, draw circles with the same centre. In each of them make a chain: begin at a point of the circle, draw a line that touches the table, go on from its end, always with the table on your left.

In the circle of radius $7$ the chain is home after three steps, wherever it begins. In the circle of radius $5$ it is home after four, wherever it begins. In a circle of radius about $4.1946$ it is home after six steps, again from every point.

*Is there one reason for all numbers of steps?*

::live geo-conics/own-chain

:::write guess line | Write your guess
Look at the length of the steps. In general they are not equally long. (On paper begin in the circle of radius $5$ at $(4, 3)$, a corner of the rectangle of $8$ by $6$. In the picture above the beginning moves by whole degrees. There $37^\circ$ comes close to this corner.) And yet the number of steps does not depend on the beginning. What could be "equal" about the steps? In which picture would the theorem be clear?
:::

## The case where it is clear

Let the inner curve be a circle with the *same centre* as the outer one. Then all steps are equal, and each step is a turn by the same angle. If one point is home after $n$ steps, $n$ times the angle is a multiple of $360^\circ$, and then all points are home.

So it would be enough to turn every picture into this one. *Can one move the plane so that both ellipses become circles with one centre?* The movement must carry straight lines to straight lines. An affine map, that is a linear map followed by a shift, can make one of the two ellipses a circle. But the other one then stays an ellipse in general. For if an affine map makes both of them circles with one centre, then one of the two circles is a scaled copy of the other, from the centre. So the same was true of the two ellipses before. (For [a ring of beads between two circles](/read/dev.geo.circles.beads.four-in-a-ring) there is a movement that gives both circles one centre. It is an inversion. It does not keep straight lines, but beads do not need them.)

So with affine maps the picture cannot be changed enough. *But nobody forces us to measure the circle with the usual ruler.* What we need is only this: a way of measuring arcs such that each step has the same length. In this measure the step is a turn.

## A chord turns a little

An affine map lets us assume that the outer curve $S$ is a circle of radius $1$. It carries tangents to tangents, and the chain to the chain. Inside lies an ellipse $D$.

Take a chord from $P$ to $P'$ that touches $D$ in $M$. Now let it [turn a little][^turn], so that it still touches $D$. Then $P$ and $P'$ move on the circle.

[^turn]: ![turn]
  At each instant the chord turns about its present point of contact $M$. The end that is farther from $M$ moves faster.

:::pause
What is the quotient of the speeds of $P'$ and $P$ at this instant? Measure both per radian by which the chord turns. For a very small turn the chord turns about $M$, up to an error that is small even against the turn. A chord makes equal angles with the circle at both ends.
+++
A point at the distance $\varrho$ from $M$ moves by $\varrho \cdot \varepsilon$ across the chord, if the chord turns by the small angle $\varepsilon$, up to such an error. To stay on the circle the end has to move along the circle, and this divides the way by $\sin\delta$, if $\delta$ is the angle between the chord and the circle. (For a diameter $\delta = 90^\circ$, and nothing changes.) This angle is the same at both ends. So the two speeds have the quotient $|P'M| : |PM|$.
:::

Let a *density* be a positive continuous function $g$ on the circle by which the length of each small arc is multiplied. It does what we want if

$$g(P) \cdot |PM| = g(P') \cdot |P'M|$$

for every chord that touches $D$. *Then both ends always cover the same new length, and the new length of the step from $P$ to $P'$ does not change.*

Where does one find such a $g$? It should belong to the point $P$ alone. But $M$ depends on the chord.

:::pause
Let $q(X) = 0$ be the equation of degree two of the ellipse $D$, with $q > 0$ outside. Go along the tangent through $P$, $M$ and $P'$. What does $q$ look like on this line?
+++
On a line $q$ is a polynomial of degree two in $x$, the distance from $M$ with a sign: positive on the one side of $M$ and negative on the other. The line touches $D$ in $M$ and otherwise runs outside. So $q$ is zero in $M$ and positive elsewhere, which means a *double zero*: $q = k\,x^2$ with a number $k > 0$. So $\sqrt{q(P)} = \sqrt k\,|PM|$ and $\sqrt{q(P')} = \sqrt k\,|P'M|$.
:::

So $\sqrt q$ has the same quotient as the distances from $M$, and it is a number that belongs to the point. *Take $g = \frac1{\sqrt q}$.* Near $D$ the function $q$ is small and the density large. So a small piece of the new length is a very small piece of the usual length there.

:::atom geo.conics.tangent-map | A measure that the steps keep
Let $S$ be the unit circle and $D$ an ellipse inside it with the equation $q = 0$, where $q$ is a quadratic polynomial that is positive outside $D$. Write the points of $S$ as $e(\theta) = (\cos\theta, \sin\theta)$, let $g(\theta) = q(e(\theta))^{-1/2}$, and let $G(\theta) = \int_0^\theta g(t)\,dt$. Let $e(\Phi(\theta))$ be the next point of the chain after $e(\theta)$, where $\Phi$ is continuous and $0 < \Phi(\theta) - \theta < 2\pi$. Then there is a number $\gamma$ with

$$G(\Phi(\theta)) = G(\theta) + \gamma \quad\text{for all } \theta .$$
:::

:::pause
We argued with small movements. Do it with derivatives. Let the chord have the direction $e'(\psi)$ perpendicular to $e(\psi)$ and the signed distance $H(\psi)$ from the centre, with its ends at the angles $\alpha = \psi - \arccos H$ and $\beta = \psi + \arccos H$. Let $w = \sqrt{1 - H^2}$ be half its length. The point of contact is $M = H\,e(\psi) + H'e'(\psi)$. Calculate $\alpha'$ and $\beta'$, and compare with $|PM|$ and $|P'M|$.
+++
$\alpha' = 1 + \frac{H'}w = \frac{w + H'}w$ and $\beta' = 1 - \frac{H'}w = \frac{w - H'}w$. The ends are $H\,e \mp w\,e'$. So $|PM| = w + H'$ and $|P'M| = w - H'$, both positive because $M$ is strictly between the ends. So
$$g(\alpha)\,\alpha' = \frac{1}{\sqrt k\,(w + H')} \cdot \frac{w + H'}w = \frac1{\sqrt k\,w} = g(\beta)\,\beta' .$$
So $G(\beta(\psi)) - G(\alpha(\psi))$ has the derivative $0$. It is constant.
:::

Here $H(\psi)$ is the greatest value of $\langle X, e(\psi)\rangle$ on $D$. That it can be differentiated, and that the point of contact is as stated, [is a short calculation](/atom/geo.conics.tangent-map.proof).

## A turn in disguise

Let $L = \int_0^{2\pi} g(t)\,dt$ be the new length of the whole circle. In the new measure [every step has the same length $\gamma$][^marks].

[^marks]: ![marks]
  The circle of radius $7$ with twelve marks at equal steps of the new measure. Each step of the chain goes on by four marks.

:::pause
When is a point home after $n$ steps?
+++
After $n$ steps the new length $n\gamma$ has been covered. The point is home exactly if $n\gamma$ is a multiple of $L$. *This condition does not contain the point.*
:::

:::atom geo.conics.poncelet | Poncelet's theorem for two ellipses
Let $D$ be an ellipse inside an ellipse $S$, and let $T$ be the map of $S$ that goes from each point along the tangent of $D$ with $D$ on its left to the next point of $S$. Let $n \ge 1$. If $T^n(P_0) = P_0$ for one point $P_0$ of $S$, then $T^n(P) = P$ for all points $P$ of $S$.
:::

Jean-Victor Poncelet found this theorem as a prisoner of war in Russia, in 1813, without any books. His proof was different.

For triangles we had [a proof with five tangents](/read/dev.geo.conics.triangles.five-tangents). It says more about conics, but it works only for three steps. The new proof does not care how many steps there are. The price is an integral. *But one never has to find a formula for it.* It is enough that it exists.

::drills measure

## Which circles?

We return to the circles around the table. As one chain decides for all, we may begin at the most convenient point.

:::atom geo.table.centred-circle | Three steps and four steps
Let $D$ be the ellipse with the half axes $a > b$, and $S$ the circle with the same centre and the radius $R > a$. All chains close after three steps if and only if $R = a + b$, and after four steps if and only if $R^2 = a^2 + b^2$.
:::

Begin at the top $(0, R)$. The line $y = R - mx$ touches the ellipse if $R^2 = a^2m^2 + b^2$, so if $m^2 = \frac{R^2 - b^2}{a^2}$. It meets the circle again at the height $h = R\,\frac{1 - m^2}{1 + m^2} = R\,\frac{a^2 + b^2 - R^2}{a^2 - b^2 + R^2}$, and the line with the slope $m$ meets it at the same height. The chain closes after three steps if the level line at this height touches the ellipse. This is the case for $h = -b$, and $h = -b$ becomes $(R - a - b)(R + a - b)(R + b) = 0$. (The third side also touches the ellipse if $h = b$. But this gives $R = b$, $a - b$ or $-a - b$, and none of these is larger than $a$.)

:::pause
Four steps: begin at the top $P = (0, R)$. Let the chain go to $Q$ and then to $P_2$. By symmetry the chain in the other direction is the mirror image. Where must $P_2$ be, if the chain closes after four steps? What does this say about the two tangents through $Q$?
+++
After two steps forwards and after two steps backwards one is at the same point, so $P_2$ is its own mirror image. It is not the top, so it is the bottom $(0, -R)$. Then $Q$ sees the top and the bottom, the ends of a diameter, under a right angle (Thales). So the two tangents through $Q$ are perpendicular, and [the points from which this is so](/read/dev.geo.conics.box.always-twenty) have the distance $\sqrt{a^2 + b^2}$ from the centre. Read backwards, the argument gives the converse.
:::

For the closed paths with four bounces that we found on the elliptic table, the tangents at the bounces form a rectangle, and [the corners of all these boxes are on one circle](/read/dev.geo.conics.box.always-twenty). It is also the circle in which four steps close. The two are the same picture: four tangents that form a rectangle.

## Back to the ball

A ball on an elliptic table [touches a smaller ellipse with the same foci with each line of its path](/read/dev.geo.conics.table.never-forgets), if its lines pass neither between the foci nor through one of them. So its path is a chain of tangents. By Poncelet's theorem, if one path around this inner ellipse is closed after $n$ bounces, all are. And the lengths?

:::atom geo.table.equal-lengths | Equal lengths
Let $S$ and $D$ be ellipses with the same foci and different half axes, $D$ inside $S$, and suppose that all chains close after $n \ge 3$ steps. Then all closed chains have the same length.
:::

Is every such chain the path of a ball? Yes. Let a line of the chain come to a corner $P$. A reflection keeps the product $k$ of the *signed* distances from the foci. Here $k$ is the square of the short half axis of $D$, and all lines with this $k$ touch $D$. So the mirror image of the line touches $D$, too. So the mirror at the tangent of $S$ in $P$ carries the two tangents of $D$ through $P$ to these two tangents. It cannot keep one of them in place. For it keeps only the tangent of $S$ and the normal. The tangent of $S$ does not meet $D$. And if the normal were one of the two, the other one would have to stay in place, too, so it would be the tangent of $S$. So the mirror exchanges the two tangents, and this is the law of the ball. Moreover the corners move differentiably if the beginning does, because the angle $\alpha$ from above has a positive derivative.

:::pause
Let the corners $P_0, \dots, P_{n-1}$ of the closed path move together, and let $u_i$ be the unit vector from $P_i$ to $P_{i+1}$. The length of the piece from $P_i$ to $P_{i+1}$ has the derivative $\langle P_{i+1}' - P_i', u_i\rangle$. Add all pieces and collect what belongs to $P_i'$.
+++
The derivative of the whole length is the sum of the terms $\langle P_i', u_{i-1} - u_i\rangle$. The ball is reflected at $P_i$. So $u_i$ is the mirror image of $u_{i-1}$ in the tangent, and $u_{i-1} - u_i$ is perpendicular to the tangent. But $P_i'$ has the direction of the tangent. So each term is zero. The length is constant.
:::

*The table was the first case: on it [every closed path with four bounces whose tangents form a rectangle has the length $20$](/read/dev.geo.conics.box.always-twenty).* There we found it with a rectangle, and it seemed to belong to the number four. Now one sees that only the law of the mirror was needed.

::drills chains

:::write whole-proof proof | The theorem of Poncelet, from memory
Let $S$ be the unit circle and $D$ an ellipse inside it, and $q = 0$ its equation, where $q$ is a polynomial of degree two with $q > 0$ outside. You may use that the ends $e(\alpha(\psi))$ and $e(\beta(\psi))$ of the chord that touches $D$ in $M(\psi)$ move with $\alpha' = \frac{|PM|}w$ and $\beta' = \frac{|P'M|}w$, where $w$ is half the length of the chord, and that every point of $S$ is the first end of exactly one such chord. Show without looking back: if the chain from one point is home after $n$ steps, so is the chain from every point.
+++ hint
How does $q$ look on the line of the chord?
+++ hint
Find a function $g$ on the circle with $g(\alpha)\alpha' = g(\beta)\beta'$, and integrate it.
+++
On the line of the chord $q$ is a polynomial of degree two in the distance $x$ from $M$, taken with a sign. It is zero at $x = 0$ and positive elsewhere. So $q = kx^2$ with $k > 0$, which may depend on $\psi$. So $\sqrt{q(P)} = \sqrt k\,|PM|$ and $\sqrt{q(P')} = \sqrt k\,|P'M|$.

Let $g(\theta) = q(e(\theta))^{-1/2}$. This is positive and continuous, because $q > 0$ on $S$. Then $g(\alpha)\alpha' = \frac1{\sqrt k\,w} = g(\beta)\beta'$. With $G(\theta) = \int_0^\theta g$ the function $G(\beta(\psi)) - G(\alpha(\psi))$ has the derivative zero, so it is a constant $\gamma$. So each step from an angle $\theta$ to the angle $\Phi(\theta)$ satisfies $G(\Phi(\theta)) = G(\theta) + \gamma$. After $n$ steps $G$ has grown by $n\gamma$.

Let $L = \int_0^{2\pi} g$. As $g$ has the period $2\pi$, $G(\theta + 2\pi j) = G(\theta) + jL$ for whole $j$. The function $G$ is strictly increasing. So the point is home after $n$ steps, that is, the angle has grown by $2\pi j$ for some whole $j$, exactly if $n\gamma = jL$ for some whole $j$. This condition does not contain $\theta$. If it holds for one point, it holds for all.
:::

:::recall guess
The steps are equal in another measure of the circle, one with a density. In this measure every step is the same turn. This was your guess about what is equal in all steps:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a picture cannot be made simple by moving it, change the measure on it.
- Suppose that a map of a circle onto itself is continuous, has a continuous inverse, and keeps the sense of going around and the lengths for a positive continuous density. Then it is a turn in disguise. For a turn all points behave alike.
- On a tangent a quadratic function has a double zero. So its root measures the distance from the point of contact.
- An integral can be useful without being calculated.
:::

## Problems

::problem x.geo.table.six-steps

:::write two-inner-ellipses proof | Two inner ellipses with one measure
Let $S$ be the unit circle and let $D$ and $D'$ be ellipses inside it with the equations $q = 0$ and $q' = 0$, where $q$ and $q'$ are polynomials of degree two, positive outside. Suppose that $q' = c\,q$ on $S$ with a number $c > 0$. Let $T$ and $T'$ be the steps of the chains around $D$ and around $D'$.

(a) Show that $T'T = TT'$.

(b) Someone goes one step around $D$, then one around $D'$, and so on, in turn. After $2n$ steps they are home. Show that this is then so from every starting point.

(c) Show that $D$ with the half axes $a, b$ and $D'$ with the half axes $a', b'$, both with the centre $0$ and the same axes as the coordinates, satisfy the assumption with $q = \frac{x^2}{a^2} + \frac{y^2}{b^2} - 1$ and $q' = \frac{x^2}{a'^2} + \frac{y^2}{b'^2} - 1$ if $\frac1{a'^2} - 1 = c\left(\frac1{a^2} - 1\right)$ and $\frac1{b'^2} - 1 = c\left(\frac1{b^2} - 1\right)$.
+++ hint
(a) Compare the two densities $g$ and $g'$. In which measure are both steps turns?
+++ hint
(c) On $S$ one has $x^2 + y^2 = 1$.
+++
(a) On $S$ we have $g' = \frac1{\sqrt{q'}} = \frac1{\sqrt c}\,g$. So $G' = \frac1{\sqrt c}G$. The step around $D$ raises $G$ by a number $\gamma$. The step around $D'$ raises $G'$ by a number $\gamma'$, so it raises $G$ by $\sqrt c\,\gamma'$. In both orders $G$ grows by $\gamma + \sqrt c\,\gamma'$. As $G$ is strictly increasing, both orders lead to the same angle.

(b) After $2n$ steps $G$ has grown by $n(\gamma + \sqrt c\,\gamma')$. The point is home exactly if this is a whole multiple of $L = \int_0^{2\pi} g$. The condition does not contain the point.

(c) On $S$ we have $q = \frac{x^2}{a^2} + \frac{y^2}{b^2} - 1 = \left(\frac1{a^2} - 1\right)x^2 + \left(\frac1{b^2} - 1\right)y^2$, because $1 = x^2 + y^2$. The same holds for $q'$. By assumption the coefficients of $q'$ are $c$ times those of $q$.

*So one can change the inner ellipse at every step, as long as all of them give the same measure.* Poncelet proved his theorem in this generality.
:::

:::write never-closing proof | A chain that never closes
Suppose that the chain from some point is not home after any number of steps. Show that the points of *every* chain come as near to each point of $S$ as one likes.
+++ hint
Measure $S$ with the new measure, with the whole length $1$. Then a step goes on by a fixed number $\rho$. What do you know about $\rho$?
+++ hint
Divide the circle into $N$ arcs of equal new length, and look at $N + 1$ points of the chain.
+++
Let $\tau = \frac GL$. In this measure the whole circle has the length $1$, and a step goes on by $\rho = \frac\gamma L$. If $\rho$ were rational, $\rho = \frac jn$, all chains would be home after $n$ steps. So $\rho$ is irrational.

Let $N \ge 1$ be a whole number. Divide the circle into $N$ arcs of the length $\frac1N$ in the new measure, each with its first end and without its last. Of the first $N + 1$ points of the chain two lie in the same arc, say those after $i$ and after $j$ steps, $i < j$. Then $m = j - i$ steps go on by a number $\sigma$ with $|\sigma| \le \frac1N$, up to whole turns. And $\sigma \ne 0$, since $\rho$ is irrational. So the points after $m, 2m, 3m, \dots$ steps go around the circle in one direction by steps of the length $|\sigma| \le \frac1N$. So each point of the circle has one of them at most $\frac1N$ away, in the new measure.

As $N$ was arbitrary, the chain comes as near to each point as one likes, in the new measure. The function $\tau$ has a continuous inverse. So this is also true in the usual measure.
:::
