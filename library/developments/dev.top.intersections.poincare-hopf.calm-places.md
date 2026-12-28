---
id: dev.top.intersections.poincare-hopf.calm-places
title: What do the zeros of a field add up to?
status: draft
commission: the reading "what-zeros-vector-field-add" of the inquiry "degree" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.intersections.poincare-hopf.calm-places/checks/
mathematics: dev.top.intersections.poincare-hopf.calm-places/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

A weather map shows the wind by small arrows. On a round earth there is always [a place without wind][^calm]. Now imagine a planet in the shape of a tyre, and one in the shape of a pretzel with two holes.

[^calm]: Otherwise each point could walk along its wind to the point opposite to it. [How often is a point covered?](/read/dev.top.degree.degree.needle-through-the-cloth)

:::write guess line
On which of the three planets must there be a place without wind? On the earth, can a single one be enough?
:::

The answers come from a number that one can read off at each such place. The numbers of all places together have a fixed sum, and only the shape of the planet decides which one.

## Around one calm place

Let $v$ be a continuous field of arrows in the plane, and let $v(a) = 0$. We suppose that no other zero is near $a$. Go once around $a$ on a small circle, against the clock, and watch the arrow. When you are back it points as at the beginning. So it has made a whole number of turns.

This number is the *index* of the zero. Around a source all arrows point outwards, and the arrow turns once with you. The same holds for a sink and for a whirl. At a pass the wind comes in from two opposite sides and leaves to the two others. There the arrow turns once *against* your direction, and the index is $-1$. There are [zeros of other kinds][^kinds], too.

[^kinds]: ![kinds]
  A source, a whirl, a pass and a dipole, with their indices. On the circle around the dipole the arrow turns twice.

:::atom top.intersections.index | The index of a zero
Let $v$ be continuous and without zeros near $a$, except perhaps at $a$. The number of turns of $v$ along a small circle around $a$, against the clock, is a whole number and is the same for all small circles.

If $v(a) = 0$ and $v$ has at $a$ a derivative $A$ with $\det A \ne 0$, the index is the sign of $\det A$.
:::

A smaller circle gives the same number, since the number of turns is whole and [cannot jump][^turns] as the circle shrinks. For the second part, on a very small circle $v(a + h)$ is almost $A h$. If $\det A > 0$, one can deform $A$ into a rotation without passing through a matrix with the determinant $0$, and then the arrow turns once with $h$. If $\det A < 0$, one can deform it into a reflection, and the arrow turns once backwards.

[^turns]: The number of turns of an arrow that is never zero does not change during a deformation. [What can integrals of differential forms detect?](/read/dev.ana.forms.winding.tongs-around-a-cable)

:::pause
What is the index of the field $v(x, y) = (x^2 + y^2, 0)$ at $0$?
+++
All arrows on the circle point to the right. The arrow does not turn at all, and the index is $0$. So a zero can have the index $0$. If one makes the field a little stronger to the right, it is gone.
:::

## Along a border

Now draw a large circle around several zeros. Put zeros into the circle and take them out, and lay two of them on the same place.

::live top-intersections/own-field

For a proof take a rectangle $R$, with finitely many zeros inside and none on the border. Cut it into small rectangles, so that no cut goes through a zero and each piece contains at most one. Go around each piece against the clock and add up the turns of the arrow. [Each cut][^cut] is used twice, in opposite directions, so it cancels. What is left is the way along the border of $R$.

[^cut]: ![cut]
  Two neighbours go along their common side in opposite directions.

In a piece without a zero the arrow does not turn in all, because one can shrink the way to a point, where nothing turns. In a piece with one zero one can deform the way into a small circle around it.

:::atom top.intersections.rotation-sum | The border knows the sum
Let $v$ be a continuous field on a rectangle, with finitely many zeros, all in the inside. The number of turns of $v$ along the border, against the clock, is the sum of the indices of the zeros.
:::

The same holds for a disc. Continue the field outside the disc, constant along each ray from the centre, and take a rectangle around the disc.

*So somebody who only knows the wind at the border of a country can say that there is a calm place inside, if the arrow turns along the border.* If it does not turn, one cannot say that there is none. A source and a pass together do not show at the border.

::drills zeros

## From the corners to the middles

A closed surface has no border. So which number can be left?

On a planet there is a further difficulty. In the plane one compares the arrow with a fixed direction, for example with east. On a curved surface nobody can say what the same direction is at another place. But near a point $P$ there is a natural direction to compare with, the one *away from* $P$. In the plane it turns once if one goes around. So the index is *one more than the number of turns of the arrow against this direction*. For a source this is $1 + 0$, and for a pass it is $1 - 2$. This makes sense on every surface, even if one cannot [tell left from right][^mirror] on it.

[^mirror]: If one looks from the other side, the clock and the turns of the arrow both change their direction, so the number stays the same.

Now take a surface that is glued from triangles, as [the tyre with seven towns](/read/dev.top.simplicial.torus.seven-towns). Let it have $V$ corners, $E$ edges and $F$ triangles. On such a surface there is always one field that one can draw at once. Let the wind blow from every corner to the middles of the edges, and from there to [the middles of the triangles][^middles].

[^middles]: ![middles]
  A source at each corner, a pass on each edge, a sink in each triangle.

At each corner there is a source. At the middle of an edge the wind comes in from the two ends and leaves into the two triangles, so there is a pass. In the middle of each triangle there is a sink. Hence the sum of the indices is
$$V - E + F.$$

:::pause
What does this give for the surface of a cube with a diagonal drawn on each face, and what for the tyre with seven corners, $21$ edges and $14$ triangles?
+++
The cube has $8$ corners, $12 + 6 = 18$ edges and $12$ triangles, so the sum is $2$. For the tyre it is $7 - 21 + 14 = 0$.
:::

[Can one write this field down?][^formula] One can, and it is even simple.

[^formula]: Cut each triangle into six by its medians. One of the six has the corners $P$ (a corner), $M$ (the middle of an edge) and $C$ (the centre). At the point $pP + mM + cC$ with $p + m + c = 1$ let the arrow be $pm(M - P) + mc(C - M) + pc(C - P)$. It is zero only at $P$, $M$ and $C$, and it runs along the sides, so the pieces fit together.

## Any field, any net

:::atom top.intersections.poincare-hopf | The zeros on a closed surface
Let a closed surface be glued from $F$ triangles, with $V$ corners and $E$ edges, and let $v$ be a tangent field on it with zeros only at corners. Then the sum of the indices at all corners is
$$V - E + F.$$
:::

A zero that lies elsewhere is no obstacle. Cut the triangles into smaller ones so that it becomes a corner.

For the proof look at a single triangle and [cut off its corners][^cornered] by small arcs. In the rest there is no zero, so along its border the arrow does not turn in all.

[^cornered]: ![cornered]
  One way around the triangle without its corners. At a corner it goes with the clock around this corner.

At a corner with the angle $\alpha$ go along the arc, against the clock around this corner. The direction away from the corner turns by $\alpha$. The arrow turns by $\alpha + 2 \pi \rho$, if $\rho$ is its number of turns *against that direction*. The number $\rho$ need not be whole, since it belongs only to a piece of a circle.

On the way around the triangle the arcs are run through the other way, so they count with a minus. The angles of a triangle have the sum $\pi$. So what the arrow turns along the three sides is
$$\pi + 2 \pi (\rho_1 + \rho_2 + \rho_3).$$

Now add this up over all triangles. *The sides cancel*, because two neighbours run through their common side in opposite directions. [If two triangles are glued like mirror images][^glued], the direction is the same, but the turns have the opposite sign, and they cancel, too. So
$$0 = F \pi + 2 \pi \sum \rho,$$
and the sum of all $\rho$ is $-\frac F2$. At each corner of the surface the index is $1$ plus the $\rho$ of the triangles there. The sum of the indices is therefore
$$V - \frac F2.$$

[^glued]: This happens on a surface on which one cannot tell left from right, such as the Klein bottle.

And this is $V - E + F$. For each triangle has three sides and each edge belongs to two of them, so $3F = 2E$. $\blacksquare$

The field did not occur in the result. *Each triangle contributes half a turn, whatever the wind does.* On a smooth closed surface the sum is this number as well, for every continuous field with finitely many zeros. That is the theorem of Poincaré and Hopf for smooth surfaces, which we do not prove here. If one draws two different nets on a smooth surface, one can use the same field for both. So $V - E + F$ depends on neither of them. It is the *Euler characteristic* of the surface.

## What the number forbids

On a sphere the number is $2$. So there is a calm place, as we know already, and now we know more. If all zeros are sources, sinks, whirls and passes, there are two more of the first three kinds than passes. In particular there are at least two calm places.

A single one is possible, but it must have the index $2$. Take [the wind][^one] that blows over a plane everywhere to the east, and carry it over to the sphere from the north pole. Then only the pole itself is calm, and there one sees a dipole.

[^one]: Each line from the pole $N$ to a point of the plane meets the sphere in one more point. In the coordinate $w = \frac 1z$ around the pole the wind $\dot z = 1$ becomes $\dot w = - w^2$, and this has the index $2$ at $0$.

On the tyre the number is $0$, and there is a field without any zero. It blows around the tyre at each point.

On the pretzel with two holes it is $-2$. So there is always a calm place, and if there are only sources, sinks, whirls and passes, there are at least two passes. The number does not say where they are.

If a surface has a field without zeros, its number is $0$. Among the connected closed surfaces only the tyre and [the Klein bottle][^klein] have this number.

[^klein]: It can be combed, too. [The Klein bottle can be combed](/atom/top.intersections.false-field.witness)

::drills surfaces

:::recall guess
On the round planet and on the pretzel there is always a place without wind, on the tyre there need not be one. On the earth a single one is enough, if the arrow turns twice around it.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The index of a zero is the number of turns of the arrow on a small circle around it. It is $1$ for a source, a sink or a whirl, and $-1$ for a pass.
- In a region of the plane the indices add up to the turns along the border. The proof cuts the region into pieces, and the cuts cancel.
- On a closed surface one compares the arrow with the direction away from the point. The indices add up to $V - E + F$.
- The proof looks at one triangle without its corners. The sum of its angles is half a turn, and the sides cancel.
:::

:::write whole-proof proof | The sum on a closed surface
A closed surface is glued from $F$ triangles and has $V$ corners and $E$ edges. Suppose that one can tell left from right on it, so that neighbouring triangles always run through their common side in opposite directions. Let $v$ be a tangent field with zeros only at corners. Prove that the sum of the indices is $V - E + F$.
+++ hint
How much does the arrow turn along the border of a triangle without its corners? How much of this happens at the corners?
+++
Take a triangle $T$ and cut off its corners by arcs with a small radius. In the rest $T'$ the field has no zero. Shrink the border of $T'$ inside $T'$ to a point. During this the arrow is never zero, and at the end it does not turn. So it does not turn in all along the border of $T'$.

Let $p$ be a corner of $T$ with the angle $\alpha$. Along the arc at $p$, against the clock around $p$, the direction away from $p$ turns by $\alpha$. Let the arrow turn by $2 \pi \rho$ against this direction. In all it turns by $\alpha + 2 \pi \rho$.

If one goes around $T'$ against the clock, one runs through the arcs with the clock around the corners. So the arrow turns along the three sides together by
$$(\alpha_1 + \alpha_2 + \alpha_3) + 2 \pi (\rho_1 + \rho_2 + \rho_3),$$
and the first bracket is $\pi$.

Add this up over all triangles. Each edge is run through twice, in opposite directions. The gluing carries the arrows of one triangle over to those of the other and does not change how much they turn. So the left side is $0$, and
$$0 = F \pi + 2 \pi \sum \rho.$$

The index at a corner $P$ of the surface is $1 + \sum \rho$, over all corners of triangles that are glued together in $P$. The sum over all $P$ is $V - \frac F2$. Since each triangle has three sides and each edge is the side of two triangles, $3F = 2E$. Hence $- \frac F2 = - \frac{3F}2 + F = -E + F$, and the sum is $V - E + F$.
:::

## Problems

:::write island proof | Peaks, passes and pits of an island
An island is the disc of all $x$ in the plane with $|x| \le 1$, and its height is a function $h$ that is twice continuously differentiable on a larger disc. On the shore it goes uphill inland: the gradient of $h$ satisfies $\nabla h(x) \cdot x < 0$ for $|x| = 1$. At each point where the gradient is $0$ the determinant of the second derivative is not $0$. Such a point is a peak, a pit or a pass. Show that
$$\text{peaks} + \text{pits} - \text{passes} = 1.$$
+++ hint
What is the index of the gradient at a peak, at a pit and at a pass? How does it turn along the shore?
+++
Let $v = \nabla h$. Its derivative at a point is the matrix of the second derivatives $H$, which is symmetric, with real eigenvalues $\lambda, \mu$. By assumption $\det H = \lambda \mu \ne 0$ at each zero of $v$. At a peak both are negative and at a pit both are positive, so $\det H > 0$ and the index is $1$. At a pass they have different signs, so the index is $-1$.

The zeros of $v$ are isolated, because $v$ has there an invertible derivative, and they form a closed set in the disc. So there are only finitely many. On the shore there is none.

Along the shore deform $v(x)$ into $-x$ by $(1 - t) v(x) - t x$. The product of this vector with $x$ is $(1 - t) \, v(x) \cdot x - t < 0$, so it is never $0$. So $v$ turns along the shore as often as $-x$, that is, once.

The number of turns along the shore is the sum of the indices inside. Hence the number of peaks and pits minus the number of passes is $1$.
:::

::problem x.top.intersections.powers
