---
id: dev.top.drawings.common-net.two-mapmakers
title: Does it matter how one draws on a surface?
status: draft
commission: the reading "does-drawing-matter" of the inquiry "surfaces" in docs/proposals/levels
checks: dev.top.drawings.common-net.two-mapmakers/checks/
mathematics: dev.top.drawings.common-net.two-mapmakers/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Two mapmakers have landed on a small planet. It is smooth and closed, but it need not be round. Each of them covers it with a *net*: finitely many corners, smooth lines from corner to corner that do not cross, and between the lines faces, each of which is a bent disc.

Anna has $5$ corners, $14$ lines and $7$ faces. Ben has $9$ corners and $20$ lines, and he has forgotten to count his faces. The two nets have nothing to do with each other.

:::write guess line
How many faces does Ben's net have? Say a number, or say why one cannot know it.
:::

Lines on a surface are drawn by somebody, and somebody else would have drawn others. So before one trusts a number that was read off a drawing, one has to know three things. Can such a drawing always be made? What happens where two drawings meet? And what do they have in common?

## A net on every surface

Around each point of a smooth surface there is a map of a small region on a flat sheet. On a flat sheet one can draw. But the surface has many sheets, and a line that ends at the edge of one sheet must go on in the next.

Take in each sheet a round disc. [Finitely many such discs][^covers] cover the whole surface, because it is compact. Their rims are circles on the sheets, and on the surface they are closed lines that cross each other. Rims can also touch, or cross infinitely often. But one may still choose the radii, and [almost every choice][^radii] gives only finitely many crossings.

[^covers]: ![covers]
  Three discs of an atlas. Each rim is a circle on its own sheet, and a bent line on the others.

[^radii]: On one rim look at the distance from the centre of another disc. The bad radii are among its values at points where it has the derivative $0$, and these values have [length zero in all](/atom/top.morse.sard).

Now look at a single disc on its sheet. Parts of the other rims run through it. Draw a vertical line through every point where something special happens: where two lines meet, where one ends, and [where one runs upright][^upright].

:::figure strips
Between two neighbouring vertical lines nothing special happens any more. There every line of the drawing is the graph of a function, and the graphs lie one above the other. So the disc falls into strips.
:::

[^upright]: For a bad position of the sheet these points could be infinitely many. Then turn the sheet a little.

Each strip has a lower graph, an upper graph and at most two upright sides. It is a disc. If one takes the strips of the first disc, those of the second disc that lie outside the first, and so on, they fit together to a net.

:::atom top.drawings.strips | A net on every smooth surface
On every closed smooth surface there is a net. If finitely many smooth lines are given, any two of which have only finitely many common points, then the net can be chosen so that each of them is made of lines of the net.
:::

The second sentence costs nothing. The given lines are simply added to the rims before the strips are cut. It will be the more useful one.

:::pause
Why can two graphs not cross between two neighbouring vertical lines?
+++
A crossing is a point where two lines meet. Through each such point there is a vertical line, so none lies strictly between two neighbours.
:::

## What a new line changes

Suppose that Anna goes on drawing. She has a [polygon of paper][^moves] in front of her, one of her faces, and adds something to it. She can put a new corner on a line. Then this line becomes two, and there is one corner more and one line more. She can draw a line from a corner into the face that ends at a new corner. Again there is one corner more and one line more, and the face is still in one piece. Or she draws a straight line across the face from corner to corner. Then there is one line more, and one face more.

[^moves]: ![moves]
  A corner on a line, a line that ends inside, a line across.

In all three cases
$$V - E + F$$
stays as it was, where $V$, $E$ and $F$ are the numbers of corners, lines and faces. So every net that Anna gets from hers by such steps has the number $5 - 14 + 7 = -2$.

But Ben's net does not arise from Anna's by adding something. Neither net contains the other. So lay one on top of the other and draw both. Each crossing becomes a corner. If the two nets have $X$ crossings, no corner of one lies on a line of the other, and both together are again a net, then this net has $V + V' + X$ corners. Each crossing cuts two lines, so there are $E + E' + 2X$ lines.

::drills counts

If only the number of crossings is finite!

## When two lines cross too often

Two straight lines cross once. Two circles cross at most twice. One would like to say that smooth lines either cross finitely often or run together for a while.

:::atom top.drawings.false-finite | False: smooth lines cross finitely often, or share a piece
There are two smooth lines in the plane with infinitely many common points and with no piece in common. One is the $x$-axis, and the other is the graph of
$$f(x) = e^{-1/x^2} \sin \tfrac 1x, \qquad f(0) = 0.$$
:::

The sine has a zero at each $x = \frac{1}{\pi k}$, and these points come as near to $0$ as one likes. The factor in front presses the wave so flat that [all its derivatives at $0$ are $0$][^flat]. So the graph is smooth there as well.

[^flat]: Each derivative is $e^{-1/x^2}$ times a polynomial in $\frac 1x$, $\sin \frac 1x$ and $\cos \frac 1x$. The exponential function wins against every power of $\frac 1x$.

Now take hold of the axis and lift it a little.

::live top-drawings/lifted

At the height $0$ there are infinitely many crossings, and at every other height only finitely many, however small it is. The drawing was not hopeless. It stood in one bad position.

This is not special to this wave. Let $f$ be any function on $[a, b]$ with a continuous derivative, and let $c$ be a height that $f$ does not take at a point with $f'(x) = 0$. Then $f$ takes the value $c$ only finitely often. And the bad heights, those that $f$ takes at a point with $f'(x) = 0$, are [together of length zero][^sard]. *So if one lifts blindly, one lifts well.*

[^sard]: One can cover them by intervals whose lengths add up to as little as one likes. [The theorem of Sard](/atom/top.morse.sard)

:::pause no
Can one hope that *every* sufficiently small height $c \ne 0$ is good, for every smooth $f$?
+++
Take the wave from above. It has crests of smaller and smaller height near $0$. At the height of a crest the lifted line touches the wave. So bad heights can come as near to $0$ as one likes. They are only rare.
:::

On a surface there is no direction in which one could lift everything at once. But there are winds. Choose finitely many smooth winds so that at each point some of them blow in independent directions. Let the net drift for a short time $s_1$ with the first wind, then for a time $s_2$ with the second, and so on. Small times $s_1, \ldots, s_N$ are the new heights.

:::atom top.drawings.nudge | A small push
Two drawings on a closed smooth surface are given. For almost all small $(s_1, \ldots, s_N)$ the pushed second drawing has only finitely many points in common with the lines of the first one. No corner of one lies on the lines of the other, and where two lines cross, they have different directions.
:::

::drills lines

## Both nets at once

Push Ben's net a little until it crosses Anna's finitely often. His numbers do not change by this, since the whole surface is moved and the net with it. Now all lines of both nets are finitely many smooth lines with [finitely many common points][^overlay]. So there is a net that contains them all.

[^overlay]: ![overlay]
  A piece of Anna's net, a piece of Ben's, and the new corners where they cross.

:::atom top.drawings.common-net | One net for both
Two nets on a closed smooth surface are given. After a push of the second one, as small as one likes, there is a third net that arises from each of them by dividing lines and faces.
:::

So whatever survives when lines and faces are divided is the same for Anna and for Ben.

Does the number $V - E + F$ survive? For the three steps above it does. But a face can be divided in a complicated way, and one would have to follow the pen through all of it. There is a count that does not look at the pen. It asks for the holes of the surface: into how many pieces it falls, how many independent loops do not bound anything, and how many closed skins there are. These are the dimensions of [three vector spaces][^holes] $H_0$, $H_1$ and $H_2$ that belong to the surface before anybody draws on it.

[^holes]: The homology of the surface, with coefficients in a field. A net calculates it from its corners, lines and faces, and $V - E + F$ comes out because each line either closes a loop or joins two pieces, and each face either fills a loop or closes a skin. [Homology from cells](/atom/top.cells.homology)

:::atom top.drawings.smooth-surfaces | One number for all nets
For every net on a closed smooth surface $M$
$$V - E + F = \dim H_0(M) - \dim H_1(M) + \dim H_2(M).$$
So all nets on $M$ have the same number $\chi(M)$. If $M$ is connected, it is homeomorphic to a sphere with $g$ handles, and $\chi(M) = 2 - 2g$, or to a sphere with $k \ge 1$ crosscaps, and $\chi(M) = 2 - k$.
:::

:::recall guess
Anna's number is $-2$. So $9 - 20 + F = -2$, and Ben has $9$ faces. The planet is a sphere with two handles, or one with four crosscaps.
:::

## The angle between two winds

The number can be found without a net as well. Let a wind blow over the planet, a continuous field of tangent arrows, with only finitely many calm places. Around a calm place walk once on a small circle, against the clock. The arrow makes a whole number of turns, and this is the [*index*](/atom/top.intersections.index) of the place. It is $1$ for a source and $-1$ for a pass, where the wind comes in from two sides and leaves to the two others.

What is the sum of the indices of all calm places? Take *two* winds $v$ and $w$, and a net on whose lines both of them blow everywhere. If a calm place lies on a line, push the net away from it.

Walk around one face, against the clock, and watch the angle from $w$ to $v$. On the whole way it changes by the turns of $v$ minus the turns of $w$. On the flat sheet of this face the turns of a wind along the border are [the sum of the indices inside](/atom/top.intersections.rotation-sum). So the change of the angle says how much the two sums differ in this face.

Now look at one line from both sides. The two neighbours see the same two arrows and [the same angle][^edge], but they walk along the line in opposite directions. What one of them gains, the other loses. If one adds up all faces, nothing is left.

[^edge]: ![edge]
  Two faces, one line. If the sheets of the two faces are mirror images of each other, both walk in the same direction, but then one sees the angle with the opposite sign. It cancels as well.

:::atom top.drawings.two-winds | Any two winds
Two continuous tangent fields on a closed smooth surface, each with finitely many zeros, have the same sum of indices.
:::

*Nobody needs to know the sum in order to see this.* But now a single wind is enough to find it.

## Water on a landscape

The best wind is one that comes from a landscape. Let $f$ be a smooth height on the surface, and let the arrow point uphill. It is calm at the critical points of $f$, where the ground is level. If the second derivative there is invertible, such a point is a pit, a pass or a peak. At pits and peaks the index is $1$, and at a pass it is $-1$.

Such a height always exists. Put the surface into a space with coordinates, and ask how far each point lies in a chosen direction. For [almost every direction][^tilt] all level points are pits, passes and peaks.

[^tilt]: ![tyre]
  A tyre that stands upright has one pit, two passes and one peak. If it lies flat on a table, it has a whole circle of lowest points. Tilt the table a little. [Almost every direction](/atom/top.drawings.morse)

A height builds the surface from below. A pit begins a new piece, at a pass a bridge is laid, and a peak closes a cap. So it does the work of a net, with pits for corners, passes for lines and peaks for faces, and it finds the same number.

:::atom top.drawings.landscape | Pits, passes and peaks
Let $f$ be a smooth function on a closed smooth surface $M$ whose critical points are all pits, passes and peaks. Then
$$\text{pits} - \text{passes} + \text{peaks} = \chi(M).$$
On a sphere with $g$ handles there are at least $2g$ passes.
:::

The last sentence follows at once. There is a lowest and a highest point, so pits and peaks are at least two, and there are at least $2 - \chi(M) = 2g$ passes.

:::pause
Must the planet of Anna and Ben have a pass? How many at least?
+++
Its number is $-2$. With at least one pit and one peak there are at least $2 + 2 = 4$ passes. This holds for both surfaces that are possible.
:::

And since all winds have the same sum, what holds for the wind of one landscape holds for every wind.

:::atom top.drawings.poincare-hopf | The calm places of any wind
Let $v$ be a continuous tangent field with finitely many zeros on a closed smooth surface $M$. The sum of the indices of its zeros is $\chi(M)$.

If $M$ is connected and has a tangent field without zeros, then $M$ is a torus or a Klein bottle.
:::

So the corners of a net, the level points of a landscape and the calm places of a wind are three ways to ask the surface one question. In each of them somebody has to choose something, and the answer does not depend on the choice.

::drills heights

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On every closed smooth surface one can draw a net, and one can prescribe lines that cross finitely often.
- Two smooth lines may cross infinitely often. Almost every small push puts an end to this.
- To compare two choices, look for a third one that contains both.
- Something that is counted along each line once from either side cancels, and what is left does not depend on the choice.
- $V - E + F$, pits minus passes plus peaks, and the sum of the indices of a wind are the same number.
:::

:::write finite-crossings proof | A height at which nothing touches
Let $f$ be a real function on $[a, b]$ with a continuous derivative, and let $c$ be a number such that $f'(x) \ne 0$ whenever $f(x) = c$. Prove that $f$ takes the value $c$ only finitely often.
+++ hint
Suppose that there are infinitely many such points. Do they have to crowd together somewhere?
+++
Suppose that $f(x) = c$ for infinitely many $x \in [a, b]$. Then there is a sequence of different points $x_n$ with $f(x_n) = c$, and because $[a, b]$ is compact we may suppose that $x_n \to x$ for some $x \in [a, b]$ and that no $x_n$ is equal to $x$.

As $f$ is continuous, $f(x) = c$. So
$$\frac{f(x_n) - f(x)}{x_n - x} = 0$$
for all $n$. The left side tends to $f'(x)$. Hence $f'(x) = 0$, although $f(x) = c$. This contradicts the assumption.
:::

## Problems

::problem x.top.drawings.passes
