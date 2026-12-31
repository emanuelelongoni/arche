---
id: dev.top.loops.borsuk-ulam.equally-warm
title: What is certain about the weather on the whole earth?
status: draft
commission: the reading "what-certain-about-weather" of the inquiry "loops-first" in docs/proposals/levels
mathematics: dev.top.loops.borsuk-ulam.equally-warm/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Think of the earth as a ball. On every great circle, that is, every circle on the surface whose centre is the centre of the earth, some two opposite places are equally warm, if the temperature changes continuously from place to place. For let $d$ be the temperature here minus the temperature at the opposite place. When you have walked half round, $d$ is the negative of what it was at the start. If it was $0$ at the start, you began at such a pair. Otherwise the two values have opposite signs, and $d$ was $0$ on the way.

Now somebody asks for more: two opposite places with the same temperature *and* the same pressure. We assume that at every moment both depend continuously on the place.

:::write guess line | Must there be such a place?
One circle will hardly do. Must there be such a place somewhere on the earth, at every moment?
:::

## Using the walk twice

Here is an idea. On each circle through both poles there is a pair of opposite places that are equally warm. Turn the circle slowly about the axis, by half a turn. Then it lies on itself again, and the pair has changed its ends. So the difference of the *pressures* at this pair has turned into its negative. Hence it was $0$ at some moment, at the start or on the way, and at that moment both agree.

:::pause
Where does the argument break?
+++
At the little words "this pair". On a circle [there may be many such pairs][^jump]. When the circle turns, a pair may meet another one and vanish. In general one cannot choose one pair on each circle such that it moves without a jump. So one cannot speak of the pressure "at this pair" as a continuous function.

There is a second gap. Even a pair that can be followed need not have changed its ends. If the temperature is $x$, the two poles are such a pair on each circle, and after half a turn each pole is where it was.
:::

:::pause
Is there really a continuous temperature for which no choice is possible? On the unit sphere let it be $4z^3 - z - x$. Which pairs are equally warm on the circle with the angle $t$, and how does the height of one end depend on $t$?
+++
At opposite places this temperature has opposite values, so it is equal at both exactly if it is $0$. At the poles it is not. So on the circle with the angle $t$, from $0$ to $\pi$, each pair has one end on the half circle with the longitude $t$. There $x = \sqrt{1 - z^2} \cos t$, and the height $z$ of this end satisfies
$$4z^3 - z = \sqrt{1 - z^2} \, \cos t.$$
For $|z| \le \frac12$ the left side is between $-\frac12$ and $\frac12$, and $\sqrt{1 - z^2}$ is at least $\frac{\sqrt3}2$. So for $t = 0$ we need $z > \frac12$, and for $t = \pi$ we need $z < -\frac12$. A height that changes continuously would be $\frac14$ at some time and $-\frac14$ at a later one. But for $z = \frac14$ the left side is negative, so $t > \frac\pi2$, and for $z = -\frac14$ it is positive, so $t < \frac\pi2$. This is a contradiction.

Near each single $t$ there is a choice, and one can also see how pairs vanish. Divide by the root. The function
$$h(z) = \frac{4z^3 - z}{\sqrt{1 - z^2}} \quad \text{has the derivative} \quad \frac{12 z^2 - 8 z^4 - 1}{(1 - z^2)^{3/2}},$$
and we need $h(z) = \cos t$. From $z = \frac12$ to $z = 1$ the function $h$ grows from $0$ without bound, and its derivative is positive also at $\frac12$. So for $\cos t \ge 0$ there is one solution $z \ge \frac12$, and it moves continuously. For $\cos t \le 0$ take the opposite height, since $h(-z) = -h(z)$. And at $z = \frac12 \sqrt{3 - \sqrt7}$, about $0.30$, the function $h$ has a local minimum, about $-0.20$. When $\cos t$ falls below this value, two solutions meet there and vanish.
:::

[^jump]: ![pairs]
  The angle $t$ of the circle to the right, from $0$ to $\pi$, and upwards the latitude of that end of the pair which has the longitude $t$, for the temperature $4z^3 - z - x$. The line shows where opposite places are equally warm. It bends back, and a pair that follows it to the right must jump.

*Two wishes, one after the other, are not enough.* We must take both at once. (If you have solved [the problem on two places with the same weather](/read/dev.ana.complex.winding.never-a-half), you know the next step. Try to say it before you read on.)

## A direction for each place

For a place $x$ let $f(x)$ be the point of the plane with the temperature and the pressure at $x$ as coordinates. Suppose that $f(x) \ne f(-x)$ for all $x$. Then the arrow from $f(-x)$ to $f(x)$ has a direction,
$$g(x) = \frac{f(x) - f(-x)}{|f(x) - f(-x)|}.$$
This is a point of the circle. It depends continuously on $x$, and *opposite places have opposite directions*: $g(-x) = -g(x)$.

Now walk once along the equator, and watch $g$. After half of the way the direction is opposite to the first one. So [the angle](/read/dev.top.loops.degree-homotopy.four-bearings) has grown by $k + \frac12$ turns, with a whole number $k$. In the second half everything happens again, turned by a half turn. The angle grows by [the same amount][^same]. In all it has grown by $2k + 1$.

[^same]: At every moment of the first half, the direction half a round later is opposite. So the angle half a round later is larger by a half and a whole number. This whole number depends continuously on the moment, so it is always the same $k$.

:::atom top.loops.degree-homotopy | Odd maps
If a continuous map of the circle to itself sends opposite points to opposite points, its number of turns is odd.
:::

*An odd number is not $0$.* But the equator is the rim of the northern hemisphere, and this is a disc. On all of it $g$ is defined, with values in the circle. [Pull the equator over the hemisphere to the pole](/read/dev.top.turns.zero-inside.five-rounds), and you see that $g$ makes no turns on the equator. This is a contradiction.

:::atom top.loops.borsuk-ulam | Two quantities
Let $f$ be a continuous map from the surface of a ball to the plane. There is a point $x$ with $f(x) = f(-x)$.
:::

So at every moment there are two opposite places on the earth with the same temperature and the same pressure. That they change continuously does not tell us where. This depends on the two quantities. (Opposite points of a sphere are also called *antipodal*. The theorem is named after Karol Borsuk and Stanisław Ulam.)

:::recall guess
There is such a place at every moment, if both quantities depend continuously on the place. One circle is enough for one quantity. For two quantities the proof needs a hemisphere, and no part of the globe that leaves out a place $p$ is sure to contain both places. Take as the two quantities the coordinates of the foot of the perpendicular from $x$ to the plane through the centre at right angles to $p$. They agree at two opposite places only if these are $p$ and $-p$.
:::

## No map without a mistake

Can the whole surface of the earth be drawn on one sheet of paper, however distorted, such that nothing is torn and no two places come to lie on one point?

:::pause
Answer with the theorem.
+++
The two coordinates on the sheet are two quantities that depend continuously on the place. So for two opposite places both agree. These two places lie on the same point of the sheet.
:::

:::atom top.turns.flat-map | No flat map of the whole earth
There is no continuous map from the surface of a ball to the plane that sends different points to different points. And for $n \ge 3$ no nonempty open set of $\mathbb R^n$ can be mapped to the plane in this way. So space and the plane are not homeomorphic.
:::

"But latitude and longitude are two numbers for each place!" The longitude has no value at the poles, and it jumps [at some line between them][^date]. With *three* numbers it is easy. For two opposite places the triples $(x, y, z)$ and $(-x, -y, -z)$ are different, for at least one of the coordinates is not $0$.

[^date]: From $180^\circ$ west to $180^\circ$ east. A map that is cut open there shows some places twice, or it tears the neighbours apart.

::drills opposite-places

## Somewhere the wind is still

At every place let the wind along the ground be an arrow that touches the globe. It depends continuously on the place. Must there be a place without wind?

On a circle the answer would be no: let all arrows point forwards. On the globe a wind that blows to the east everywhere seems to do. But at the poles, what is east?

Suppose that the wind is never $0$. Make all arrows of length $1$. We draw [two flat pictures][^two] of the wind, one of each hemisphere, both seen from the north. The southern one is seen through the earth. For each place, tilt the ground there into the horizontal plane, by the shortest rotation that brings the place to the pole of its hemisphere, and draw the arrow as it lies then.

[^two]: ![wind]
  The wind at eight places of the equator, blowing north everywhere. On the left the northern picture, where north is inwards. On the right the southern picture, seen from the north through the earth. There north is outwards.

*The pictures are continuous, also at the pole $p$.* For $x \ne p$ in the closed hemisphere, the shortest rotation has the axis $x \times p$ and the angle between $x$ and $p$, and both depend continuously on $x$. When $x$ tends to $p$, the axis has no single limit, for each side from which $x$ comes gives another one. But the angle tends to $0$. So the rotation tends to the one that moves nothing, whatever the axis is.

In each picture the arrows are never $0$ on the whole disc. So their direction [makes no turns](/read/dev.top.turns.zero-inside.five-rounds) along the rim. Both rims show the same places, the equator, and the same wind. How do the two pictures differ there?

A place $z$ of the equator is a complex number with $|z| = 1$. East is the direction $iz$ in both pictures. North is $-z$ in the northern one, inwards, and $z$ in the southern one, outwards. Let the wind have the part $a$ to the east and the part $b$ to the north. Then the two pictures show
$$\begin{aligned} a \, iz - b \, z &= z \, (ia - b) \\ \text{and} \quad a \, iz + b \, z &= z \, (ia + b). \end{aligned}$$
Let $w = ia - b$, and suppose that $w$ makes $k$ turns when $z$ goes round once. Then the first picture makes $1 + k$ turns.

:::pause
How many turns does the second picture make? What follows?
+++
$ia + b$ is minus the complex conjugate of $w$. So it makes $-k$ turns, and the second picture makes $1 - k$. Both numbers have to be $0$. But *their sum is $2$.* So there is no such wind.
:::

::live top-loops/wind

:::atom top.loops.hairy-ball | The wind
On the surface of a ball there is no continuous field of arrows that touch the surface and are nowhere $0$. On a circle there is one.
:::

::drills wind-and-hair

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two continuous quantities on the globe agree at some pair of opposite places. Three need not.
- A map of the circle that sends opposite points to opposite points makes an odd number of turns, if it is continuous. If it could be extended continuously to a hemisphere, with values still on the circle, it would make none.
- So no flat map shows the whole earth without a tear and without a double point.
- A continuous wind along the ground is $0$ somewhere. If it were nowhere $0$, it would make $1 + k$ and $1 - k$ turns on the equator in two flat pictures of the hemispheres, and both numbers would have to be $0$.
- To solve two conditions one after the other often fails, because the first solution cannot be followed.
:::

## Problems

:::write three-sets proof | Three countries
The surface of a ball is the union of three closed sets $A_1$, $A_2$, $A_3$. Show that one of them contains two opposite points. Then give four closed sets that cover the surface, none of which contains two opposite points.
+++ hint
Find two continuous quantities that say something about $A_1$ and $A_2$.
+++
If $A_1$ or $A_2$ is empty, use the constant $1$ in place of the distance from it. Let $f(x)$ consist of the distances of $x$ from $A_1$ and from $A_2$. This is continuous, so there is $x$ with $f(x) = f(-x)$. If the distance from $A_1$ is $0$ at both points, both belong to $A_1$, for this set is closed. In the same way for $A_2$. Otherwise neither $x$ nor $-x$ belongs to $A_1$ or $A_2$. So both belong to $A_3$.

For the four sets put a regular tetrahedron into the ball, with its centre at the centre of the ball. Project its four closed faces from the centre to the surface. They cover it. Each face is compact and does not contain the centre, so its projection is a continuous image of a compact set, and it is closed. Each face lies in a half space that does not contain the centre, on one side of a plane through the centre. So with a point the opposite one is not in the same set.
:::

:::write memory proof | From memory
Let $f$ be a continuous map from the surface of a ball to the plane. Prove that $f(x) = f(-x)$ for some $x$. You may use that a continuous map from the circle to itself makes no turns if it extends to a continuous map from the closed disc to the circle.
+++ hint
Suppose not, and look at the direction from $f(-x)$ to $f(x)$ along the equator.
+++
Suppose $f(x) \ne f(-x)$ for all $x$. Let $g(x)$ be the unit vector in the direction $f(x) - f(-x)$. It is continuous with values in the circle, and $g(-x) = -g(x)$. Let $\theta(s)$, for $0 \le s \le 1$, be the angle of $g$ in full turns along the equator, where $s$ and $s + \frac12$ belong to opposite places. For $0 \le s \le \frac12$ the number $\theta(s + \frac12) - \theta(s) - \frac12$ is whole, because the directions are opposite. It is continuous in $s$, so it is a constant $k$. So
$$\begin{aligned} \theta(1) - \theta(0) &= \bigl( \theta(1) - \theta(\tfrac12) \bigr) + \bigl( \theta(\tfrac12) - \theta(0) \bigr) \\ &= 2k + 1. \end{aligned}$$
So $g$ makes an odd number of turns on the equator. But the closed northern hemisphere is homeomorphic to the closed disc, by looking at it from above, and $g$ is defined on all of it. So $g$ makes no turns on the equator, a contradiction.
:::

:::write one-cut proof | One cut for two slices
Two slices of bread lie on a table. Let them be nonempty bounded open sets $A$ and $B$ of the plane. Show that there is a straight line that halves the area of both.
+++ hint
A line together with one of its two sides is given by three numbers: all $(x, y)$ with $v_1 x + v_2 y > v_3$. Make $v$ a point of the surface of a ball. What belongs to $-v$?
+++ hint
At two points $v$ there is no line. What are the areas there?
+++
For $v$ on the surface of the unit ball let $H(v)$ be the set of all $(x, y)$ with $v_1 x + v_2 y > v_3$. If $(v_1, v_2) \ne (0, 0)$, then $H(v)$ and $H(-v)$ are the two sides of a line. Otherwise one of them is empty and the other the whole plane. Let $f(v)$ consist of the areas of $A \cap H(v)$ and $B \cap H(v)$.

*$f$ is continuous.* Let $A$ and $B$ lie in the disc of radius $R$. If $v'$ is near to $v$, the numbers $v_1 x + v_2 y - v_3$ and $v_1' x + v_2' y - v_3'$ differ on the disc by at most a small $\varepsilon$. So $H(v)$ and $H(v')$ differ in the disc only at points with $|v_1 x + v_2 y - v_3| \le \varepsilon$. If $(v_1, v_2) \ne (0, 0)$, these lie in a narrow strip, whose part in the disc has a small area. If $(v_1, v_2) = (0, 0)$, there are no such points once $\varepsilon < 1$.

By the theorem there is $v$ with $f(v) = f(-v)$. If $(v_1, v_2) = (0, 0)$, one of the two areas of $A$ would be $0$ and the other the whole area of $A$, which is positive. So $H(v)$ and $H(-v)$ are the two sides of a line, and they contain equal areas of $A$ and equal areas of $B$. The line itself has no area. So it halves both.
:::
