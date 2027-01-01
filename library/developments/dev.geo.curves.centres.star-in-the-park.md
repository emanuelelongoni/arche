---
id: dev.geo.curves.centres.star-in-the-park
title: How far inside can a lane be?
status: draft
commission: the reading "where-centres-run" of the inquiry "curves" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.curves.centres.star-in-the-park/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.curves.turn.outer-lane]
---

The border of a park is an ellipse, $400$ metres long and $200$ metres wide. Somebody mows lanes inside by a rule: from each place of the border go $d$ metres inwards, at a right angle to the border. For $d = 40$ the lane is a smooth oval. For $d = 100$ it has four sharp points, and between some of them it leads backwards. (By then the rule may lead past a nearer part of the border, and for large $d$ even out of the park.)

Mark the sharp points of all lanes. [They lie on a star with four tips.][^star] *Beyond which distance do sharp points appear, and what is this star?*

[^star]: ![star]
  An ellipse, some of its lanes, and the way of their sharp points.

:::write guess line | Write your guess
What decides how far inside a lane can be?
:::

::live geo-curves/own-star

## Where a lane stops

The [lane at the distance $d$ on the left](/read/dev.geo.curves.turn.outer-lane) of a road is $\gamma_d = \gamma + dN$, and its velocity is $\gamma_d' = (1 - d\kappa)T$. We drive around the park to the left, so $\kappa > 0$. The *radius of curvature* is $\varrho = \frac1\kappa$.

:::pause
At which places of the road does the lane at the distance $d$ have the velocity $0$?
+++
Where $d\kappa = 1$, that is, where $\varrho = d$. *The lane stops where the road bends exactly with the radius $d$.* Where $\varrho > d$ the lane leads forwards, and where $\varrho < d$ it leads backwards.
:::

So a lane inside stops nowhere and has no sharp points as long as its distance is less than the smallest radius of curvature of the road.

For the park take $100$ metres as the unit. The border is $(2\cos t, \sin t)$.

:::pause
Compute its radius of curvature. Its speed is $v = \sqrt{4\sin^2t + \cos^2t}$. (For any speed $\gamma' = vT$ and $\gamma'' = v'T + v^2\kappa N$. So $\det(\gamma', \gamma'') = v^3\kappa$, and one need not find the arc length.)
+++
$\gamma' = (-2\sin t, \cos t)$ and $\gamma'' = (-2\cos t, -\sin t)$. So $\det(\gamma', \gamma'') = 2\sin^2t + 2\cos^2t = 2$ and $\varrho = \frac{v^3}2$. This is $\frac12$ at the two ends of the long axis, where $v = 1$, and $4$ at the ends of the short axis, where $v = 2$.
:::

*At $50$ metres a lane stops for the first time.* Before this distance each lane is an oval. At $50$ metres there is still no sharp point, because $1 - d\kappa$ is $0$ at two places but nowhere negative: the lane stops and goes on in the same direction. Between $50$ and $400$ metres each lane has four places at which it stops, because $\varrho$ takes each value between $\frac12$ and $4$ exactly four times in one round. There $1 - d\kappa$ changes its sign, so the lane turns back, and this gives a sharp point. At $400$ metres it leads backwards everywhere, except for two stops, and beyond $400$ metres it stops nowhere.

On a road that also bends to the right one has to look out for something else, too. At a narrow place a lane can meet itself before it stops anywhere. Think of two large halls, joined by a corridor that is one metre wide, and let no wall bend with a radius below two metres. At half a metre the lanes of the two walls of the corridor fall together, although $1 - d\kappa > 0$ everywhere.

::drills stop

## The way of the centres

Where is the lane when it stops? At the point
$$c(s) = \gamma(s) + \varrho(s)N(s) .$$
This is the centre of the circle that touches the road at $\gamma(s)$ and bends as it does, the *circle of curvature*. So the places where the lanes stop, taken together, are the way of these centres, and all sharp points lie on it. It is called the *evolute* of the road.

:::pause
Let $\varrho$ have a continuous derivative. Differentiate $c$. Two terms cancel.
+++
$c' = T + \varrho'N + \varrho N' = T + \varrho'N - \varrho\kappa T = \varrho'N$.
:::

This short formula says two things. *The centre moves along the normal,* in the direction $N$ where the radius grows and in the direction $-N$ where it falls. So where $\varrho' \ne 0$ the line from the road to the centre is the tangent of the way of the centres. *And it moves as fast as the radius changes.* So while the radius grows all the time from $\varrho(s)$ to $\varrho(t)$, the centre covers exactly the way $\varrho(t) - \varrho(s)$.

:::pause
Think of a string that lies along the way of the centres and is pulled tight at its free end. How long is the free part, if the end is on the road? What happens to it when the radius changes?
+++
The free part goes from $c(s)$ along the tangent to $\gamma(s)$, so it has the length $\varrho(s)$. If the radius grows by some amount, the string has been unwound by the same amount. *So the end of the string stays on the road.*
:::

:::atom geo.roads.centres | The road is drawn by a string
Let $\kappa > 0$, let $\varrho$ have a continuous derivative, and let $\varrho'$ be not $0$ between two places. Then the centres run along the normals, and their way between the two places is as long as the difference of the radii. Where the radius grows, the road is drawn by the end of a string that is unwound from the way of the centres. Where it falls, the string is wound up.
:::

For the park the centres are $c(t) = \bigl(\frac32\cos^3t, -3\sin^3t\bigr)$. [The calculation](/atom/geo.roads.eg-ellipse-centres) is short. This is the star. Its tips are the points where $\varrho' = 0$, the centres for [the four vertices](/read/dev.geo.curves.oval.up-once-down-once) of the ellipse.

:::pause
How long is the star? And where does one have to fix a string of $400$ metres, so that its end draws the northern half of the border?
+++
Between two tips the radius goes from $\frac12$ to $4$. So each arm has the length $3.5$, and the star has $14$, that is, $1400$ metres.

At the northern end of the short axis $\varrho = 4$ and the centre is $(0, -3)$, the southern tip, which lies outside of the park. *Fix the string there.* At first it is straight. If one goes from the north to the east or to the west, it lies down along one of the two arms at this tip. At the end of the long axis $350$ metres lie on the arm, and $50$ are free.
:::

::drills string

## Circles that never meet

Now look at the circles of curvature themselves. Take a piece of road on which the bend becomes tighter all the time, so $\varrho$ falls. Two circles for places that are close to each other are almost equal, and both touch the road. One would think that they cut each other near the road.

:::pause
Let $s < t$. The centres $c(s)$ and $c(t)$ are joined by the way of the centres, which has the length $\varrho(s) - \varrho(t)$. Is their distance smaller, equal or larger? What does this say about the two circles?
+++
The way of the centres is not straight, because its direction $-N$ turns all the time. *So the distance of the centres is less than $\varrho(s) - \varrho(t)$.* A circle whose centre is moved by less than the difference of the radii lies inside of the larger one, without touching it.
:::

:::atom geo.curves.nested | Kneser's nested circles
If $\kappa > 0$ increases strictly along a road, with $\kappa' > 0$, then of any two circles of curvature the later one lies completely inside the earlier one.
:::

:::figure nested
Only circles are drawn, and no road. One sees the road all the same.
:::

So such a road touches infinitely many circles, one inside the other, and it crosses each of them: before the place of contact it is outside, and afterwards inside.

:::pause
A road already bends to the left. From now on the driver turns the steering wheel still more to the left at a steady rate, and never back. Does the road ever cross itself?
+++
No. Let $s < t$. The point $\gamma(t)$ lies on the circle of curvature at $t$, and this lies inside the circle at $s$. The point $\gamma(s)$ lies on the circle at $s$. *So the two points are different.*
:::

:::atom geo.roads.spiral | Who steers more and more to one side never returns
Let $\kappa > 0$ and $\kappa' > 0$ on an endless road. Then it never meets itself. If $\kappa$ grows beyond all bounds, the road winds towards one point, although it is infinitely long.
:::

The road does not reach this point $p$. For all later points, and so $p$ too, lie in the disc at each place $t$, and this disc lies in the open disc at any earlier place $s$. So $p$ is inside the circle at $s$, and $\gamma(s)$ is on it. *Seen from the driver, $p$ is always on the left.* And the direction of the car turns beyond all bounds. So the road winds around $p$ infinitely often.

This does not contradict what we know about ovals. An oval with constant curvature is a circle. On every other oval whose curvature has a continuous derivative it rises and falls at least twice in one round.

::drills nested

## A clock

In 1659 Christiaan Huygens looked for a pendulum whose swings all take the same time. An ordinary one does not have this property: if it swings out to a right angle on both sides, [it needs about $18$ percent more time][^wide] than for a very small swing.

[^wide]: Let the length be $\ell$. The energy gives $\ell\dot\theta^2 = 2g\cos\theta$. With $\sin\frac\theta2 = \frac1{\sqrt2}\sin u$ the time of a quarter of a swing becomes an integral, and divided by the time for small swings it is $\frac2\pi\int_0^{\pi/2}\bigl(1 - \frac12\sin^2u\bigr)^{-1/2}du \approx 1.180$.

First forget the thread. On which curve does a bead slide down in the same time, wherever it starts? Let $s$ be the length along the curve from the lowest point, counted negative on the left side, and $y$ the height above this point. Without friction the bead has the acceleration $s'' = -g\frac{dy}{ds}$ along the curve.

:::pause
For which heights $y(s)$ is this the law $s'' = -\omega^2s$? What is known about its solutions? (Let $\omega > 0$.)
+++
It means $g\frac{dy}{ds} = \omega^2s$, so $y = \frac{\omega^2}{2g}s^2$. Then $s = s_0\cos\omega t$ [for a start at rest](/read/dev.ana.ode.exponential.ball-on-the-ice), and the bead is at the bottom at the time $\frac\pi{2\omega}$. *The start $s_0 \ne 0$ does not occur in it.*
:::

The arch of a cycloid, $x = r(\varphi + \sin\varphi)$ and $y = r(1 - \cos\varphi)$ for $-\pi \le \varphi \le \pi$, does it. A point on the rim of a wheel of radius $r$ that rolls below a ceiling draws this curve. Its velocity by $\varphi$ is
$$r(1 + \cos\varphi, \sin\varphi) = 2r\cos\tfrac\varphi2\,\bigl(\cos\tfrac\varphi2, \sin\tfrac\varphi2\bigr) .$$
So $s = 4r\sin\frac\varphi2$ and $y = 2r\sin^2\frac\varphi2 = \frac{s^2}{8r}$.

:::atom geo.curves.cycloid | The curve of equal times
On the arch of a cycloid that hangs down, a bead that starts at rest and slides without friction reaches the lowest point after the time $\pi\sqrt{\frac rg}$, from whatever higher point it starts.
:::

:::note
*The quickest way down, too.* A ball starts at rest and slides without friction to a lower point that is not straight below. Among all smooth graphs between the two points, [the quickest is again an arc of a cycloid](/atom/ana.variations.brachistochrone). It leaves the start straight down.
:::

But a clock needs a thread and no rail. How does one lead the bob of a pendulum along a cycloid?

:::pause
The bob is the end of a string. What must the string be unwound from? Compute the radius of curvature of the cycloid from the velocity above: for $|\varphi| < \pi$ the direction has the angle $\frac\varphi2$.
+++
From the way of the centres. The direction turns by $\frac12$ per unit of $\varphi$ and the speed is $2r\cos\frac\varphi2$, so $\varrho = 4r\cos\frac\varphi2$. The centre is $c = \gamma + \varrho N = \bigl(r(\varphi - \sin\varphi), r(3 + \cos\varphi)\bigr)$.
:::

*And this is again a cycloid,* the same arch, moved up by $2r$ and sideways by half an arch, so that two halves meet in a tip.

:::atom geo.roads.cheeks | The cheeks of Huygens' clock
Two half arches of a cycloid meet in a tip. Hang a thread of the length $4r$ from the tip between them, so that it lies down on one of them when it swings. Then its end moves on an arch of the same cycloid.
:::

:::figure cheeks
The thread lies down along the cheeks, and the bob moves on a cycloid.
:::

While $|\varphi| < \pi$, the free part of the thread is at a right angle to the way of the bob, and so it changes nothing in the law of motion along the curve. (At full height, $|\varphi| = \pi$, the whole thread lies on a cheek and has no free part. So a start there is meant only as the limit of lower ones.) This is physics, and we take it from there. Huygens published clock and theorem in 1673, and the evolute was invented for this purpose.

::drills clock

:::write whole-proof proof | One inside the other
Let $\gamma$ be parametrised by arc length, with $\kappa > 0$, $\kappa' > 0$ and $\varrho = \frac1\kappa$ with a continuous derivative. Let $c = \gamma + \varrho N$. Prove without looking back that for $s < t$ the circle of curvature at $t$ lies inside the one at $s$ and does not touch it.
+++ hint
Compute $c'$. Then compare the distance of two centres with the length of the way between them.
+++
As $N' = -\kappa T$, we have $c' = T + \varrho'N - \varrho\kappa T = \varrho'N$, and $\varrho' = -\frac{\kappa'}{\kappa^2} < 0$. So the way of the centres from $c(s)$ to $c(t)$ has the length $\int_s^t|\varrho'| = \varrho(s) - \varrho(t)$. Its direction is $-N$, and this turns, because $\kappa > 0$. So the way is not a straight segment, and $|c(t) - c(s)| < \varrho(s) - \varrho(t)$.

Now let $x$ have at most the distance $\varrho(t)$ from $c(t)$. Then
$$|x - c(s)| \le \varrho(t) + |c(t) - c(s)| < \varrho(s) .$$
So the whole disc at $t$ lies in the open disc at $s$.
:::

:::recall guess
As long as the distance is less than the smallest radius of curvature of the border, a lane stops nowhere. Between the smallest and the largest radius it turns back, for the park at four sharp points. At these two radii themselves the lane of the park only stops at two places, without a sharp point, and beyond the largest one it stops nowhere again. All sharp points lie on the way of the centres, and from this way one can get the border back with a string. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Look for the places where a velocity becomes $0$. Only there can a smooth curve get a sharp point. For the lanes of a road all these places together are the way of the centres.
- If terms cancel in a derivative, read what is left as a sentence. Here it was "the centre moves along the normal, as fast as the radius changes".
- A way that is not straight is longer than the distance of its ends. This simple sentence can separate things that seem to touch.
- To build a curve with a property, look for a second curve that produces it.
:::

## Problems

:::write inner-oval proof | The lanes of an oval
An oval has a continuous radius of curvature, and its smallest value is $\varrho_0$. Show that its lane at a distance $d$ inside, $0 < d < \varrho_0$, is an oval, too, with the same centres of curvature. By how much is it shorter?
+++ hint
What is the radius of curvature of the lane at the direction $\theta$?
+++
Use the angle $\theta$ of the direction as the parameter: $\gamma' = \varrho T$. As $N' = -T$ for this parameter, $\gamma_d' = (\varrho - d)T$. So the lane has the same direction at the same $\theta$, and the radius $\varrho - d > 0$. It closes after a full turn, because $\int(\varrho - d)T\,d\theta = \int\varrho T\,d\theta = 0$. [So it is an oval.](/read/dev.geo.curves.oval.up-once-down-once) Its centre at $\theta$ is $\gamma + dN + (\varrho - d)N = \gamma + \varrho N$, as for the border. It is shorter by $2\pi d$.
:::

:::write string-involute proof | Many ends of one string
A string is wound up on a piece of a smooth curve whose curvature is nowhere $0$. Mark two points on its free part, at the distance $a$ from each other. While the string is unwound, both stay on the free part, and both draw a road.

(a) Show that one road is a lane of the other one. (b) What does this say about the question from which road a given curve is the evolute?
+++ hint
In which direction does the end of a string move that is unwound?
+++
(a) Let $c(u)$ be the curve, parametrised by arc length, with the direction $t(u)$. When the string is unwound up to $c(u)$, its free part begins there and goes back in the direction $-t(u)$. A point of the string has the place $p(u) = c(u) - (u - k)t(u)$ with a constant $k$. On the free part $u - k > 0$. The velocity of the point is $t - t - (u - k)t' = -(u - k)t'$. This is not $0$, and it is perpendicular to $t$. So the string is perpendicular to the way of each marked point. Both points lie on the string at the constant distance $a$. *So one is the lane of the other at the distance $a$.*

(b) Let the curve bend to the left with the curvature $K > 0$ and the left normal $n$, so $t' = Kn$, and let $L = u - k$. Then $p' = -LKn$. So the road of the point has the direction $-n$ and the speed $LK$, and its left normal is $t$. As $(-n)' = Kt$, its curvature is $\frac K{LK} = \frac1L$. So its centre of curvature is $p + Lt = c(u)$. *The given curve is the evolute of the road of every marked point.* There is not one road, but one for each length of the string, and they are lanes of each other. (If the curve bends to the right, look at it in a mirror.)

This fits the park. All its lanes have the same star, on each piece on which they do not stop. For if $\varrho$ is the radius of the border and $\theta$ the angle of its direction, the lane has the velocity $(\varrho - d)T$ by $\theta$. Where $\varrho > d$ its left normal is $N$ and its radius $\varrho - d$. Where $\varrho < d$ it runs backwards, its left normal is $-N$, and its radius is $d - \varrho$. In both cases the centre is $\gamma + dN + (\varrho - d)N = \gamma + \varrho N$.
:::

:::write euler-spiral proof | A steady hand
A driver starts straight ahead and turns the wheel to the left at a steady rate, so $\kappa(s) = s$ for $s \ge 0$. (Railways use the beginning of this curve between a straight piece and a bend.)

(a) What angle has the direction after the length $s$? After which length has the car turned around completely for the first time?

(b) Show that all points of the road from the length $s > 0$ on lie in a circle of radius $\frac1s$.

(c) Give a length after which the road stays in some disc of the radius $\frac1{100}$ for ever. How many full turns has the direction completed by then?
+++ hint
In (b) use the circles of curvature.
+++
(a) $\theta(s) = \frac{s^2}2$. This is $2\pi$ for $s = 2\sqrt\pi \approx 3.54$.

(b) For $s > 0$ we have $\kappa > 0$ and $\kappa' = 1 > 0$. For $t > s$ the point $\gamma(t)$ lies on its circle of curvature, and this lies in the circle of curvature at $s$, whose radius is $\frac1s$.

(c) By (b) the length $100$ is enough. Then $\theta = 5000$, and $\frac{5000}{2\pi} \approx 795.8$. So $795$ full turns are completed, and most of the next one. *The end comes near to one point, but the driver never arrives.* For $s > 0$ we have seen this above. At the start there is no circle of curvature. But let $x$ be a point of the closed disc at some $t > 0$. For $0 < u < t$ this disc lies in the one at $u$, so $x$ is on the left of the tangent at $u$. If $u$ goes to $0$, it follows that no point of the disc at $t$ is on the right of the tangent at the start. The limit point lies inside this disc, and not on its border, so it is truly on the left of this tangent, and so it is not $\gamma(0)$.
:::
