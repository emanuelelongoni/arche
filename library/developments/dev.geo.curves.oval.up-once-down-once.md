---
id: dev.geo.curves.oval.up-once-down-once
title: Can the radius of an oval rise only once and fall only once?
status: draft
commission: the reading "four-corners-of-oval" of the inquiry "curves" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.curves.oval.up-once-down-once/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.curves.turn.outer-lane]
---

Somebody plans a closed road that always bends to the left. The rule for the bends is simple. Where the road leads to the east, the bend has the radius $3$. From there the radius becomes smaller and smaller until the road leads to the west, where it is $1$. Then it grows again, until the road leads to the east and the radius is $3$.

After one full turn the direction is right, and the radius is right. [The place is not.][^drift]

[^drift]: ![drift]
  The radius falls once and rises once. After a full turn the road is not where it began.

The planner changes the rule: the radius falls faster at first, or more slowly, or the largest and the smallest radius are moved to other directions. *Can the road close if the radius still falls only once and rises only once?*

:::write guess line | Write your guess
Is there such a road? How does the radius of an egg behave when one goes around it once?
:::

::live geo-curves/own-radii

## A road from its radii

Let a road always bend to the left, so $\kappa > 0$. The radius of its bend is $\varrho = \frac1\kappa$, the *radius of curvature*. Then the angle $\theta$ of the direction grows all the time, and one can use it instead of the length to say where on the road one is.

:::pause
Let the angle grow by a small $d\theta$. How far does one drive in this time, and in which direction?
+++
On a circle of radius $\varrho$ the angle $d\theta$ belongs to the length $\varrho\,d\theta$. The direction is $e^{i\theta}$. *So $\gamma'(\theta) = \varrho(\theta)\,e^{i\theta}$.*
:::

So a function $\varrho > 0$ with the period $2\pi$ gives a road, $\gamma(\theta) = \int_0^\theta\varrho(t)e^{it}\,dt$. After one full turn it is closed exactly if

$$\int_0^{2\pi}\varrho(\theta)\cos\theta\,d\theta = 0, \qquad \int_0^{2\pi}\varrho(\theta)\sin\theta\,d\theta = 0 .$$

*The road closes if its radius does not contain the wave that goes up and down once in a full turn.* It may contain any other wave.

:::atom geo.roads.closing | Ovals from radii
If both integrals are $0$, the road is closed after one full turn, has no crossings, and lies to the left of each of its tangents. Every closed road without crossings that bends to the left everywhere arises in this way.
:::

That there are no crossings is easy to see. Stand anywhere on the road and look in its direction. While the direction turns through the first half turn, the road leads away from your tangent to the left, and in the second half it comes back. As it is back on the tangent only at the end, it was on the left of it all the time.

A closed road that bends to the left everywhere and has no crossings is called an *oval* on this page.

::drills close

## Why the plan fails

Take the rule of the beginning. How far to the east does one get in a full turn?

:::pause
Compare the pieces of the road with the directions $\theta$ and $\pi - \theta$. How do they lead to the east or to the west? Which one is longer?
+++
$\cos(\pi - \theta) = -\cos\theta$. So one leads as steeply to the west as the other one to the east. *But the piece that leads to the east always has the larger radius,* because its direction is closer to the east, where the radius is largest. So it is longer.
:::

So each pair brings the road a little to the east, and the road does not close. For the radius $2 + \cos\theta$ the way to the east is $\int(2 + \cos\theta)\cos\theta\,d\theta = \pi$, while the road is $4\pi$ long.

Now let the largest radius be at the direction $a$ and the smallest one at the direction $b$, with $a < b < a + 2\pi$. The old pairs may fail. Which are the right ones?

:::pause
Pair the directions so that in each pair the one closer to $a$ has the larger radius.
+++
Pair $\theta$ with $a + b - \theta$. This reflection exchanges $a$ and $b$. Two partners lie on the same arc between $a$ and $b$, and on this arc the radius only falls or only rises. *So the partner closer to $a$ has the larger radius.*
:::

These partners lie symmetrically to the direction $c = \frac{a + b}2$. So they lead equally far in the direction $e^{ic}$, and in opposite ways across it. One side always wins, and so the road is driven off sideways. *No road closes whose radius rises only once and falls only once.*

## The reason behind the pairs

For two changes the pairs worked. With a better form of the argument one sees at once why it is a question of waves. Let $\varrho$ have a continuous derivative, the slope $\varrho'$.

:::pause
Let the road be closed. Compute $\int_0^{2\pi}\varrho'\,d\theta$, $\int_0^{2\pi}\varrho'\cos\theta\,d\theta$ and $\int_0^{2\pi}\varrho'\sin\theta\,d\theta$.
+++
The first one is $0$, because the radius comes back. For the two others integrate by parts: $\int\varrho'\cos = \int\varrho\sin = 0$ and $\int\varrho'\sin = -\int\varrho\cos = 0$. *All three are $0$.*
:::

So for all numbers $p, q, r$
$$\int_0^{2\pi}\varrho'(\theta)\,(p + q\cos\theta + r\sin\theta)\,d\theta = 0 .$$
We may choose the weight $p + q\cos\theta + r\sin\theta$ as we like, and we choose it against the function $\varrho'$.

Suppose that $\varrho'$ changes its sign only at two directions $a$ and $b$. Then we want a weight that changes its sign exactly there, too.

:::pause
Show that $\sin\frac{\theta - a}2\sin\frac{\theta - b}2$ is such a weight, and that it has the allowed form.
+++
In one period each factor changes its sign at one place, the first at $a$ and the second at $b$. And
$$2\sin\tfrac{\theta - a}2\sin\tfrac{\theta - b}2 = \cos\tfrac{a - b}2 - \cos\bigl(\theta - \tfrac{a + b}2\bigr) .$$
This is a number plus a combination of $\cos\theta$ and $\sin\theta$.
:::

Then the product of $\varrho'$ and the weight has the same sign everywhere, and is not $0$ everywhere. *So its integral cannot be $0$.* This is the contradiction.

In a full turn the sign of $\varrho'$ changes an even number of times, because at the end it is as at the beginning. If it never changed, the integral of $\varrho'$ could be $0$ only for $\varrho' = 0$, and this is the circle. Two changes are impossible. So there are at least four.

:::atom geo.roads.oval | An oval has four vertices
On every oval that is not a circle the radius of curvature rises at least twice and falls at least twice in one round.
:::

A place where the radius goes from rising to falling or from falling to rising is called a *vertex*. It is no corner: the road is smooth there. The ellipse shows that four vertices are enough. They are the ends of its two axes. (On [the star of the centres](/read/dev.geo.curves.centres.star-in-the-park) they become the four tips.)

:::figure waves
The radius over all directions. Above, $2 + \cos\theta$: a weight cuts the axis at the two changes of the slope. Below, $2 + \cos2\theta$: the slope changes its sign four times, and the road closes.
:::

:::pause
An egg seems to have only two special places, the sharp end and the blunt end. Where are the other two vertices?
+++
At both ends the radius is smaller than beside them. So both ends are places where the radius is smallest among its neighbours. *Between them, on the two flanks, the egg is flattest.* These are the other two.
:::

::drills vertices

## What the proof needs

We have used that the direction makes *one* full turn. A closed road that crosses itself may do without four vertices.

The [road with the small loop inside](/read/dev.geo.curves.turn.outer-lane), $\gamma(t) = (1 + 2\cos t)\,e^{it}$, bends to the left everywhere and is closed. Its curvature is
$$\kappa = \frac{9 + 6\cos t}{(5 + 4\cos t)^{3/2}} .$$
It rises from $\frac59$ at $t = 0$ to $3$ at $t = \pi$, and falls again. *So there are only two vertices.*

:::pause
At which place does the proof fail for this road?
+++
Its direction makes two full turns. So in one round the angle grows by $4\pi$, and the radius has the period $4\pi$ and not $2\pi$. The weight $\sin\frac{\theta - a}2\sin\frac{\theta - b}2$ changes its sign four times in $4\pi$, and not only at the two places of the radius. A weight with only two changes has the form $\sin\frac{\theta - a}4\sin\frac{\theta - b}4$. It contains the wave $\cos\frac\theta2$, and nothing says that the radius lacks this one.
:::

And what if a road without crossings bends to the right in some places? Then the angle does not grow all the time, and one cannot use it to say where one is. The theorem is still true: *every closed road without crossings has at least four vertices* if its curvature is not constant. Adolf Kneser proved this in 1912. It needs [another proof](https://arxiv.org/abs/math/0609268), and we do not give one.

::drills needs

:::write whole-proof proof | Four vertices
Let $\varrho > 0$ have the period $2\pi$ and a continuous derivative, and let $\varrho$ be not constant. Let the road with the radius $\varrho$ be closed after one full turn. Prove without looking back that $\varrho'$ changes its sign at least four times in a period.
+++ hint
Which three integrals of $\varrho'$ are $0$? Choose a weight that has the sign changes of $\varrho'$.
+++
The road is closed, so $\int\varrho\cos = \int\varrho\sin = 0$. All integrals are over one period. By parts $\int\varrho'\cos = \int\varrho\sin = 0$ and $\int\varrho'\sin = -\int\varrho\cos = 0$. And $\int\varrho' = 0$, as $\varrho$ has the period $2\pi$. So $\int\varrho'g = 0$ for every $g = p + q\cos\theta + r\sin\theta$.

The number of changes of sign in a period is even (or there are infinitely many, and nothing is to be shown). It is not $0$, since otherwise $\int\varrho' = 0$ would give $\varrho' = 0$. Suppose it is $2$. Then there are $a$ and $b$ such that $\varrho'$ has no two values of different sign on the arc from $a$ to $b$, nor on the arc from $b$ to $a$, and different signs occur on the two arcs. Take $g = \sin\frac{\theta - a}2\sin\frac{\theta - b}2 = \frac12\cos\frac{a - b}2 - \frac12\cos\bigl(\theta - \frac{a + b}2\bigr)$. It has one sign on the first arc and the opposite one on the second. So $\varrho'g$ has one sign everywhere, and it is not $0$ everywhere. As it is continuous, its integral is not $0$, a contradiction.
:::

:::recall guess
No such road closes. If the radius rises once and falls once, the road is driven off sideways, whatever the exact rule is. And the radius of an egg rises and falls twice, because the flanks count, too. This was your guess:
:::

That a function without slow waves must change its sign often is true for more waves as well: if the first $n$ waves and the mean are missing, there are at least $2n + 2$ changes. [Shapes that roll without being round](/read/dev.geo.curves.rollers.not-round) lack two waves, and have six vertices. [One can also ask](/read/dev.ana.fourier.unique.invisible-to-powers) whether a function can lack all waves.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Describe a figure by a quantity that is natural for it, here the direction. The condition "it closes" then becomes simple.
- If an integral with many weights is $0$, choose the weight against the function.
- To show that a function changes its sign often, suppose that it does so rarely, and build a weight with the same changes.
- After a proof, look for an example in which one condition is missing, and find the line that breaks.
:::

## Problems

:::write mean-radius proof | The mean radius
An oval has the length $L$. Compare it with the circle of the same length, which has the radius $r = \frac L{2\pi}$. Show that there are at least four places on the oval at which its radius of curvature is exactly $r$.
+++ hint
Look at $\varrho - r$ in place of $\varrho'$.
+++
If the oval is a circle, all places will do. Otherwise let $f = \varrho - r$. The length is $\int\varrho = L$, so $\int f = L - 2\pi r = 0$. And $\int f\cos = \int\varrho\cos = 0$, and the same with $\sin$. *So $f$ has the same three integrals $0$ as $\varrho'$,* and it is not $0$ everywhere. The proof above used nothing else of $\varrho'$. So $f$ changes its sign at least four times in a round. As $f$ is continuous, it is $0$ between.
:::

:::write polygon proof | Equal angles, growing sides
A closed polygon without crossings has $n \ge 3$ corners, all with the same angle. Can its sides, in their order, become longer and longer from the first to the last one?
+++ hint
The sides have the directions $e^{i\theta_k}$ with $\theta_k = \frac{2\pi k}n$. Pair the sides, or find a weight.
+++
No. Let the sides have the lengths $\ell_0 < \ell_1 < \dots < \ell_{n-1}$ and the directions $e^{2\pi ik/n}$. (By Hopf's idea, or because the sum of the angles of a polygon with $n$ corners is $(n - 2)\pi$, the directions make one full turn.) As the polygon closes, $\sum\ell_k\sin\bigl(\frac{2\pi k}n - c\bigr) = 0$ for every $c$. Take $c = \frac{(n - 1)\pi}n$, the middle between the first and the last direction. The sides $k$ and $n - 1 - k$ then have the angles $-\beta$ and $\beta$ to $c$, with $\beta = \frac{(n - 1 - 2k)\pi}n$. For $k < n - 1 - k$ this lies strictly between $0$ and $\pi$. So each pair contributes $(\ell_{n-1-k} - \ell_k)\sin\beta > 0$, and a side in the middle contributes $0$. The sum is positive, a contradiction.
:::

:::write place-weight proof | A weight of another kind
An oval is parametrised by arc length, and its curvature $\kappa$ has a continuous derivative. Let $\ell(x, y) = px + qy + r$.

(a) Show that $\int_0^L\kappa'(s)\,\ell(\gamma(s))\,ds = 0$.

(b) Suppose that the oval has only two vertices, $P$ with the largest curvature and $Q$ with the smallest one. Choose $\ell$ and find a contradiction. You may use that a line meets an oval in at most two points, and that the oval lies on both sides of a line through two of its points.
+++ hint
In (a) integrate by parts and use $N' = -\kappa T$. In (b) let the line $\ell = 0$ go through two suitable points.
+++
(a) The function $\kappa \cdot (\ell \circ \gamma)$ takes the same value at both ends. So the integral is $-\int\kappa\,\langle(p, q), T\rangle\,ds = \int\langle(p, q), N'\rangle\,ds$. This is $0$, because $N$ is the same at both ends.

(b) Let $\ell = 0$ be the line through $P$ and $Q$. On one of the two arcs between them $\ell > 0$, and on the other one $\ell < 0$. From $Q$ to $P$ the curvature rises, and from $P$ to $Q$ it falls, since there are no other vertices. So $\kappa'\,\ell$ has the same sign on both arcs. It is not $0$ everywhere, as $\kappa$ is not constant. So the integral is not $0$, against (a).

*This proof is by Herglotz. The weight is now a function of the place, and not of the direction.*
:::
