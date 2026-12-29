---
id: dev.ana.flux.shell.far-stones
title: Why does the Earth pull as if it were a point?
status: draft
commission: the reading "what-closed-surface-counts" of the inquiry "flux" in docs/proposals/levels
checks: dev.ana.flux.shell.far-stones/checks/
mathematics: dev.ana.flux.shell.far-stones/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

An apple comes loose high up in a tall tree. In the first second it falls about $4.9$ metres, if the air hardly matters.

All stones of the Earth pull at it, each a little. The nearest ones are some ten metres away, and the farthest ones nearly thirteen thousand kilometres. A stone at twice the distance pulls with a quarter of the strength. So one would have to add up all these pulls, with all their directions.

Newton did not do so. He calculated as if the whole Earth sat in its centre, $6371$ kilometres below.

:::write guess line
By what right? And what would the apple feel in the middle of the Earth, or in a deep mine?
:::

::live ana-flux/planet

## How much flows out

Let us take a detour. Think of water that flows through space, with the velocity $F(x)$ at the point $x$. How much flows out of a box in one second?

:::pause
Let the box be $a_i \le x_i \le b_i$ for $i = 1, 2, 3$, and let $F = (F_1, F_2, F_3)$ have continuous partial derivatives. Through the side $x_1 = b_1$ flows $\int F_1(b_1, x_2, x_3)\,dx_2\,dx_3$ outwards. Write what flows out through this side and the opposite one as an integral over the box. What is the total?
+++
Through the opposite side flows $-\int F_1(a_1, x_2, x_3)\,dx_2\,dx_3$ outwards. The sum is $\int\bigl(F_1(b_1, x_2, x_3) - F_1(a_1, x_2, x_3)\bigr)\,dx_2\,dx_3$, and by the fundamental theorem this is the integral of $\frac{\partial F_1}{\partial x_1}$ over the box. The other two pairs are alike. In total the integral of $\frac{\partial F_1}{\partial x_1} + \frac{\partial F_2}{\partial x_2} + \frac{\partial F_3}{\partial x_3}$ flows out.
:::

This sum is called the **divergence** of the field,

$$\operatorname{div}F = \frac{\partial F_1}{\partial x_1} + \frac{\partial F_2}{\partial x_2} + \frac{\partial F_3}{\partial x_3} .$$

It is the strength of the source at each place: what flows out of a small box, divided by its volume. And [neighbours cancel](/read/dev.ana.flux.region.wheel-that-knows) as in the plane. What flows out of one box through a common side flows into the next one. So for every region that consists of boxes the total flow through the border, the **flux**, is the sum of the sources inside.

It holds for a ball too.

:::atom ana.forms.divergence | The surface counts the sources
Let $F$ have continuous partial derivatives near a closed ball $K$ in space. Then the integral of $\operatorname{div}F$ over $K$ is the flux of $F$ out through the sphere $\partial K$, that is, the integral of $\langle F, \nu\rangle$ over the sphere, where $\nu$ is the unit vector outwards.
:::

::drills sources

## The pull of one stone

Now the pull. A stone with the mass $m$ at the origin gives to everything at the point $x$ the acceleration

$$g(x) = -\frac{Gm}{|x|^2} \cdot \frac x{|x|} ,$$

with the constant $G$ of gravity. The arrow points towards the stone.

:::pause
What is the flux of $g$ out through a sphere with the radius $r$ around the stone? How does it depend on $r$? Calculate $\operatorname{div}g$ outside of the stone.
+++
On the sphere the arrows point inwards at a right angle to it, with the length $\frac{Gm}{r^2}$. The sphere has the area $4\pi r^2$. So the flux is $-4\pi Gm$, for each $r$.

For $F = \frac x{|x|^3}$ we have $\frac{\partial F_i}{\partial x_i} = \frac1{|x|^3} - \frac{3x_i^2}{|x|^5}$. The sum over $i = 1, 2, 3$ is $\frac3{|x|^3} - \frac{3|x|^2}{|x|^5} = 0$. So $\operatorname{div}g = 0$.
:::

The strength decreases as the square of the distance, and the area of the sphere grows as the square of the distance. *The two cancel exactly.* The pull behaves like water that comes from nowhere and vanishes only in the stone.

So [each stone counts][^count] with $-4\pi Gm$ if it lies inside of a sphere, and with $0$ if it lies outside. Many stones, spread over space with the density $\varrho$, give

$$\operatorname{div}g = -4\pi G\varrho .$$

[^count]: ![count]
  What enters the sphere from a stone outside also leaves it. A stone inside takes $4\pi Gm$ through each sphere around it.

We take this as the law of gravity. It is Newton’s law for a stone, said in such a way that it can be used for the whole Earth.

## All directions alike

Now the Earth. We *assume* that it consists of even shells around one centre: the density $\varrho(r)$ depends only on the distance $r$ from the centre. Then the pull looks the same from all sides. At each point it lies on the line to the centre, and its strength depends only on the distance.

:::pause
Let $g(x) = -h(r)\frac x{|x|}$ with $r = |x|$, and let $M(r)$ be the mass inside of the sphere with the radius $r$. Calculate the flux through this sphere in two ways. What is $h(r)$?
+++
From the field: the strength $h(r)$, inwards, on the area $4\pi r^2$. So the flux is $-4\pi r^2h(r)$. From the sources: $-4\pi G\,M(r)$. So
$$h(r) = \frac{G\,M(r)}{r^2} .$$
:::

There it is. We have not added a single pull. Only the mass that is nearer to the centre than the apple counts, and it counts as if it sat in the centre. The apple is outside of the whole Earth, so for it this is all of the mass.

:::atom ana.flux.shell | Even shells
Let $\varrho(r)$ be continuous for $r \ge 0$, and let $M(r) = \int_0^r4\pi s^2\varrho(s)\,ds$. There is exactly one field $F$ in space with continuous partial derivatives such that $\operatorname{div}F(x) = 4\pi\varrho(|x|)$ and such that $F(x)$ is a multiple of $\frac x{|x|}$ that depends only on $|x|$. It is
$$F(x) = \frac{M(|x|)}{|x|^2} \cdot \frac x{|x|} \quad \text{for } x \ne 0 , \qquad F(0) = 0 .$$
:::

The sources push outwards here. Gravity pulls, so $g = -G\,F$.

:::pause
The law $\operatorname{div}g = -4\pi G\varrho$ alone does not determine the pull. Find another field with the same divergence. Which assumption excludes it?
+++
Add a constant field, the same arrow everywhere. Its divergence is $0$. But it does not look the same from all sides. So the symmetry is not a convenience here. It is half of the proof.
:::

::drills shells

## Inside a hollow ball

What does one feel in the empty inside of an even hollow ball? The spheres around the centre contain no mass there. So $M(r) = 0$, and there is no pull. One floats, not only in the centre, but everywhere inside.

This is hard to believe. If you float close to the wall, the near wall pulls strongly. But there is much more wall on the other side, though it is far away. Newton has shown how the two balance. Put a thin double cone through the point.

::live ana-flux/hollow

:::pause
The thin cone cuts out of the wall a near piece at the distance $r_1$ and a far piece at the distance $r_2$. Compare the areas of the two pieces, and compare their pulls. (The line through the point meets the sphere on both sides at the same angle.)
+++
At a right angle to the line the cone has at the distance $r$ an area that is proportional to $r^2$. The wall cuts it slantwise, but at both ends under the same angle. So the areas of the two pieces are in the ratio $r_1^2 : r_2^2$. The pull of each piece is its mass divided by the square of its distance. So the two pulls are equal, and they have opposite directions. All directions together give $0$.
:::

This is the proposition 70 in the first book of the *Principia*. Proposition 71 says what happens outside: there the ball pulls as if all of it sat in the centre.

## Down in the mine

In a mine at the distance $r$ from the centre only the ball below you counts. What lies above you, in all directions, is a hollow ball around you, and it does nothing.

If the Earth had the same density everywhere, $M(r)$ would be proportional to $r^3$, and the pull to $r$. It would become weaker on the way down, evenly, until it is $0$ in the centre.

:::pause
In the real Earth the density grows with the depth. Find out when the pull *grows* on the way down. (Differentiate $\frac{M(r)}{r^2}$, and use the mean density $\overline\varrho$ of the ball below you.)
+++
We have $M'(r) = 4\pi r^2\varrho(r)$ and $M(r) = \frac{4\pi}3r^3\,\overline\varrho$. So
$$\frac d{dr}\frac{M(r)}{r^2} = 4\pi\varrho(r) - \frac{2M(r)}{r^3} = 4\pi\left(\varrho(r) - \frac23\overline\varrho\right) .$$
So the pull grows on the way down exactly where the density is less than two thirds of the mean density of the ball below.
:::

The mean density of the Earth is about $5.5$ grams for a cubic centimetre, and the rocks near the surface have about $2.7$. This is less than two thirds of $5.5$. So in a mine one is a little heavier than above. In the [model of the Earth that geophysicists use][^prem] the pull stays close to $10$ metres per second squared all the way through the mantle, and it is strongest at the border of the core, nearly $2900$ kilometres deep. Only from there it decreases to $0$.

[^prem]: A. M. Dziewonski and D. L. Anderson, *Preliminary reference Earth model*, 1981. The densities come from the travel times of earthquake waves, and from the mass of the Earth and its moment of inertia. At the border of the core the pull is about $10.7$ metres per second squared.

::drills mine

:::recall guess
This was your guess about the apple.
:::

:::write whole-proof proof | One strength, one sphere, with nothing in front of you
Let $\varrho \ge 0$ be a continuous function of the distance $r \ge 0$, and let $g$ be a field in space with continuous partial derivatives with $\operatorname{div}g(x) = -4\pi G\varrho(|x|)$. Suppose that $g(x) = -h(|x|)\frac x{|x|}$ for $x \ne 0$. Find $h$. Conclude that there is no pull in the empty inside of a hollow ball, and that outside of a ball the pull is that of its whole mass in the centre.
+++ hint
Use the sphere around the centre that goes through the point.
+++
Let $r > 0$, and let $K$ be the ball with the radius $r$ around the centre. The flux of $g$ out through its sphere is the integral of $\langle g, \nu\rangle$ with $\nu = \frac x{|x|}$, so it is $-h(r)$ times the area, $-4\pi r^2h(r)$. By the theorem on the ball it is also
$$\begin{aligned}\int_K\operatorname{div}g &= -4\pi G\int_K\varrho(|x|)\,dx \\[2pt] &= -4\pi G\int_0^r4\pi s^2\varrho(s)\,ds = -4\pi G\,M(r) .\end{aligned}$$
So $h(r) = \frac{G\,M(r)}{r^2}$.

If $\varrho(s) = 0$ for $s < r_0$, then $M(r) = 0$ for $r \le r_0$, and $g = 0$ there. If $\varrho(s) = 0$ for $s > r_1$, then $M(r) = M(r_1)$ for all $r \ge r_1$, the whole mass. So $h(r) = \frac{G\,M(r_1)}{r^2}$, and this is the pull of a point with this mass in the centre.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The divergence is the strength of the sources. The flux through a closed surface counts the sources inside.
- The pull of a stone decreases as the area of a sphere grows. So its flux is the same through each sphere around it.
- If a field looks the same from all sides, one sphere is enough to find it. Without the symmetry the count alone does not find it.
- For even shells only the mass nearer to the centre counts, as if it sat in the centre. In a hollow ball there is no pull.
- On the way down the pull grows as long as the density is less than two thirds of the mean density below.
:::

## Problems

:::write cavity proof | A cave that is not in the middle
A ball with the centre $0$ has the same density $\varrho$ everywhere, except for an empty cave, which is a ball with the centre $a$, wholly inside of it. Show that in the cave the pull is the same at each point, in strength and direction. (Pulls add up.)
+++ hint
The full ball is the ball with the cave, plus a small ball that fills the cave.
+++
In a full ball with the constant density $\varrho$ and the centre $0$ we have $M(r) = \frac{4\pi}3\varrho r^3$. So the pull at the point $x$ inside is $-G\frac{4\pi}3\varrho r \cdot \frac x{|x|} = -\frac{4\pi}3G\varrho\,x$. The small ball that would fill the cave pulls at a point $x$ in it with $-\frac{4\pi}3G\varrho(x - a)$. The pull of the ball with the cave is the difference,
$$-\frac{4\pi}3G\varrho\,x + \frac{4\pi}3G\varrho(x - a) = -\frac{4\pi}3G\varrho\,a .$$
It does not depend on $x$. In the cave everything falls in the same direction, from the centre of the cave towards that of the ball, and equally fast.

(The densities jump at the border here. The formula for a full ball still holds, as a limit of continuous densities.)
:::

:::write wire proof | Wires and plates
Use the count for boxes, cylinders and other bodies too.

(a) A straight wire without ends has the mass $\lambda$ for each metre. Assume that its pull points straight towards the wire and that its strength depends only on the distance from the wire. How does the strength depend on the distance?

(b) A plate without a border has the mass $\sigma$ for each square metre. Assume that its pull points straight towards the plate, with the same strength at both sides at the same distance. How does the strength depend on the distance?
+++ hint
Choose a surface that is at each of its points either parallel to the pull or at a right angle to it.
+++
(a) Take a cylinder around the wire with the length $l$ and the radius $r$. Through its two flat ends nothing passes, since the pull is parallel to them. Through the curved side, with the area $2\pi rl$, passes $-2\pi rl\,h(r)$. Inside is the mass $\lambda l$. So $2\pi rl\,h(r) = 4\pi G\lambda l$ and $h(r) = \frac{2G\lambda}r$.

(b) Take a box, or an upright cylinder, with the ground area $A$, cut in the middle by the plate, with its ends at the distance $r$. Nothing passes through the upright sides. Through both ends together passes $-2A\,h(r)$. Inside is the mass $\sigma A$. So $h(r) = 2\pi G\sigma$. It does not depend on the distance at all.
:::

:::write potato proof | From far away
A body of any shape has the mass $m$ and lies in the ball with the radius $R$ around the origin. Let $g(x)$ be its pull at a point $x$ with $|x| = r > 2R$. Show that it differs from the pull of the same mass in the origin by at most $\frac{CGmR}{r^3}$, with a number $C$ that does not depend on the body. What does this say about planets that are not round?
+++ hint
Let $k(y) = \frac{x - y}{|x - y|^3}$. How much can it change between $0$ and $y$?
+++
A piece of the body with the mass $dm$ at the point $y$, $|y| \le R$, gives $-G\,k(y)\,dm$. On the segment from $0$ to $y$ all points have at least the distance $r - R > \frac r2$ from $x$. For $u = x - y$ the derivative of $\frac u{|u|^3}$ in a direction $v$ with $|v| = 1$ is $\frac v{|u|^3} - \frac{3\langle u, v\rangle u}{|u|^5}$, and its length is at most $\frac4{|u|^3}$. So
$$|k(y) - k(0)| \le |y| \cdot \frac4{(r/2)^3} \le \frac{32R}{r^3} .$$
Add up over the body: the difference of the pulls is at most $\frac{32\,GmR}{r^3}$.

The pull itself is about $\frac{Gm}{r^2}$. So the relative error is at most about $\frac{32R}r$. From far away every body pulls like a point. For even shells the error is $0$, already at the surface.
:::
