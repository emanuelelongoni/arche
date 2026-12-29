---
id: dev.ana.lebesgue.change-of-variables.crowded-field
title: How does a bent map move volume?
status: draft
commission: the reading "how-does-a-bent-map-move-volume" of the inquiry "averages" in docs/proposals/levels
checks: dev.ana.lebesgue.change-of-variables.crowded-field/checks/
mathematics: dev.ana.lebesgue.change-of-variables.crowded-field/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Choose a random point in a round field. Do it like this. Choose a distance from the centre, evenly between $0$ and the radius. Then choose a direction, evenly around the circle, and independently of the distance. Do this a thousand times.

The points crowd in the middle. On average five hundred of them lie in the inner disc with half the radius, and this disc has only a quarter of the area.

:::write guess line
Each choice was fair. Why is the result not? And how must one choose the distance, so that the field is filled evenly?
:::

::live ana-averages/field

## To carry a measure

The two choices give a point $(r, \theta)$ in a rectangle, and there it is evenly distributed. The map

$$\varphi(r, \theta) = (r\cos\theta, r\sin\theta)$$

carries it to the field. So we have a measure on the rectangle and a map. What is the measure in the field?

This needs no calculation. A point of the field lies in the set $B$ exactly if the point of the rectangle lies in $\varphi^{-1}(B)$.

:::atom ana.density.push-forward | The image of a measure
Let $\mu$ be a measure on $X$, and let $\varphi : X \to Y$ be a measurable map. For measurable $B \subseteq Y$ let $\varphi_*\mu(B) = \mu(\varphi^{-1}(B))$. This is a measure on $Y$, and for every measurable $g \ge 0$ on $Y$
$$\int_Y g\,d(\varphi_*\mu) = \int_X g(\varphi(x))\,d\mu(x) .$$
:::

:::pause
Why does the formula for integrals hold? Begin with a function $g$ that is $1$ on a set $B$ and $0$ elsewhere.
+++
For such a $g$ both sides are $\mu(\varphi^{-1}(B))$, by the definition. So the formula holds for sums of multiples of such functions, and [by increasing limits](/read/dev.ana.measure.monotone.sorted-coins) for all measurable $g \ge 0$.
:::

There is no factor in this formula, and no determinant. It holds for each measurable map, however it bends or folds. A factor appears only if one *compares the image with the area that is already there*.

:::pause
Let the field have the radius $1$. What is the chance to land in the ring between the distances $r$ and $r + s$? What is the area of this ring? What does the ratio tend to for $s \to 0$?
+++
The chance is $s$. The area is $\pi(r + s)^2 - \pi r^2 = \pi s(2r + s)$. The ratio is $\frac1{\pi(2r + s)}$, and it tends to $\frac1{2\pi r}$. So the image has [the density $\frac1{2\pi r}$][^rings] for the area. In the middle it grows without bound.
:::

[^rings]: ![rings]
  Rings of the same width have the same chance, but the outer ones have more area.

:::pause
Now find a fair way. The distance $R$ must be such that the inner disc of radius $r$ has the chance $r^2$. How do you get such an $R$ from an even choice $U$ in $[0, 1]$?
+++
Take $R = \sqrt U$. Then $R \le r$ means $U \le r^2$, and this has the chance $r^2$. So $R$ is large more often than small.
:::

::drills carry

## Two directions

Here most people stumble once. Take the simplest map, $\varphi(x) = 2x$ on the line. It makes intervals twice as long. Which factor belongs to it, $2$ or $\frac12$?

Both, but they answer [different questions][^double].

[^double]: ![double]
  Above, the length of $[0, 1]$ is carried to $[0, 2]$ and becomes thinner. Below, the length is first given the weight $2$, and the image is the plain length.

*What becomes of the length?* The length of $[0, 1]$ is carried to the interval $[0, 2]$. The total is still $1$, so it is spread out more thinly. The image has the density $\frac12$.

*Which measure becomes the length?* If one first gives the length on $[0, 1]$ the weight $2$, then its image is the plain length on $[0, 2]$.

The second question is the one that one asks when one substitutes in an integral. One wants to calculate $\int g(y)\,dy$, with the plain length, by an integral over $x$:

$$\int_0^2g(y)\,dy = \int_0^1g(2x) \cdot 2\,dx .$$

:::pause
Let $\varphi$ be one to one, and let $\varphi$ and its inverse have continuous derivatives. Which two factors do you expect in several variables?
+++
Near a point $x$ the map is almost the linear map $D\varphi(x)$, and [a linear map multiplies each volume](/atom/ana.lebesgue.linear) by the absolute value of its determinant. So $|\det D\varphi(x)|\,dx$ should become $dy$. And $dx$ itself should become the measure with the density $\frac1{|\det D\varphi(x)|}$ at the point $y = \varphi(x)$, that is, $|\det D(\varphi^{-1})(y)|\,dy$.
:::

::drills directions

## One small cube

:::atom ana.lebesgue.change-of-variables | The substitution
Let $U$ and $V$ be open sets in $\mathbb R^n$, and let $\varphi : U \to V$ be one to one and onto, such that $\varphi$ and $\varphi^{-1}$ have continuous partial derivatives. Then for every Borel function $g \ge 0$ on $V$
$$\int_V g(y)\,dy = \int_U g(\varphi(x))\,|\det D\varphi(x)|\,dx .$$
The same holds for integrable $g$.
:::

::live ana-averages/cube

The heart is one small cube $Q$ with the centre $a$. Let $A = D\varphi(a)$. On $Q$ the derivative is close to $A$. So $A^{-1}\varphi$ has a derivative close to the identity.

:::pause
Measure lengths by the largest coordinate, so that cubes are balls. Let the norm of $A^{-1}D\varphi(x)$ be at most $1 + \varepsilon$ on $Q$. In which cube does $A^{-1}\varphi(Q)$ lie? What follows for the volume of $\varphi(Q)$?
+++
A map whose derivative has at most the norm $1 + \varepsilon$ makes distances at most $1 + \varepsilon$ times as large. So $A^{-1}\varphi(Q)$ lies in the cube around $A^{-1}\varphi(a)$ whose side is $1 + \varepsilon$ times as long. So $\varphi(Q)$ lies in the image of this cube under $A$, [a slanted box][^cell], and
$$|\varphi(Q)| \le |\det A|\,(1 + \varepsilon)^n\,|Q| .$$
:::

[^cell]: ![cell]
  The image of the small square lies in a slightly enlarged parallelogram.

Now cut a large cube into very small ones, on which the derivative changes very little. Add up, and let $\varepsilon \to 0$. This gives

$$|\varphi(Q)| \le \int_Q|\det D\varphi(x)|\,dx$$

for every closed cube in $U$. From cubes one gets to open sets, since each open set consists of countably many cubes that overlap at most in their borders. And from open sets to Borel sets $E$, from outside:

$$|\varphi(E)| \le \int_E|\det D\varphi(x)|\,dx .$$

(For the last step cubes inside of $E$ would not be enough. [Dust](/read/dev.ana.lebesgue.differentiation.grain-of-dust) contains no cube.)

## The other half for nothing

We have an upper bound for the volume of the image. Now one expects the hard part, a lower bound: the image of a small cube must not have holes, and one would have to show that it contains a certain parallelepiped.

*This is not necessary.* The inequality holds for all maps of our kind, and the inverse map is one of them.

:::pause
From the inequality for sets one gets, for all Borel functions $g \ge 0$,
$$\int_Vg(y)\,dy \le \int_Ug(\varphi(x))\,|\det D\varphi(x)|\,dx . \qquad (*)$$
Use $(*)$ for the inverse map $\varphi^{-1} : V \to U$ and for the function $k(x) = g(\varphi(x))\,|\det D\varphi(x)|$ on $U$. What do you get?
+++
$$\int_Uk(x)\,dx \le \int_Vk(\varphi^{-1}(y))\,|\det D(\varphi^{-1})(y)|\,dy .$$
At $x = \varphi^{-1}(y)$ the two matrices $D\varphi(x)$ and $D(\varphi^{-1})(y)$ are inverse to each other, by the chain rule. So their determinants cancel, and the right side is $\int_Vg(y)\,dy$. Together with $(*)$ there is no room left between the two integrals. They are equal.
:::

An upper bound that holds for everybody is also a lower bound. One meets this trick again and again. It works whenever the inverse of a map is as good as the map itself.

Now the question about one small cube has its answer. The volume of $\varphi(Q)$ is the integral of the continuous function $|\det D\varphi|$ over $Q$. So for cubes that shrink around a point $a$

$$\frac{|\varphi(Q)|}{|Q|} \to |\det D\varphi(a)| .$$

## Two warnings

*One to one.* The map $\varphi(x) = x^2$ on the set of all $x \ne 0$ takes each positive value twice. If one forgets this, one gets twice the integral.

:::pause
The polar map $(r, \theta) \mapsto (r\cos\theta, r\sin\theta)$ is one to one on the open set $0 < r < \infty$, $0 < \theta < 2\pi$. Which points of the plane are missing? Why does it not matter? What is the determinant?
+++
The half line of the points $(x, 0)$ with $x \ge 0$ is missing. It has the area $0$. The matrix is
$$\begin{pmatrix} \cos\theta & -r\sin\theta \\ \sin\theta & r\cos\theta \end{pmatrix} ,$$
and its determinant is $r$. So the integral of $f$ over the plane is $\int_0^{2\pi}\int_0^\infty f\,r\,dr\,d\theta$.
:::

*The absolute value.* On the line one writes $\int_{\varphi(a)}^{\varphi(b)}g(y)\,dy = \int_a^bg(\varphi(x))\varphi'(x)\,dx$ without an absolute value. There an integral has a direction. If $\varphi$ falls, the ends are exchanged, and this gives the sign. An integral over a set has no direction, and the factor is positive.

:::atom ana.lebesgue.polar | Shells
There is a measure $\sigma$ on the unit sphere $S$ of $\mathbb R^n$ such that for every Borel function $f \ge 0$ on $\mathbb R^n$
$$\int_{\mathbb R^n}f(x)\,dx = \int_0^\infty\left(\int_Sf(r\theta)\,d\sigma(\theta)\right)r^{n-1}\,dr .$$
If $f(x) = k(|x|)$ depends only on the distance, this is $n v_n\int_0^\infty k(r)\,r^{n-1}\,dr$, where $v_n$ is the volume of the unit ball.
:::

:::pause
Calculate $\int e^{-(x^2 + y^2)}$ over the plane. What is $\int_{-\infty}^\infty e^{-x^2}\,dx$?
+++
The unit disc has the area $\pi$, so the integral is $2\pi\int_0^\infty e^{-r^2}r\,dr = \pi$. But $e^{-(x^2 + y^2)} = e^{-x^2}e^{-y^2}$, so it is also the square of the second integral. So $\int_{-\infty}^\infty e^{-x^2}\,dx = \sqrt\pi$. The factor $r$ made the first integral easy.
:::

::drills calculate

## An area that motions leave alone

One can turn the question round once more. A map changes the area. Is there a weight for which it does not? Look at the upper half plane, the points $z = x + iy$ with $y > 0$, and at the maps

$$\varphi(z) = \frac{az + b}{cz + d}, \qquad a, b, c, d \text{ real}, \quad ad - bc = 1 .$$

These are the [motions of the hyperbolic plane](/atom/geo.hyperbolic.half-plane). The derivative of $\varphi$ is $\frac1{(cz + d)^2}$. As a map of the plane it turns and stretches by the factor $\frac1{|cz + d|^2}$, so areas are multiplied by $\frac1{|cz + d|^4}$. And the height of $\varphi(z)$ is $\frac y{|cz + d|^2}$.

:::pause
Find a weight $w(y)$ such that the measure $w(y)\,dx\,dy$ is carried to itself by all these maps.
+++
The factor for the area is the square of the factor for the height. So $\frac{dx\,dy}{y^2}$ does not change: above, the area is multiplied by $\frac1{|cz + d|^4}$, and so is $y^2$ below.
:::

This is the hyperbolic area. No other weight does it, up to a constant factor.

:::recall guess
This was your guess about the field.
:::

:::write whole-proof proof | From one inequality to the formula, with nothing in front of you
Suppose you know for each map $\varphi : U \to V$ as in the theorem and each Borel set $E \subseteq U$ that $|\varphi(E)| \le \int_E|\det D\varphi(x)|\,dx$. Show that $\int_Vg(y)\,dy = \int_Ug(\varphi(x))\,|\det D\varphi(x)|\,dx$ for all Borel functions $g \ge 0$ on $V$.
+++ hint
First $\le$, from sets to functions. Then use this for the inverse map.
+++
Let $J(x) = |\det D\varphi(x)|$. Let $F \subseteq V$ be a Borel set and $E = \varphi^{-1}(F)$. Then the assumption says $\int_V1_F \le \int_U1_F(\varphi(x))J(x)\,dx$. So $\int_Vg \le \int_U(g \circ \varphi)J$ holds for sums of nonnegative multiples of such functions. Each Borel function $g \ge 0$ is an increasing limit of such sums, and the integrals converge on both sides. So it holds for all $g$.

The map $\psi = \varphi^{-1} : V \to U$ is of the same kind. Use the inequality for $\psi$ and the function $k = (g \circ \varphi)J$:
$$\int_U(g \circ \varphi)J \le \int_Vg(y)\,J(\psi(y))\,|\det D\psi(y)|\,dy .$$
Since $\varphi(\psi(y)) = y$, the chain rule gives $D\varphi(\psi(y))\,D\psi(y) = 1$. So $J(\psi(y))\,|\det D\psi(y)| = 1$, and the right side is $\int_Vg$. Both inequalities together give the formula.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One can carry a measure along each measurable map. Ask for the measure of the preimage. No factor appears.
- The factor comes from comparing with the volume that is already there. $|\det D\varphi(x)|\,dx$ becomes $dy$, and $dx$ becomes $|\det D(\varphi^{-1})(y)|\,dy$.
- A small cube becomes almost a slanted box. This gives an upper bound for volumes.
- The same bound for the inverse map gives the lower one.
- Check that the map is one to one, up to a set of volume $0$, and take the absolute value.
:::

## Problems

:::write ball proof | A fair point in a ball
You have a machine that gives random numbers, evenly in $[0, 1]$ and independent of each other. How do you get a point that is evenly distributed in the unit ball of $\mathbb R^n$, if somebody gives you a random direction? Then find the average distance of such a point from the centre, and say what happens to it for large $n$.
+++ hint
What is the chance of the inner ball of radius $r$?
+++
The inner ball of radius $r$ has the share $r^n$ of the volume. So take $R = U^{1/n}$ with an even choice $U$, and the point $R\theta$ with a direction $\theta$ that has the measure $\sigma$ divided by its total, independent of $U$. By the formula for shells the chance that $R \le r$ and $\theta \in T$ is $r^n\frac{\sigma(T)}{\sigma(S)}$, and the share of the volume is the same number.

The average distance is $\int_0^1u^{1/n}\,du = \frac n{n + 1}$. It tends to $1$. In high dimensions nearly all of the ball is near its border.
:::

:::write quotient proof | A quotient of two bell curves
Let $X$ and $Y$ be independent random numbers with the density $\frac1{\sqrt{2\pi}}e^{-x^2/2}$. Find the density of $Q = \frac YX$. (The case $X = 0$ has the chance $0$.)
+++ hint
Use the coordinates $x$ and $q = \frac yx$, for $x > 0$ and for $x < 0$.
+++
The pair $(X, Y)$ has the density $\frac1{2\pi}e^{-(x^2 + y^2)/2}$ in the plane. The map $(x, q) \mapsto (x, xq)$ is one to one from the points with $x \ne 0$ onto the points with $x \ne 0$. Its matrix is $\begin{pmatrix} 1 & 0 \\ q & x \end{pmatrix}$, and the determinant is $x$. So for a Borel set $B$
$$P(Q \in B) = \int_B\int_{-\infty}^\infty\frac1{2\pi}e^{-x^2(1 + q^2)/2}\,|x|\,dx\,dq .$$
The inner integral is $\frac2{2\pi}\int_0^\infty e^{-x^2(1 + q^2)/2}\,x\,dx = \frac1{\pi(1 + q^2)}$. This is the density of $Q$. It has no mean, since $\frac{|q|}{\pi(1 + q^2)}$ is not integrable.
:::

:::write simplex proof | A corner of a cube
Let $T$ be the set of all $x \in \mathbb R^n$ with $x_i > 0$ and $x_1 + \cdots + x_n < 1$. Show that $\varphi(x) = (x_1,\ x_1 + x_2,\ \dots,\ x_1 + \cdots + x_n)$ maps $T$ one to one onto the set of all $y$ with $0 < y_1 < y_2 < \cdots < y_n < 1$, and find the volume of $T$ without an integral. If $n$ numbers are chosen independently and evenly in $[0, 1]$, what is the chance that their sum is less than $1$?
+++ hint
How many orders can $n$ different numbers have?
+++
The inverse map is $x_1 = y_1$ and $x_i = y_i - y_{i-1}$. The conditions $x_i > 0$ say $0 < y_1 < \cdots < y_n$, and the sum is $y_n$. The matrix of $\varphi$ has zeros above the diagonal and ones on it, so the determinant is $1$. So $T$ has the same volume as the set of the $y$.

The points of the open unit cube with different coordinates are divided into $n!$ sets, by the order of the coordinates. Exchanging coordinates carries one of them to another without changing the volume. The points with two equal coordinates lie in finitely many hyperplanes and have the volume $0$. So each of the sets has the volume $\frac1{n!}$, and this is the volume of $T$. It is also the chance that the sum is less than $1$.
:::
