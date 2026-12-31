---
id: dev.ana.lebesgue.change-of-variables.crowded-field
title: How does a bent map move volume?
status: draft
commission: the reading "how-does-a-bent-map-move-volume" of the inquiry "averages" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.lebesgue.change-of-variables.crowded-field/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Grain is sown on [a round field][^field] of radius $1$ as follows. For each grain choose a direction, each equally likely, and independently a distance from the centre, evenly between $0$ and $1$.

[^field]: ![field]
  $700$ grains, sown in this way. Near the centre they stand much closer together.

:::pause
Which part of the grains falls within the distance $\frac12$ of the centre? Which part of the field is this?
+++
One half of the grains, but only one quarter of the area. So near the centre the field is crowded.
:::

Both choices were even. Still the result is uneven. Something happens on the way from the two numbers $(r, \theta)$ to the point of the field: the map from numbers to points squeezes some places and stretches others.

:::write guess line
How would you choose the distance, so that the grains fall evenly on the whole field?
:::

## Carry a measure along a map

Let us first say exactly what the map does with the measure. Let $\mu$ be a measure on $X$ and $\varphi : X \to Y$ a map. A measurable set $B$ in $Y$ gets what lies in all points that land in $B$.

:::atom ana.density.push-forward | Carry a measure along a map
Let $\varphi : X \to Y$ be a map for which $\varphi^{-1}(B)$ is measurable for each measurable set $B$ in $Y$. Then $\varphi_*\mu(B) = \mu(\varphi^{-1}(B))$ defines a measure on $Y$, the *image* of $\mu$. For each measurable $g : Y \to [0, \infty]$

$$\int_Yg\,d(\varphi_*\mu) = \int_Xg(\varphi(x))\,d\mu(x) .$$
:::

:::pause
The formula contains no derivative. Why not?
+++
Because nothing is compared. The mass is carried from one place to another, and each grain keeps its value of $g$. For a set $B$ the formula is the definition. Sums and growing limits give all other $g$.
:::

A derivative comes in only when we *compare the image with a measure that is already there*, for example with the volume of $Y$.

:::pause
Let $\varphi(x) = 2x$ on $[0, 1]$, and let $\mu$ be the length. What does the image of $\mu$ give to an interval in $[0, 2]$? What is its density for the length there?
+++
It gives half of the length of the interval, for the interval has been stretched by $2$. So the density is $\frac12$, one divided by the slope. *Where the map stretches, the image becomes thin.*
:::

People often mix up these two things. Ask how the volume of a small piece *changes*, and the answer is the factor $2$. Ask how *dense* the image of the volume is, and the answer is $\frac12$.

::drills carry

## One small cube

Now let $U$ and $V$ be open sets in $\mathbb R^n$, and let $\varphi : U \to V$ be bijective. Let $\varphi$ and its inverse have continuous partial derivatives. How large is the image of a small cube?

:::pause
Which two things do you know already, one about [the map near a point][^linear], and one about volume?
+++
Near a point $a$ the map is almost $\varphi(a) + D\varphi(a)(x - a)$, where $D\varphi(a)$ is the matrix of the partial derivatives. And a matrix $M$ multiplies [every volume by $|\det M|$][^det].
:::

[^linear]: [What takes the place of the slope?](/read/dev.ana.linearise.derivative.step-that-vanished)

[^det]: [What does a determinant do to volume?](/read/dev.ana.lebesgue.linear.slanted-cat)

So one guesses that a small cube $Q$ around $a$ becomes a slightly bent box with a volume of about $|\det D\varphi(a)|\,\lambda(Q)$. But "about" is dangerous here. The bent box is not the box, and [the errors of many small cubes][^bent] could add up.

[^bent]: ![bent]
  A square and its image. Undo the linear part, and the image lies in a square that is only slightly larger than the first one.

:::pause
Let $M = D\varphi(a)$ and look at $M^{-1}\varphi$ on a small cube $Q$ around $a$. What is its derivative near $a$? Where does it send $Q$?
+++
Its derivative is close to the unit matrix. So the distances to the centre grow at most by a factor $1 + \varepsilon$, if the cube is small and distances are measured by the largest coordinate. So $M^{-1}\varphi(Q)$ lies in a cube whose side is $1 + \varepsilon$ times as long.
:::

Now apply $M$ again. The volume of $\varphi(Q)$ is at most $|\det M|(1 + \varepsilon)^n\lambda(Q)$. On a closed cube in $U$ the derivatives change [evenly little][^even], so one $\varepsilon$ is enough for all small cubes into which it is divided. Add over them, and let $\varepsilon$ go to $0$:

$$\lambda(\varphi(Q)) \le \int_Q|\det D\varphi(x)|\,dx .$$

[^even]: A continuous function on a closed and bounded set in $\mathbb R^n$ is uniformly continuous: one $\delta$ serves for all points.

This is an upper bound only. The image lies *in* a cube that is slightly too large. That it also *contains* a cube that is slightly too small is true, but harder to show. One has to know that a bent cube has no holes.

:::pause
Is there a way to get the other inequality for nothing? You know the upper bound for every map of this kind.
+++
The inverse map $\varphi^{-1} : V \to U$ is a map of this kind too. Use the upper bound for it. What is an upper bound for the inverse is a lower bound for the map.
:::

## The same inequality, backwards

Open sets are made of countably many small cubes without common inner points, and [open sets come close to each Borel set][^open]. So the inequality holds for every Borel set in $U$. Then it holds for sums and growing limits, and so for each Borel function $g : V \to [0, \infty]$:

$$\int_Vg(y)\,dy \le \int_Ug(\varphi(x))\,|\det D\varphi(x)|\,dx .$$

[^open]: In a small cube around each point, whose closure lies in $U$, both sides are finite measures. [How few sets decide a measure?](/read/dev.ana.measure.generator.four-boxes)

:::pause
Now read the right side as an integral over $U$ of a new function, and use the inequality for $\varphi^{-1}$. Which two determinants meet?
+++
The right side is $\int_UG(x)\,dx$ with $G(x) = g(\varphi(x))\,|\det D\varphi(x)|$. For the map $\varphi^{-1} : V \to U$ the inequality says that this is at most the integral over $V$ of $G(\varphi^{-1}(y))\,|\det D\varphi^{-1}(y)|$. This function is $g(y)$ times the two determinants, at points that belong together. By the chain rule the two matrices are inverse to each other. So the product of the determinants is $1$, and the last integral is $\int_Vg(y)\,dy$ again.
:::

So the left side is at most the right side, and the right side is at most the left side.

:::atom ana.lebesgue.change-of-variables | Change of variables
Let $U, V$ be open sets in $\mathbb R^n$, and let $\varphi : U \to V$ be bijective, where $\varphi$ and $\varphi^{-1}$ have continuous partial derivatives. For each Borel function $g : V \to [0, \infty]$

$$\int_Vg(y)\,dy = \int_Ug(\varphi(x))\,|\det D\varphi(x)|\,dx .$$

The same holds for integrable $g : V \to \mathbb C$.
:::

This proof is due to Schwartz. Notice what made it short: we never drew the image of a cube exactly.

On the line this is [the substitution rule][^subst], with one difference. There one writes $\varphi'(x)$ without absolute value, because an integral from right to left counts negatively. Here a set has no direction, so the absolute value is needed.

[^subst]: If $\varphi$ goes down, the ends of the interval change places, and the two signs cancel each other.

::drills factor

## Back to the field

For the field the map is $\varphi(r, \theta) = (r\cos\theta, r\sin\theta)$.

:::pause
Find $|\det D\varphi|$. Then find the density of the grains on the field.
+++
The matrix has the rows $(\cos\theta, -r\sin\theta)$ and $(\sin\theta, r\cos\theta)$. Its determinant is $r(\cos^2\theta + \sin^2\theta) = r$. The even choice has the density $\frac1{2\pi}$ on the pairs $(r, \theta)$ with $0 < r < 1$ and $0 < \theta < 2\pi$. The map multiplies small areas there by about $r$. So the density on the field is $\frac1{2\pi r}$ at the distance $r$ from the centre. [It is not bounded.][^cut]
:::

[^cut]: The map is bijective from $(0, 1) \times (0, 2\pi)$ onto the open disc without a radius. The radius and the border have the area $0$ and do not count.

:::recall guess
For an even field the density must be $\frac1\pi$. A ring between $r$ and $r + \delta$ has an area of about $2\pi r\delta$, so the distance must have the density $2r$. Then the chance of a distance of at most $r$ is $r^2$. You get it if you choose $s$ evenly in $[0, 1]$ and take [the distance $\sqrt s$][^even2].
:::

[^even2]: ![even]
  $700$ grains with the distance $\sqrt s$. ([The problem on its own](/atom/x.ana.density.disc))

::live ana-lebesgue/own-field

In a space of any dimension there is a formula for rings too. It needs no angles, only the parts of the sphere.

:::atom ana.lebesgue.polar | Polar coordinates in space
Let $S$ be the unit sphere in $\mathbb R^n$. For a Borel set $T$ in $S$ let $\sigma(T)$ be $n$ times the volume of the cone $\{r\theta : 0 < r \le 1,\ \theta \in T\}$. Then for each Borel function $f : \mathbb R^n \to [0, \infty]$

$$\int_{\mathbb R^n}f(x)\,dx = \int_0^\infty\Bigl(\int_Sf(r\theta)\,d\sigma(\theta)\Bigr)r^{n - 1}\,dr .$$
:::

:::pause
Where does the factor $r^{n - 1}$ come from? Compare the cones over $T$ of the lengths $a$ and $1$.
+++
The longer cone is the shorter one, stretched by $a$ in all directions. So its volume is $a^n$ times as large, that is, $\frac{a^n}n\sigma(T) = \sigma(T)\int_0^ar^{n - 1}\,dr$. So both sides of the formula agree on cones, and [cones decide][^cones].
:::

[^cones]: The common part of two cones that begin at the centre is again one. They generate all Borel sets of the space without the centre, and pieces of finite volume exhaust it. This is the theorem on few sets that decide a measure, together with integration in slices.

For example, the ball of radius $R$ has the volume $\int_0^R\sigma(S)r^{n - 1}dr = \frac{\sigma(S)}nR^n$. So the surface of the unit ball is $n$ times its volume: $2\pi$ and $\pi$ in the plane, $4\pi$ and $\frac{4\pi}3$ in space.

::drills polar

## An area that a map respects

The other way round one can ask: *which* measure does a given map leave as it is? On the upper half $y > 0$ of the plane stretch everything by $2$. All areas grow by the factor $4$. But the height $y$ of each point is doubled too. So if one measures a small piece with $\frac{dx\,dy}{y^2}$, the two factors cancel.

This works for more. Write the points as complex numbers $z = x + iy$ with $y > 0$, and let $\varphi(z) = -\frac1z$. This map turns the half plane [inside out][^half].

:::pause
The map has the complex derivative $\frac1{z^2}$. As a map of the plane it turns and stretches by $\left|\frac1{z^2}\right|$. By which factor does it change small areas? What is the new height?
+++
Areas change by the square of the stretching, so by $\frac1{|z|^4}$. The new height is the imaginary part of $-\frac1z = \frac{-x + iy}{|z|^2}$, so it is $\frac y{|z|^2}$. Its square contains the same factor $\frac1{|z|^4}$. So $\frac{dx\,dy}{y^2}$ does not change.
:::

[^half]: ![half]
  Fields that all have the same area for $\frac{dx\,dy}{y^2}$. Towards the border they look smaller and smaller.

Together with the shifts to the side these maps generate a large group. The half plane with this area is the home of another geometry, in which there is more than one parallel. The group keeps its areas as the shifts and rotations keep ours.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To carry a measure along a map one needs no derivative. The determinant comes in when one compares the image with the volume.
- A small cube becomes almost a linear image of itself. So its volume is multiplied by about $|\det D\varphi|$. The density of the image of the volume is one divided by this.
- An easy inequality, used for the map and for its inverse, gives equality.
- In polar coordinates in the plane the factor is $r$, in dimension $n$ it is $r^{n - 1}$.
:::

:::write proof proof | From memory
Suppose you know for all maps $\varphi : U \to V$ as in the theorem, and all Borel functions $g : V \to [0, \infty]$, that $\int_Vg(y)\,dy \le \int_Ug(\varphi(x))\,|\det D\varphi(x)|\,dx$. Show that equality holds.
+++ hint
Which other map satisfies the assumptions?
+++
Let $G(x) = g(\varphi(x))\,|\det D\varphi(x)|$ for $x$ in $U$. The map $\varphi^{-1} : V \to U$ satisfies the assumptions as well. So $\int_UG(x)\,dx \le \int_VG(\varphi^{-1}(y))\,|\det D\varphi^{-1}(y)|\,dy$. The function on the right is $g(y)\,|\det D\varphi(x)|\,|\det D\varphi^{-1}(y)|$ with $x = \varphi^{-1}(y)$. As $\varphi \circ \varphi^{-1}$ is the identity, the chain rule says that the product of the two matrices is the unit matrix. So the product of the determinants is $1$, and the right side is $\int_Vg(y)\,dy$. Together with the first inequality this is equality.
:::

## Problems

:::write bell proof | The area under the bell
Let $I = \int_{-\infty}^\infty e^{-x^2}\,dx$. Calculate $I^2$ as an integral over the plane, and find $I$. Then find the surface $\sigma(S)$ of the unit sphere in $\mathbb R^4$ from $I^4$.
+++ hint
$e^{-x^2}e^{-y^2}$ depends only on the distance from the centre.
+++
Integrating in slices gives $I^2 = \int_{\mathbb R^2}e^{-(x^2 + y^2)}\,dx\,dy$. In polar coordinates this is $2\pi\int_0^\infty e^{-r^2}r\,dr = 2\pi \cdot \frac12 = \pi$. So $I = \sqrt\pi$, since $I > 0$. In the same way $\pi^2 = I^4 = \sigma(S)\int_0^\infty e^{-r^2}r^3\,dr$. With $s = r^2$ the integral is $\frac12\int_0^\infty se^{-s}\,ds = \frac12$. So $\sigma(S) = 2\pi^2$, and the unit ball in $\mathbb R^4$ has the volume $\frac{\pi^2}2$.
:::

:::write group proof | An even measure on a group
The positive numbers form a group with multiplication. Find a function $h > 0$ on $(0, \infty)$ such that $\nu(B) = \int_Bh(x)\,dx$ satisfies $\nu(aB) = \nu(B)$ for all $a > 0$ and all Borel sets $B$. Then do the same for the invertible real $2 \times 2$ matrices, seen as an open set in $\mathbb R^4$, and the maps $X \mapsto MX$ with an invertible matrix $M$.
+++ hint
By which factor does $X \mapsto MX$ change the volume in $\mathbb R^4$? Look at the two columns of $X$ one by one.
+++
By the change of variables $\nu(aB) = \int_Bh(ax)a\,dx$. So $h(ax)a = h(x)$ is enough, and $h(x) = \frac1x$ does it. The image of this measure under the logarithm is the ordinary length. For matrices $X \mapsto MX$ sends each of the two columns $v$ to $Mv$. So its determinant on $\mathbb R^4$ is $(\det M)^2$. We need $h(MX)(\det M)^2 = h(X)$. The function $h(X) = \frac1{(\det X)^2}$ does it, because $\det(MX) = \det M\det X$. So a group can carry a measure in which no element is special.
:::
