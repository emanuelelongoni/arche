---
id: ana.lebesgue.change-of-variables
status: draft
reading:
  - id: dev.ana.lebesgue.change-of-variables.crowded-field
    says: Why random points crowd in the middle of a field, and how one inequality gives the whole formula.
says: |-
  Let $U$ and $V$ be open sets in $\mathbb R^n$. Let $\varphi : U \to V$ be one to one and onto, and let $\varphi$ and $\varphi^{-1}$ have continuous partial derivatives. For every Borel function $g : V \to [0, \infty]$
  $$\int_V g(y)\,dy = \int_U g(\varphi(x))\,|\det D\varphi(x)|\,dx .$$
  The same formula holds for integrable $g : V \to \mathbb C$.
needs: 'The [derivative](/atom/ana.contract.total-derivative) $D\varphi(x)$ as a matrix, and the [integral](/atom/ana.measure.monotone) for the volume in $\mathbb R^n$.'
techniques:
  - name: Make the domain a box
    says: 'The set over which you integrate is complicated. Choose coordinates in which its borders are given by constants. Then integrate one variable after the other.'
  - name: Follow the symmetry
    says: 'The function depends only on $|x|$, on $xy$ or on $\frac yx$. Take this expression as a new coordinate.'
  - name: Let the inverse do the other half
    says: 'You have an inequality for all maps of a kind, and the inverse maps are of this kind too. Use it for the inverse. Often this gives equality.'
neighbours:
  stronger:
    items:
      - atom: ana.density.push-forward
        name: The image of a measure
        says: 'For any measurable map and any measure $\int g\,d(\varphi_*\mu) = \int g(\varphi(x))\,d\mu(x)$. There is no factor, since the volume in the target is not used.'
  weaker:
    items:
      - atom: ana.lebesgue.linear
        name: Linear maps
        says: 'The factor is the same at each point: $|A(E)| = |\det A|\,|E|$.'
      - atom: ana.lebesgue.polar
        name: Shells
        says: 'For the distance from the origin and the direction the factor is $r^{n-1}$.'
  elsewhere:
    items:
      - atom: geo.hyperbolic.area
        name: Area in the hyperbolic plane
        how: an area without a factor
        says: 'The weight $\frac1{y^2}$ is chosen such that the motions of the plane do not change the area.'
      - atom: geo.manifolds.stokes
        name: Integrals on curved spaces
        how: what makes them possible
        says: 'An integral on a curved space is calculated in coordinates. The formula says that it does not depend on them.'
      - atom: ana.contract.inverse-function
        name: The inverse function theorem
        how: when the hypothesis holds
        says: 'If $\varphi$ is one to one with continuous derivatives and its determinant is nowhere $0$, the inverse has continuous derivatives too.'
  confused:
    items:
      - name: The density of the image is the determinant
        says: 'It is $\frac1{|\det D\varphi|}$ at the corresponding point. If a map makes sets larger, the mass that it carries becomes thinner.'
      - name: A determinant without zeros is enough
        says: 'The map may still take values several times. The polar map with angles from $0$ to $4\pi$ does so.'
---

## One small box

:::note
![boxes]
*Small boxes.* The map bends the lines, but a small box becomes almost a parallelogram.
:::

Near a point $a$ a map with continuous derivatives is almost linear: $\varphi(a + h) \approx \varphi(a) + D\varphi(a)h$. So a small box becomes almost a slanted box. Its volume is $|\det D\varphi(a)|$ times as large.

The formula adds this up. On the right one weighs each small box in $U$ by the volume of its image. On the left one adds over the images.

| coordinates | map | factor |
| --- | --- | --- |
| polar | $(r\cos\theta, r\sin\theta)$ | $r$ |
| cylinder | $(r\cos\theta, r\sin\theta, z)$ | $r$ |
| sphere, $\vartheta$ from the north pole | $(r\sin\vartheta\cos\theta, r\sin\vartheta\sin\theta, r\cos\vartheta)$ | $r^2\sin\vartheta$ |
| sum and part | $(st, s(1 - t))$ | $s$, for $s > 0$ |

::drills factor

## Why it is true, line by line

::bench ana.lebesgue.change-of-variables

:::pause
Line 1 speaks of cubes. Why is a cube good here, and a ball less so?
+++
An open set is a union of countably many closed cubes that overlap at most in their borders. With balls this fails, since balls leave gaps. And a cube is also a ball, if one measures lengths by the largest coordinate. So the estimate for distances can be used for it.
:::

## Two borders that do not matter

The polar map is one to one only on an open set of angles, and it misses a half line. In practice one uses the formula in this way: remove from $U$ and from $V$ sets of volume $0$ until the hypotheses hold. The integrals do not notice it.

:::pause
Find $\int_D(x + y)\,dx\,dy$ over the parallelogram $D$ with the corners $(0, 0)$, $(2, 1)$, $(3, 3)$, $(1, 2)$.
+++
$D$ is the image of the unit square under $(s, t) \mapsto s(2, 1) + t(1, 2)$, with the determinant $3$. There $x + y = 3s + 3t$. So the integral is $3\int_0^1\int_0^1(3s + 3t)\,ds\,dt = 9$. This is the area $3$ times the value $3$ at the centre.
:::

::drills use

## Random numbers

If a random point $X$ has the density $f$ on $U$, then $Y = \varphi(X)$ has the density
$$f(\varphi^{-1}(y))\,|\det D(\varphi^{-1})(y)|$$
on $V$. This follows if one uses the formula for the inverse map. Here one meets the factor on the other side. If you are not sure which one is right, look at $\varphi(x) = 2x$: the values spread out, so the density becomes smaller.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write gamma-beta proof | Sum and part
For $a > 0$ let $\Gamma(a) = \int_0^\infty x^{a-1}e^{-x}\,dx$. Show for $a, b > 0$ that
$$\Gamma(a)\,\Gamma(b) = \Gamma(a + b)\int_0^1t^{a-1}(1 - t)^{b-1}\,dt .$$
+++ hint
Write the left side as an integral over the quarter plane, and take the sum $s = x + y$ and the part $t = \frac xs$.
+++
The left side is $\int_0^\infty\int_0^\infty x^{a-1}y^{b-1}e^{-(x+y)}\,dx\,dy$. The map $(s, t) \mapsto (st, s(1 - t))$ is one to one from $(0, \infty) \times (0, 1)$ onto the set of all $(x, y)$ with $x, y > 0$, and the inverse is $s = x + y$, $t = \frac x{x + y}$. Both have continuous derivatives. The matrix is $\begin{pmatrix} t & s \\ 1 - t & -s \end{pmatrix}$ with the determinant $-s$. So the integral is
$$\int_0^1\int_0^\infty(st)^{a-1}(s(1 - t))^{b-1}e^{-s}s\,ds\,dt = \int_0^\infty s^{a+b-1}e^{-s}\,ds \cdot \int_0^1t^{a-1}(1 - t)^{b-1}\,dt .$$
:::

:::write folding proof | A map that folds
Let $\varphi : U \to \mathbb R^n$ have continuous partial derivatives on the open set $U$, and let $\det D\varphi(x) \ne 0$ for all $x$. For $y \in \mathbb R^n$ let $N(y)$ be the number of points $x \in U$ with $\varphi(x) = y$. Show that
$$\int_UG(\varphi(x))\,|\det D\varphi(x)|\,dx = \int_{\mathbb R^n}G(y)\,N(y)\,dy$$
for every Borel function $G \ge 0$. You may use that $U$ is covered by countably many open sets on which $\varphi$ is one to one with an inverse that has continuous derivatives.
+++ hint
Cut $U$ into countably many disjoint pieces.
+++
Let $U_1, U_2, \dots$ be such open sets. Let $E_k$ be $U_k$ without $U_1, \dots, U_{k-1}$. These are disjoint Borel sets with the union $U$. Use the formula for $\varphi : U_k \to \varphi(U_k)$ and for the function $g = G \cdot 1_{\varphi(E_k)}$. The set $\varphi(E_k)$ is a Borel set, since it is the preimage of $E_k$ under the continuous inverse. So
$$\int_{E_k}G(\varphi(x))\,|\det D\varphi(x)|\,dx = \int_{\varphi(E_k)}G(y)\,dy .$$
Add over all $k$. The left sides give the integral over $U$. On the right each $y$ is counted for each $k$ with $y \in \varphi(E_k)$. On $E_k$ the map is one to one, and the $E_k$ are disjoint. So this is the number of $x \in U$ with $\varphi(x) = y$, which is $N(y)$.
:::
