---
id: geo.inversion.stereographic
status: draft
reading:
  - id: dev.geo.circles.globe.home-in-four
    says: How the shadow moves when the globe turns, and which fractional linear maps are turns.
  - id: dev.geo.triangle.sphere.three-darts
    says: The shapes of all triangles as the points of a sphere.
  - id: dev.ring.circle.sphere.one-minus-height
    says: What the functions on the sphere know.
says: |-
  *A lamp in the north pole $N$ of a globe throws a shadow on the plane of the equator. This map from the sphere without $N$ to the plane is a bijection, it carries circles to circles and lines, and it keeps all angles.*

  (The point with the coordinates $x, y, t$ has the shadow $\frac{x + iy}{1 - t}$, and $N$ gets the shadow $\infty$. A circle through $N$ has a line as its shadow.)
needs: 'The equations of a sphere and a plane. For the angles: the angle between two curves is that between their tangents.'
techniques:
  - name: Project from a point of the figure itself
    says: 'A line through a point of the sphere meets it in only one more point. So one parameter is enough, and it is found without a root.'
  - name: Add one point
    says: 'If a map is a bijection up to one point, give this point an image. The plane with $\infty$ is as round as the sphere.'
  - name: Compare lengths in all directions
    says: 'A map that stretches equally in all directions at a point keeps the angles there.'
neighbours:
  same:
    items:
      - atom: geo.inversion.circles
        name: An inversion in space
        says: 'The map is the inversion with the centre $N$ and the radius $\sqrt2$, restricted to the sphere.'
  stronger:
    items:
      - name: In all dimensions
        says: 'The same formula projects the sphere in $\mathbb R^{n + 1}$ to $\mathbb R^n$, and keeps angles and spheres.'
  weaker:
    items:
      - name: From the circle to the line
        says: 'In the plane one projects a circle from one of its points to a line. This finds all rational points of the circle.'
  elsewhere:
    items:
      - atom: geo.circles.turns
        name: Turns as formulas
        how: the sphere turns, and one watches the shadow
        says: 'The turns of the sphere become the maps $\frac{az + b}{-\bar bz + \bar a}$.'
  confused:
    items:
      - name: The projection from the centre
        says: 'A lamp in the centre of the globe turns great circles into lines, but it changes angles, and it shows only half of the globe.'
  next:
    items:
      - atom: geo.circles.circle-maps
        name: Maps that keep circles
        says: 'On the sphere all circles are alike, and the maps that keep them can be described completely.'
---

## Which map of the world is right?

:::note
![lamp-and-globe]
*From the side.* The southern half is made smaller, the northern half larger. Close to the lamp there is no end.
:::

No flat map of the globe has all distances right. So a map maker has to choose what should be right.

In antiquity one chose for maps of the sky that *circles should stay circles.* Put a lamp into one pole and look at the shadow. For the astrolabe, an instrument for reading the time from the stars, this was decisive, because its maker had to draw many circles of the sky and could do it with a compass. Only around 1600 was it seen that such a map has a second virtue: *all angles are right.* The shape of a small island comes out as it is, only its size does not.

The price is the size. The shadow of a small piece at the height $t$ is larger by the factor $\frac1{1 - t}$. Near the south pole this is $\frac12$, at the equator $1$, and near the lamp there is no bound.

::drills shadow

## Two ways to see the angles

**With a calculation.** Two points of the globe with the shadows $z$ and $w$ have the straight distance $\frac{2|z - w|}{\sqrt{1 + |z|^2}\sqrt{1 + |w|^2}}$. If $w$ comes close to $z$, this is almost $\frac2{1 + |z|^2}|z - w|$. The factor depends on the place $z$ but not on the direction. *So a small figure is only made larger or smaller, and its angles stay.*

**With tangents.** Take a point $P$ of the sphere and a line $\ell$ that touches the sphere in $P$.

:::pause
The plane through $N$ and $\ell$ cuts the sphere in a circle through $N$ and $P$. Compare the angles of this circle with its chord $NP$, once at $P$ and once at $N$. What does it say about the shadow of $\ell$?
+++
A circle makes equal angles with a chord at both ends. So the tangent at $N$ is the mirror image of $\ell$ in the plane that is perpendicular to $NP$ and halves it. The tangent at $N$ lies in the plane $t = 1$. This is parallel to the plane of the shadows, and so the shadow of $\ell$ is parallel to this tangent (both lie in the plane through $N$ and $\ell$).

Now take two lines $\ell_1$ and $\ell_2$ through $P$. Their angle is the angle of the two tangents at $N$, because one mirror carries both pairs to each other. And this is the angle of the shadows.
:::

Edmond Halley published a proof of this theorem in the 1690s. The one given here needs no formula, and it shows *where* the angle can be seen a second time: in the pole.

| | Calculation | Tangents |
|---|---|---|
| What one gets besides | the factor of size at each place | a picture that one remembers |
| What one must know | a limit | equal angles at a chord |
| In other dimensions | the same formula | the same picture |

## Points with rational coordinates

Which points of the sphere have three rational coordinates? One sees $(0, 0, 1)$ and perhaps $\bigl(\frac13, \frac23, \frac23\bigr)$. One finds all of them at once with the shadow.

:::claim rational | Rational points and rational shadows
A point $P \ne N$ of the sphere has rational coordinates if and only if its shadow $u + iv$ has rational $u$ and $v$. So these points are, with rational $u$ and $v$,

$$\Bigl(\frac{2u}{1 + u^2 + v^2},\ \frac{2v}{1 + u^2 + v^2},\ \frac{u^2 + v^2 - 1}{1 + u^2 + v^2}\Bigr) .$$

In every piece of the sphere, however small, there are infinitely many of them.
+++
Both directions of the map, $u = \frac x{1 - t}$, $v = \frac y{1 - t}$ and the formula above, use only additions, multiplications and divisions. So rational numbers go to rational numbers both ways. A piece of the sphere without its edge has a piece of the plane without its edge as its shadow (leave out $N$ if it is in it), and in this there are infinitely many points with rational coordinates.
:::

In the plane it is the same with a circle: $v = 0$ gives $\bigl(\frac{2u}{1 + u^2}, \frac{u^2 - 1}{1 + u^2}\bigr)$. With $u = \frac pq$ this is $\bigl(\frac{2pq}{p^2 + q^2}, \frac{p^2 - q^2}{p^2 + q^2}\bigr)$, and *so one finds all triangles with a right angle and whole sides, up to a common factor*.

::drills rational

## Always north-east

A ship sails so that its course always makes the same angle $\alpha$ with the direction to the north, with $0^\circ < \alpha < 90^\circ$. What does its way look like, and how long is it from the south pole to the north pole?

:::claim rhumb | A finite way with infinitely many rounds
The shadow of this way is a spiral that crosses all rays from $0$ at the same angle $\alpha$. On the globe of radius $1$ it goes infinitely often around each pole. Its length from pole to pole is $\frac\pi{\cos\alpha}$.
+++
The shadows of the meridians are the rays from $0$. As angles are kept, the shadow of the way crosses every ray at the angle $\alpha$. In polar coordinates $\rho, \theta$ this says $\rho\,\frac{d\theta}{d\rho} = \pm\tan\alpha$, so $\theta = \pm\tan\alpha\log\rho + \text{const}$. If $\rho$ goes from $0$ to $\infty$, then $\log\rho$ goes from $-\infty$ to $\infty$. So near both poles there are infinitely many rounds.

For the length look at the globe. On a small piece of the way with the length $h$ the ship comes nearer to the north pole by $h\cos\alpha$, up to an error that is small compared with $h$. So the latitude grows with the constant speed $\cos\alpha$ along the way. From pole to pole it grows by $\pi$. So the length is $\frac\pi{\cos\alpha}$.
:::

In the plane one sees the infinitely many rounds, and on the globe one sees the finite length. *It is good to have both pictures.*

::drills rhumb

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write from-an-inversion proof | The shadow is an inversion
(a) In space let $J$ be the inversion with the centre $N = (0, 0, 1)$ and the radius $\sqrt2$, that is, $J(P)$ lies on the ray from $N$ through $P$ with $|NP||NJ(P)| = 2$. Show that $J$ carries each point of the unit sphere other than $N$ to its shadow in the plane $t = 0$.

(b) Conclude once more that circles go to circles and lines. You may use that an inversion in space carries spheres and planes to spheres and planes.
+++ hint
(a) The point $S = (0, 0, -1)$ is opposite to $N$. The angle at $P$ in the triangle $NPS$ is a right one.
+++
(a) Let $z$ be the shadow of $P$. If $P = S$, then $z = 0$ and $2 \cdot 1 = 2$. Otherwise the triangles $NPS$ and $N0z$ have the angle at $N$ in common, and right angles at $P$ and at $0$. So they are similar, and $\frac{|NP|}{|NS|} = \frac{|N0|}{|Nz|}$. So $|NP||Nz| = 2 \cdot 1$.

(b) A circle on the sphere is the common part of the sphere and a plane. Its image is the common part of the image of the sphere, which is the plane $t = 0$, and a sphere or a plane. This is a circle or a line.
:::

:::write other-plane proof | Another screen
Somebody puts the screen not at the equator but at the south pole, as the plane $t = -1$.

(a) How does the shadow change?

(b) What is the factor of size at the south pole then?
+++ hint
All rays come from $N$.
+++
(a) All rays from $N$ are cut by two parallel planes, at the distances $1$ and $2$ from $N$. So the new shadow is the old one, stretched by $2$. Angles and circles stay as they are.

(b) The old factor from the sphere to the plane at the height $t$ is $\frac1{1 - t}$, so $\frac12$ at the south pole. Now it is $1$. *So a map of the land around the south pole with this screen has the right size in the middle.*
:::

:::write triples proof | Four squares
Find a point of the sphere with rational coordinates whose denominators, in lowest terms, are all $7$. Then find whole numbers $a, b, c > 0$ with $a^2 + b^2 + c^2 = 7^2$. How does one get such numbers for other sums?
+++ hint
Take $u = \frac pr$ and $v = \frac qr$ with $p^2 + q^2 + r^2 = 7$ or a multiple of $7$.
+++
With $u = \frac pr$ and $v = \frac qr$ the point is $\frac1{p^2 + q^2 + r^2}\bigl(2pr, 2qr, p^2 + q^2 - r^2\bigr)$. No three squares have the sum $7$. But $p = 1$, $q = 2$, $r = 3$ have the sum $14$: the point is $\frac1{14}(6, 12, -4) = \frac17(3, 6, -2)$. So $3^2 + 6^2 + 2^2 = 49$.

In general $(2pr)^2 + (2qr)^2 + (p^2 + q^2 - r^2)^2 = (p^2 + q^2 + r^2)^2$ for all whole $p, q, r$. By the claim all $a, b, c > 0$ whose squares have a square as their sum come in this way, up to a common factor.
:::
