---
id: ana.flux.region
status: draft
reading:
  - id: dev.ana.flux.region.wheel-that-knows
    says: From small rectangles to any shore, and how an instrument measures an area without going in.
says: |-
  Let $\gamma$ be a closed way in the plane that consists of finitely many smooth pieces and does not cross itself. Let $D$ be its inside, and let $D$ lie on the left of the way. If $P$ and $Q$ are smooth on an open set that contains $D$ and the way, then
  $$\int_\gamma P\,dx + Q\,dy = \int_D\left(\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}\right)dx\,dy .$$
  A way may also cross itself if the field is smooth on the whole plane. Then each place counts as often as the way [winds round it](/atom/ana.forms.winding).
needs: 'The [work of a field along a way](/atom/ana.flux.work), $\int P\,dx + Q\,dy = \int\bigl(P\,x''(t) + Q\,y''(t)\bigr)\,dt$. The function $\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}$ is called the *curl* of the field $(P, Q)$.'
techniques:
  - name: Close the way
    says: 'The work along a complicated way is wanted, and the curl is simple. Add an easy way back, for instance along the axis. Calculate the integral over the region, and subtract the work on the way back.'
  - name: Measure an area from outside
    says: 'Take a field with the curl $1$: $(0, x)$, $(-y, 0)$ or $\frac12(-y, x)$. Then an area is a work round the border.'
  - name: Go round the bad point
    says: 'The field is not smooth at one point inside. Cut out a small disc around it. The work on the border is then the work on the small circle plus the curl in between.'
neighbours:
  stronger:
    items:
      - atom: ana.forms.stokes
        name: Forms on cubes of any dimension
        says: 'The same theorem for each dimension. The derivative of a form inside is the form on the border.'
      - atom: geo.manifolds.stokes
        name: Curved spaces with a border
        says: 'The inside may be a curved surface, or a space of any dimension.'
  weaker:
    items:
      - atom: ana.forms.green
        name: A disc
        says: 'The border is one circle, run through once.'
      - atom: x.ana.forms.polygon
        name: The area of a polygon
        says: 'With $\frac12(-y, x)$ each side gives $\frac12(x_iy_{i+1} - x_{i+1}y_i)$.'
  elsewhere:
    items:
      - atom: ana.forms.divergence
        name: Flux through a sphere
        how: the same one dimension higher
        says: 'What flows out through the surface is the sum of the sources inside.'
      - atom: ana.flux.eg-planimeter
        name: The planimeter
        how: an instrument that uses it
        says: 'A wheel adds up the work of a field with the curl $1$, up to terms that vanish on a closed way if the pole lies outside.'
      - name: The fundamental theorem
        how: the same on a line
        says: 'The sum of the slope between $a$ and $b$ is the difference of the values at the border, $f(b) - f(a)$.'
  confused:
    items:
      - name: The curl is zero where the way runs, so the work is zero
        says: 'The curl must be $0$ in all of the inside. The whirl $\frac1{x^2 + y^2}(-y, x)$ has the work $2\pi$ on the unit circle.'
      - name: A field with straight arrows has no curl
        says: 'The field $(y, 0)$ has the curl $-1$. Its arrows are parallel, and they have different lengths.'
---

## A paddle wheel in the stream

:::note
![cancel]
*Neighbours.* The side in the middle is walked in both directions. Only the outer border is left.
:::

Put a small paddle wheel into a river, with its axis upright. In the middle of the river it drifts along and hardly turns. Near the bank the water is slower on one side of it than on the other, and it turns.

How strongly the river turns the wheel is the work of the current round the wheel, divided by its area, if the wheel is small. This is the curl. Now fill a part of the river with many small wheels, one beside the other. Where two of them touch, the one is pushed forwards and the other one backwards by the same water. So inside everything cancels. What is left is the work of the current round the edge of the whole part.

| Field | curl | the work round $D$ is |
| --- | --- | --- |
| the slope of a hill, $\operatorname{grad}f$ | $0$ | $0$ |
| a stream along a bank, $(y, 0)$ | $-1$ | minus the area |
| a turning disc, $(-y, x)$ | $2$ | twice the area |
| $(-y, x^2)$ | $2x + 1$ | the area times $2\overline x + 1$, where $\overline x$ is the mean of $x$ on $D$ |

::drills first

## Why it is true, line by line

For a rectangle it is the fundamental theorem on each line. For a border of any shape this proof writes the field as a sum of whirls $V_\zeta$ around the points $\zeta$ of the plane. The whirl around $\zeta$ turns around this point with the strength $\frac1{2\pi r}$ at the distance $r$.

::bench ana.flux.region

## A way that is not closed

:::pause
Calculate the work of $(e^x - y,\ x + \cos y)$ on the upper half of the unit circle from $(1, 0)$ to $(-1, 0)$.
+++
Close the way with the segment from $(-1, 0)$ to $(1, 0)$. The half disc lies on the left. The curl is $1 - (-1) = 2$, so the work on the closed way is $\pi$. On the segment $y = 0$ and $dy = 0$, so the work there is $\int_{-1}^1e^x\,dx = e - \frac1e$. So the work on the half circle is $\pi - e + \frac1e$.
:::

::drills use

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write centroid proof | The middle of a region
Let $D$ be the inside of a way $\gamma$ as in the theorem, with the area $A$. Its centre of mass is the point whose coordinates are the means of $x$ and of $y$ on $D$. Write both as integrals along $\gamma$. Then find the centre of mass of the half disc $x^2 + y^2 < 1$, $y > 0$.
+++ hint
Which field has the curl $x$?
+++
The fields $\left(0, \frac12x^2\right)$ and $\left(-\frac12y^2, 0\right)$ have the curls $x$ and $y$. So
$$\overline x = \frac1{2A}\int_\gamma x^2\,dy , \qquad \overline y = -\frac1{2A}\int_\gamma y^2\,dx .$$
For the half disc $A = \frac\pi2$, and $\overline x = 0$ by symmetry. On the segment $y = 0$. On the half circle $y = \sin t$ and $dx = -\sin t\,dt$ for $0 \le t \le \pi$. So $\overline y = \frac1\pi\int_0^\pi\sin^3t\,dt = \frac4{3\pi}$.
:::

:::write mean proof | The mean on circles
Let $u$ be a smooth function on the plane with $\frac{\partial^2u}{\partial x^2} + \frac{\partial^2u}{\partial y^2} = 0$. Let $m(r)$ be the mean of $u$ on the circle with the radius $r$ around the origin. Show that $m(r) = u(0, 0)$ for each $r > 0$.
+++ hint
Differentiate $m(r) = \frac1{2\pi}\int_0^{2\pi}u(r\cos t, r\sin t)\,dt$. Which field has this work on the circle?
+++
We have
$$\begin{aligned}m'(r) &= \frac1{2\pi}\int_0^{2\pi}\left(\frac{\partial u}{\partial x}\cos t + \frac{\partial u}{\partial y}\sin t\right)dt \\[2pt] &= \frac1{2\pi r}\int_\gamma-\frac{\partial u}{\partial y}\,dx + \frac{\partial u}{\partial x}\,dy ,\end{aligned}$$
because $dx = -r\sin t\,dt$ and $dy = r\cos t\,dt$ on the circle. The curl of this field is $\frac{\partial^2u}{\partial x^2} + \frac{\partial^2u}{\partial y^2} = 0$. So $m'(r) = 0$, and $m$ is constant. For $r \to 0$ it tends to $u(0, 0)$, since $u$ is continuous.
:::
