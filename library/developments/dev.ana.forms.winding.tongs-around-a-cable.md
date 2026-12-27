---
id: dev.ana.forms.winding.tongs-around-a-cable
title: What can integrals of differential forms detect?
status: draft
commission: the reading "what-can-integrals-differential-forms" of the inquiry "cohomology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.ana.forms.winding.tongs-around-a-cable/checks/
mathematics: dev.ana.forms.winding.tongs-around-a-cable/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

An electrician wants to know the current in a cable, but may not cut it. So she closes a pair of tongs around the cable, and on a display she reads the number. The tongs [add up the magnetic field][^tongs] along their jaws, all the way round.

[^tongs]: ![tongs]
  The jaws form a closed curve. What counts is the part of the field that points along the curve.

The jaws are not round, and the cable hangs somewhere inside, not in the middle. Close to the cable the field is strong, and far away it is weak. If one moves the tongs, each single contribution changes. The sum does not.

:::write guess line
Why is the sum always the same? And what would she read if the cable ran just outside the jaws?
:::

## Only the angle counts

Physics gives us the field of a long straight wire. Look at it from above, with the wire at the point $0$. At the distance $r$ the field points along the circle around the wire, and its strength is $\frac{I}{2 \pi r}$, in suitable units, where $I$ is the current.

On a circle around the wire the calculation is short. The strength is the same everywhere, and the length is $2 \pi r$. The product is $I$, and the radius has cancelled.

Now take any curve around the wire. [Divide a small step][^step] into a part away from the wire and a part around it. The first part is at right angles to the field and contributes nothing. If one sees the second part from the wire under the angle $\varphi$, measured in full turns, its length is $2 \pi r \varphi$. So it contributes
$$\frac{I}{2 \pi r} \cdot 2 \pi r \varphi = I \varphi.$$
*What the tongs add up is the angle.* A long way far from the wire and a short way close to it count the same, if one sees them from the wire under the same angle. When the curve closes, the angle has made a whole number of turns. If the curve goes around the wire once, the sum is $I$. If the wire is outside, the angle goes forward and back again, and the sum is $0$.

[^step]: ![step]
  Two steps that are seen from the wire under the same angle contribute the same.

So it can be calculated for one wire. But we have used that we know the field exactly. Is there a reason that also holds for fields that one does not know?

## A small square

What is added up along a curve is an expression of the form
$$\omega = P \, dx + Q \, dy$$
with smooth functions $P$ and $Q$ on an open part $U$ of the plane. It is called a *form of degree one*. To a step $(dx, dy)$ at the point $(x, y)$ it gives a number, and [along a curve][^integral] one integrates these numbers. For the wire with the current $1$ it is
$$\alpha = \frac{x \, dy - y \, dx}{2 \pi (x^2 + y^2)}.$$

[^integral]: For $\gamma(t) = (x(t), y(t))$ with $0 \le t \le 1$ let $\int_\gamma \omega = \int_0^1 \bigl(P \, x'(t) + Q \, y'(t) \bigr) \, dt$, with $P$ and $Q$ at the point $\gamma(t)$. If one runs through the curve at another speed, the integral stays the same, and in the opposite direction it changes its sign.

A form is a table for a net without gaps. Each small step has a number. For a [table on the roads of a net][^table] we have asked whether it disagrees around a field. The smallest field here is a square with the sides $h$, parallel to the axes. Below, one goes to the right and collects about $P \, h$. Above, one comes back, a little higher, where $P$ is larger by $\frac{\partial P}{\partial y} h$. So the two horizontal sides give $- \frac{\partial P}{\partial y} h^2$ together, and the vertical ones give $\frac{\partial Q}{\partial x} h^2$ in the same way.

[^table]: *Recall.* If the numbers on the roads have the sum $0$ around each field, the sum along a round trip depends only on its class. [What can one measure on a round trip?](/read/dev.top.cohomology.universal.a-day-ahead)

So the disagreement of $\omega$ is the function $\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}$. More exactly, for a rectangle $R$ in $U$ with the border $\partial R$, against the clock,
$$\int_{\partial R} \omega = \iint_R \Bigl( \frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y} \Bigr) dx \, dy.$$
To see this, integrate $\frac{\partial Q}{\partial x}$ first in the direction of $x$ and $\frac{\partial P}{\partial y}$ first in the direction of $y$. What remains are the values on the four sides. This is [Stokes' theorem][^stokes] in the smallest case. A form with $\frac{\partial Q}{\partial x} = \frac{\partial P}{\partial y}$ is called *closed*.

[^stokes]: [The theorem](/atom/ana.forms.stokes) holds in every dimension, and for the image of a square under a smooth map $\Gamma$ as well. There one carries the form back to the square, by inserting the coordinates of $\Gamma$ for $x$ and $y$. If a form is closed, so is the one that is carried back.

:::pause
Is the form of the wire closed? If you do not want to calculate, use the angle.
+++
Yes. Near each point of $U$ the angle $\theta$, in full turns, is a smooth function, and there $\alpha = \frac{\partial \theta}{\partial x} dx + \frac{\partial \theta}{\partial y} dy$. For such a form the condition says that [it does not matter][^mixed] in which direction one differentiates $\theta$ first.
:::

[^mixed]: *Recall.* If the second derivatives are continuous, $\frac{\partial}{\partial x} \frac{\partial \theta}{\partial y} = \frac{\partial}{\partial y} \frac{\partial \theta}{\partial x}$. [Does it matter in which direction one differentiates first?](/read/dev.ana.linearise.symmetric.four-corners)

## Move the tongs

Let the closed curve $\gamma_0$ move, through closed curves $\gamma_s$, until it is $\gamma_1$. Record this in [a square][^film]. Upwards let the parameter $t$ of the curve grow, and to the right the time $s$ of the movement. The point $(s, t)$ is sent to $\gamma_s(t)$. On the left side one sees $\gamma_0$, on the right side $\gamma_1$. The lower and the upper side are both the way of the point where the curve begins and ends.

[^film]: ![film]
  The movement as a square. The lower and the upper side are the same way.

Now go around the square. For a closed form the sum is $0$. The lower and the upper side are passed in opposite directions, so they cancel. What remains is the right side minus the left side.

:::atom ana.forms.homotopy | A closed form does not notice the movement
Let $U$ be open in $\mathbb{R}^n$ and $\omega$ a closed form of degree one on $U$. Let the loops $\gamma_s$ in $U$ depend smoothly on $s$ and $t$ together. Then $\int_{\gamma_0} \omega = \int_{\gamma_1} \omega$.
:::

That is why the display does not change. Nothing was needed but the condition on the small squares, and that *on its way the curve never leaves the region in which the condition holds*. At the wire the form is not defined. If the jaws are pulled across the wire, the number jumps.

::live ana-forms/two-wires

::drills around

## Is there a height?

The simplest closed forms are derivatives. For a smooth function $f$ let $df = \frac{\partial f}{\partial x} dx + \frac{\partial f}{\partial y} dy$. Then the integral of $df$ along a curve is the difference of the values of $f$ at its ends, and along a closed curve it is $0$. These are the tables that come from clocks. A form $\omega = df$ is called *exact*.

Is every closed form exact? Try to find $f$ as for a net. Choose a point $0$ and let $f(p)$ be the integral of $\omega$ along [the straight way][^star] from $0$ to $p$.

[^star]: ![star]
  A region that contains with each point the straight way to $0$. The sum around the triangle is zero.

:::atom ana.forms.poincare | Poincaré's lemma in degree one
Let the open set $U$ in $\mathbb{R}^n$ contain with each point $p$ the whole segment from $0$ to $p$. Then every closed form of degree one on $U$ is of the form $df$.
:::

*Why?* Take two points $p$ and $q$ whose segment lies in $U$, together with the triangle $0, p, q$. The triangle is the image of a square, one side of which is pressed into the point $0$. So the sum around it is $0$, and $f(q) - f(p)$ is the integral of $\omega$ along the segment from $p$ to $q$. If $q$ approaches $p$ parallel to an axis, one gets the derivatives of $f$, and they are the coefficients of $\omega$.

So *closed means that near each point there is a function*, for a small ball around each point has the property of the lemma. Whether there is one function for the whole region is another question. For the wire there is none.

:::atom ana.forms.false-exact | False: every closed form is a derivative
The form $\alpha$ is closed on the plane without $0$, and its integral along the unit circle is $1$. If it were $df$, the integral would be $0$.
:::

The angle is a function near each point, and going around the wire it comes back larger by $1$. It is [Fogg's watch][^fogg].

[^fogg]: Whoever travels around the world to the east and always sets his watch by the sun is a day ahead at the end, though each step was right.

## How many are there?

There are closed forms on the plane without $0$ that are not derivatives. How many? If $\omega$ is one, add any $df$, and you have another one. So we ask for the closed forms *modulo* the derivatives.

:::atom ana.forms.winding | One number is left
Let $U$ be the plane without $0$.

- For every loop $\gamma$ in $U$ that consists of finitely many smooth pieces, $\int_\gamma \alpha$ is the number of its turns around $0$.
- For every closed form $\omega$ of degree one on $U$ there are exactly one real number $c$ and a smooth function $f$ on $U$ with $\omega = c \, \alpha + df$. Here $c$ is the integral of $\omega$ along the unit circle, against the clock.
:::

*Why is nothing else left?* Subtract $c \, \alpha$. The rest $\eta$ is closed, and its integral along the unit circle is $0$. We look for its height function. The region has a hole, so the lemma does not apply. But one can [unroll the region][^unroll], with the logarithm $\varrho$ of the distance and the angle $\theta$ as coordinates. These two fill a whole plane, and there the lemma gives a function $g(\varrho, \theta)$. Is it a function on $U$? Only if it does not change when $\theta$ grows by $1$. The difference $g(\varrho, \theta + 1) - g(\varrho, \theta)$ has the derivative $0$, since $\eta$ is the same on each round. So it is a constant. For $\varrho = 0$ it is the integral of $\eta$ along the unit circle, and this is $0$. $\blacksquare$

[^unroll]: ![unroll]
  The plane without a point, unrolled. Each vertical strip of width 1 is one round.

So if you know one number, you know a closed form on this region up to a derivative. *And if other currents outside bend the magnetic field near the wire, the tongs still find the one number that does not depend on a height.* For this the field must be closed wherever no current flows, and that is what the law of Ampère says about a steady field in empty space.

::drills exact

## The same dictionary

We have met all this before, on nets.

| On a net | On a smooth region |
|---|---|
| a table on the roads | a form of degree one |
| the sum around a field | $\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}$ |
| clocks at the towns | a function |
| no disagreement | closed |
| from clocks | exact |

It goes on in higher dimensions. A form of degree $k$ gives a number to each small parallelepiped with $k$ sides, and there is [a derivative][^forms] $d$ with $d d = 0$. On a manifold one can calculate with forms as well, since the calculation does not depend on the coordinates. The closed forms of degree $k$ modulo the exact ones are the *de Rham cohomology*. And the entries of the two columns are not only similar.

[^forms]: One writes $dx \, dy$ with a sign, $dx \wedge dy = - dy \wedge dx$, and $d(P \, dx + Q \, dy) = \bigl(\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}\bigr) \, dx \wedge dy$. [The definition in general](/atom/ana.forms.form)

:::atom geo.manifolds.de-rham | De Rham's theorem
Let $M$ be a compact manifold. The integral of a closed form of degree $k$ over a smooth cycle of dimension $k$ depends only on the class of the cycle and on the class of the form. This makes the closed forms modulo the exact ones the dual space of $H_k(M; \mathbb{R})$.

So a closed form is exact if and only if all its integrals over smooth cycles are $0$, and on a basis of $H_k(M; \mathbb{R})$ the integrals can be prescribed.
:::

*Why is this true?* On a ball both sides are zero in all positive degrees, by Poincaré's lemma on the one side and since a ball can be shrunk to a point on the other. If the manifold is covered by two open sets, then on both sides there is a [long exact sequence][^mv] that computes the whole from the two parts and what they have in common. The integral connects the two sequences. If it is an isomorphism for the parts and for what they have in common, it is one for the whole. So one builds the manifold from finitely many balls whose common parts are balls again. That a compact manifold has [such a cover][^good] is a fact of its own.

[^mv]: *Recall.* Cut a cycle into two parts and look at the border of one of them. [Can one count the holes of a whole from two halves?](/read/dev.top.simplicial.mayer-vietoris.two-tubes)

[^good]: It is used without a proof. One takes small balls that are convex for the shortest curves of a metric.

:::pause
Let $T$ be the plane modulo whole-number steps in both directions, a torus. Is $dx$ a form on it? Is it closed, and is it exact?
+++
The function $x$ is not defined on $T$, since it changes by $1$ when one goes around. But its derivative $dx$ does not notice this. So $dx$ is a form on $T$, and it is closed.

It is not exact. The loop $t \mapsto (t, 0)$ is closed on $T$, and the integral of $dx$ along it is $1$. The notation is misleading here. *On the torus* $dx$ *is not the derivative of a function.*
:::

Together with $dy$ these are two classes, and there are no more, because $H_1$ of the torus has the dimension two. So each closed form on the torus is $a \, dx + b \, dy + df$ with two numbers $a$ and $b$. These numbers are its integrals along the two basic ways around.

What integrals cannot see are the ways that become a border when they are made twice. A number whose double is zero is zero itself. *Integrals of forms detect exactly the holes that real numbers can count.*

:::recall guess
The sum around a small square is zero wherever there is no wire. So the sum along a loop does not change while one moves it, as long as it does not cross the wire. If the cable runs outside, the loop can be shrunk to a point, and the display shows zero.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The integral of a closed form along a loop does not change if one moves the loop inside the region. The proof is a square with two sides that cancel.
- Closed means that near each point the form is the derivative of a function. If the region contains with each point the straight way to a fixed point, there is one function for all.
- On the plane without a point the closed forms modulo derivatives are given by one number, the integral around the point.
- On a compact manifold the closed forms modulo the exact ones are the dual space of the homology with real coefficients.
:::

:::write whole-proof proof | One number is left
Let $\omega$ be a closed form of degree one on the plane without $0$, and let its integral along the unit circle be $0$. Prove that $\omega = df$ for a smooth function $f$. You may use Poincaré's lemma for the whole plane.
+++ hint
Use the map $\Phi(\varrho, \theta) = e^{\varrho} (\cos 2 \pi \theta, \sin 2 \pi \theta)$ and carry $\omega$ back to the plane of $\varrho$ and $\theta$.
+++ hint
The function that you find there should have the same value at $(\varrho, \theta)$ and at $(\varrho, \theta + 1)$.
+++
Insert $x = e^\varrho \cos 2 \pi \theta$ and $y = e^\varrho \sin 2 \pi \theta$ into $\omega$. The result $\Phi^* \omega$ is a closed form on the plane $\mathbb{R}^2$. By Poincaré's lemma $\Phi^* \omega = dg$ for a smooth function $g(\varrho, \theta)$.

Let $h(\varrho, \theta) = g(\varrho, \theta + 1) - g(\varrho, \theta)$. Since $\Phi(\varrho, \theta + 1) = \Phi(\varrho, \theta)$, the form $\Phi^* \omega$ is the same at both places, and so $dh = 0$. The plane is connected, so $h$ is a constant. We calculate it for $\varrho = \theta = 0$. The way from $(0, 0)$ to $(0, 1)$ is sent by $\Phi$ to the unit circle. So $h = g(0, 1) - g(0, 0) = \int \omega$ along the unit circle, and this is $0$.

Hence $g(\varrho, \theta)$ depends only on the point $\Phi(\varrho, \theta)$, since two pairs with the same image differ by a whole number in $\theta$. So there is a function $f$ on the plane without $0$ with $g = f \circ \Phi$. Near each point $\Phi$ has a smooth inverse map. So $f$ is smooth, and $df = \omega$.
:::

## Problems

::problem x.ana.forms.polygon

::problem x.ana.forms.point-charge
