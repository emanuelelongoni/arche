---
id: dev.geo.conics.five.moved-nail
title: How many points fix a conic?
status: draft
commission: the reading "how-many-points-fix-conic" of the inquiry "conics" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.conics.five.moved-nail/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.conics.cone.same-at-both-ends, dev.geo.infinity.height.two-rails, dev.lin.dimension.equal.two-for-one]
---

Drive four nails into a board, at $(4, 0)$, $(-4, 0)$, $(0, 3)$ and $(0, -3)$. Many ellipses pass through all four. Now add a fifth nail at $(3, 1)$, a little inside our old table. One ellipse is left that passes through all five.

Pull out the fifth nail and drive it in at $(1, 2)$. *Which ellipse passes through the five nails now?*

::live geo-conics/own-nails

:::write guess line | Write your guess
Try to imagine an ellipse through $(\pm4, 0)$, $(0, \pm3)$ and $(1, 2)$. What goes wrong? What could pass through the five nails instead? How many points fix an ellipse, and how do you know?
:::

## Counting the wrong things

An ellipse has a centre (two numbers), a direction (one number) and two half axes (two numbers). These are five numbers. One point gives one condition. So five points should fix an ellipse.

This is a good count, but it proves nothing. The nail at $(1, 2)$ shows it: *no* ellipse passes through these five points. And if four nails are on one line, it gets worse, for no ellipse has even three points on one line.

So let us not count ellipses. Let us count equations. An equation of degree two is

$$A x^2 + B xy + C y^2 + D x + E y + F = 0 .$$

It has six coefficients, and a common factor changes nothing. A nail at a given point is *one linear equation* for the six numbers.

:::pause
Why is there always an equation of degree at most two through five given points, not all coefficients zero? And why does this not say that there is only one?
+++
Five homogeneous linear equations for six unknowns always have a solution other than zero. This is [counting dimensions](/read/dev.lin.dimension.equal.two-for-one). But the solutions have the dimension *at least* one. If the five equations depend on each other, there are more.
:::

So at least one curve exists. *When do five points give independent conditions?*

## Three points on a line

:::pause
Let a line contain three points of a curve of degree two. Show that it contains only points of the curve. What happens to the equation if one goes along the line?
+++
Go along the line with $(x, y) = (p + tr, \, q + ts)$. Put this into the equation. One gets a polynomial in $t$ of degree at most two. If it has three zeros, all its coefficients are zero. So the equation holds on the whole line.
:::

And if the whole line belongs to the curve, its equation $\ell$ is a factor of the polynomial, and the other factor $m$ is linear, too. So the curve consists of this line and the line $m = 0$, which may be the same line once more. So for five points of which four are on one line there are many curves: the line, together with *any* line through the fifth point.

It is best to work in the [projective plane](/read/dev.geo.infinity.height.two-rails) from here on, over any field. Then the polynomial is homogeneous in three variables, a product of two linear forms is a pair of lines, and the line at infinity is a line like the others. [Three zeros on a line are still enough][^three] for the line to be a factor.

[^three]: Here one may not count zeros $t$, since a finite field has only a few numbers $t$. But choose coordinates in which the three points are $(1 : 0 : 0)$, $(0 : 1 : 0)$ and $(1 : 1 : 0)$. If a form of degree two is zero at the first two, it has no terms $x^2$ and $y^2$. If it is zero at the third one, too, it has no term $xy$. So $z$ is a factor.

:::atom geo.projective.five-points | Five points and one conic
Let $p_1, \dots, p_5$ be different points of the projective plane over a field, no four of them on one line. Then there is a homogeneous polynomial $Q \ne 0$ of degree two that is zero at all five points, and any two of them are proportional.
:::

Suppose there were two, $Q$ and $Q'$, and neither a multiple of the other. How can this be impossible? *Two are more than two:* all combinations $\lambda Q + \mu Q'$ pass through the five points as well. So one has a free wish.

:::pause
Let no three of the five points be on one line. Spend the wish: choose a point $r$ and a combination $R = \lambda Q + \mu Q'$, not zero, that is zero at $r$, too. Where should $r$ lie so that a contradiction comes out?
+++
On the line through $p_1$ and $p_2$, but at neither of these two points. Then $R$ has three different zeros on this line, so the line is a factor: $R = \ell m$. The points $p_3, p_4, p_5$ are not on it, so all three are on the line $m = 0$. But no three points are on one line.
:::

[^family]: ![family]
  Conics through the same four nails: two ellipses, a hyperbola, and two pairs of lines.

Let $Q$ and $Q'$ not be proportional. All conics $\lambda Q + \mu Q' = 0$, where $\lambda$ and $\mu$ are not both zero, are together called a *pencil* of conics. A conic that breaks into two lines is called *degenerate*.

If three of the points are on one line $\ell$, no wish is needed. Then each $Q$ is $\ell m$, and $m$ must pass through the two other points. So there is only one $m$, up to a factor.

## The four nails

Now the board again. No three of the four nails are on one line. So by the theorem there is exactly one conic for each new place of the fifth nail, as long as it is not the place of one of the four. [All conics through the four nails][^family] form a family with one free number.

:::pause
The ellipse $\frac{x^2}{16} + \frac{y^2}9 = 1$ and the pair of axes $xy = 0$ pass through the four nails. Which other conics do? Find the one through $(3, 1)$ and the one through $(1, 2)$.
+++
Four conditions on six coefficients leave a space of dimension two (one can check that they are independent, or use the theorem). So all others are
$$\frac{x^2}{16} + \frac{y^2}9 + \lambda xy = 1 .$$
At $(3, 1)$: $\frac9{16} + \frac19 + 3\lambda = 1$, so $\lambda = \frac{47}{432} \approx 0.109$. At $(1, 2)$: $\frac1{16} + \frac49 + 2\lambda = 1$, so $\lambda = \frac{71}{288} \approx 0.247$.
:::

The part of degree two is $\frac{x^2}{16} + \lambda xy + \frac{y^2}9$. It is positive for all $(x, y) \ne (0, 0)$ exactly if $\lambda^2 < 4 \cdot \frac1{16} \cdot \frac19 = \frac1{36}$. So [the border is at $|\lambda| = \frac16$](/atom/geo.table.eg-nails). There the curve is $\left(\frac x4 \pm \frac y3\right)^2 = 1$, two parallel lines. The first nail gives an ellipse and the second one a hyperbola.

*The answer to the riddle is a hyperbola.* Its two branches share the five nails between them.

## At most four

:::pause
Two conics have no common line. In how many points can they meet at most? Use the theorem.
+++
Suppose that they have five common points. If four of these are on one line, the line belongs to both conics, by the argument with three zeros. So no four are on one line, and the theorem says that the two equations are proportional. Then the two conics are equal, and we do not call this two conics. So they meet in at most four points.
:::

This is a strong tool. *To show that a curve is no conic, show that it shares five points, no four of them on one line, with a conic and is not equal to it.* Here is a case where the eye is wrong.

Walk around an elliptic table, always at the distance $1$ from its edge. [Your way][^walk] looks like an ellipse, a little larger than the table. Is it one?

[^walk]: ![walk]
  The points outside the inner ellipse at the distance $1$ from its edge, with eight of them marked. The dashed curve is the ellipse with the same length and the same width.

:::pause
Take the table $\frac{x^2}4 + y^2 = 1$. The way passes through $(\pm3, 0)$ and $(0, \pm2)$. It also passes through four points $(\pm\xi, \pm\eta)$ with $\xi = \frac4{\sqrt5} + \frac1{\sqrt2} \approx 2.496$ and $\eta = \frac1{\sqrt5} + \frac1{\sqrt2} \approx 1.154$. Is there a conic through these eight points?
+++
The points $(\pm3, 0)$, $(0, \pm2)$ leave only $\frac{x^2}9 + \frac{y^2}4 + \lambda xy = 1$ and $xy = 0$. The points $(\xi, \eta)$ and $(\xi, -\eta)$ force $\lambda = 0$. But $\frac{\xi^2}9 + \frac{\eta^2}4 \approx 0.692 + 0.333 = 1.025$. This is not $1$. So no conic contains the eight points.
:::

So the way around an ellipse that is no circle [need not be an ellipse](/atom/geo.conics.false-parallel). In this example, go from the centre through $(\xi, \eta)$. The way is farther out there than the ellipse with the same length and width, by the factor $\sqrt{\frac{\xi^2}9 + \frac{\eta^2}4} \approx 1.0126$. This is about one part in eighty.

::drills nails

## One point finds all others

Five points, no four on one line, fix the conic. How does one find its other points? Stand on one of its points and look around. *If the conic is no pair of lines, each line through this point, except the tangent, meets it in just one other point,* perhaps at infinity. For an equation of degree two with one known zero becomes an equation of degree one for the other.

Take our table and the point $(-4, 0)$. The lines through it are $y = t(x + 4)$ and the vertical one.

:::pause
Find the second point on [the line][^sweep] with the slope $t$. For which $t$ is it rational?
+++
$\frac{x^2 - 16}{16} + \frac{t^2(x + 4)^2}9 = 0$. Divide by $x + 4$: $\frac{x - 4}{16} + \frac{t^2(x + 4)}9 = 0$. So
$$x = \frac{36 - 64t^2}{9 + 16t^2}, \qquad y = \frac{72t}{9 + 16t^2} .$$
If $t$ is rational, so are $x$ and $y$. Conversely $t = \frac y{x + 4}$ is rational if $x$ and $y$ are.
:::

[^sweep]: ![sweep]
  Lines from $(-4, 0)$ with the slopes $\frac14, \frac12, \frac34, 1, \frac32$. Each finds a rational point.

For $t = \frac14$ one gets $(3.2, \, 1.8)$, the corner of [the rectangle with the way of length 20](/read/dev.geo.conics.box.always-twenty). So this table has infinitely many rational points on its edge, and we have a list of all of them. Only $(-4, 0)$ itself is missing. It belongs to the vertical line, which touches the ellipse there.

:::atom geo.projective.conic-parametrised | A conic with a point is a line
Let $Q$ be homogeneous of degree two over a field $K$ and not a product of two linear forms over $K$. Let $p$ be a point with $Q(p) = 0$ at which not all partial derivatives of $Q$ are zero. Then the lines through $p$, each with its second common point with the conic, give a bijection from the projective line over $K$ to the conic, by polynomials of degree two. The tangent at $p$ gives $p$ itself.
:::

This holds for every field. Modulo a prime $q$ the projective line has $q + 1$ points, so each such conic has exactly $q + 1$ points, without any counting.

*But one point must be given.* The circle $x^2 + y^2 = 3$ has [no rational point at all][^none], although it has a nice equation. Whether there is a first one is [another question](/read/dev.nt.quadratic.formulas.every-second-number).

[^none]: A rational point would give integers with $X^2 + Y^2 = 3Z^2$, not all zero and without a common factor. A square leaves the remainder $0$ or $1$ modulo $3$. So $X$ and $Y$ are divisible by $3$. Then $3Z^2$ is divisible by $9$, so $Z$ is divisible by $3$, too. This is a contradiction.

::drills lines-through-a-point

:::write whole-proof proof | One conic only, from memory
Let five different points of the projective plane be given, no four on one line. Show without looking back that two homogeneous polynomials of degree two that are zero at all five points, both not zero, are proportional. You may use: if such a polynomial has three zeros on a line, the linear form of the line divides it.
+++ hint
Treat the case that three of the points are on one line first.
+++ hint
Otherwise combine the two polynomials so that the combination has a further zero.
+++
*Three points on a line $\ell = 0$.* Then each of the two polynomials is $\ell m$ with a linear form $m$. The two other points are not on the line, as no four are. So $m$ is zero at both, and there is only one line through two points. So $m$ is fixed up to a factor.

*No three points on one line.* Suppose $Q$ and $Q'$ are not proportional. Let $\ell = 0$ be the line through $p_1$ and $p_2$, and let $r$ be a third point on it. There are $\lambda, \mu$, not both zero, with $\lambda Q(r) + \mu Q'(r) = 0$. Then $R = \lambda Q + \mu Q'$ is not zero as a polynomial. It is zero at $p_1$, $p_2$, $r$, so $R = \ell m$. The points $p_3, p_4, p_5$ are not on the line $\ell = 0$. So $m$ is zero at all three, and they are on one line. This is a contradiction.
:::

:::recall guess
A hyperbola passes through the five nails, and its two branches share them. Five points fix a conic if no four of them are on one line. They do not fix an ellipse, because it need not be one. This was your guess about the fifth nail:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Count the coefficients and not the shapes. Homogeneous linear equations always have a solution other than zero, if there are fewer equations than unknowns.
- That there is only one solution up to a factor needs a proof. If there were two that are not proportional, one could combine them and would have a free wish: one more zero, and still not the zero polynomial. If no three of the points are on one line, spend it on a third point of the line through two of them.
- Two conics without a common line have at most four common points. If a curve shares five points with a conic, no four of them on one line, it can be no other conic. One point in which the two differ then shows that it is none at all.
- If one smooth point of a conic is known, and the conic is no pair of lines, the lines through this point find all others.
:::

## Problems

::problem x.geo.projective.pencil

::problem x.geo.table.rational

:::write circles-are-conics proof | Why three points are enough for a circle
In the projective plane over the complex numbers let $I = (1 : i : 0)$ and $J = (1 : -i : 0)$. A circle $(x - a)^2 + (y - b)^2 = r^2$ with real $a, b$ and $r > 0$ belongs to the form $(x - az)^2 + (y - bz)^2 - r^2z^2$.

(a) Show that every circle passes through $I$ and $J$.

(b) Let three real points $(x_i, y_i)$ be given, not on one line. Show with the theorem on five points that exactly one circle passes through them.

(c) Two conics can have four common points. Why do two different circles have at most two in the real plane?
+++ hint
(b) Which coefficients of a form $Ax^2 + Bxy + Cy^2 + \dots$ matter at $I$ and $J$?
+++ hint
(b) Why are no four of the five points on one line? And why can the coefficients be chosen real?
+++
(a) At $z = 0$ the form is $x^2 + y^2$, and $1 + i^2 = 1 + (-i)^2 = 0$.

(b) *No four of the five points are on one line.* Four of them contain at least two of the real points. The line through two real points has a real equation, and its only point with $z = 0$ is real. So it contains neither $I$ nor $J$. Then it would have to contain four real points, and there are only three.

So there is exactly one form $Q$ up to a factor that is zero at the five points. Choose a coefficient of $Q$ that is not zero and divide by it. Now it is $1$. If one replaces the coefficients by their conjugates, one gets a form that is zero at the conjugate points. These are the same five points, since $I$ and $J$ change places. So this form is $cQ$ with a number $c$. The chosen coefficient is $1$ in both forms, so $c = 1$, and all coefficients are real.

Let the part without $z$ be $Ax^2 + Bxy + Cy^2$. At $I$ and $J$ this is $A - C \pm iB = 0$. So $B = 0$ and $A = C$. If $A = 0$, then $Q = z\cdot(\text{a linear form})$, and the three real points would be on one line. So we may take $A = C = 1$. Then the equation is $(x - a)^2 + (y - b)^2 = \varrho$ with real numbers $a, b, \varrho$. It has three different real solutions, so $\varrho > 0$. This is a circle. Conversely each circle through the three points gives a form with these five zeros. So there is only one.

(c) The forms of two different circles are not proportional, and they have $I$ and $J$ in common. If there were three common real points, these would not be on one line, since a line meets a circle at most twice. By (b) the circles would be equal.

*Any two circles have the same two points $I$ and $J$ in common, and nobody sees them. So at most two others are left.*
:::
