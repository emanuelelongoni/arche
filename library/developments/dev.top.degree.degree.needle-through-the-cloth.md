---
id: dev.top.degree.degree.needle-through-the-cloth
title: How often is a point covered?
status: draft
commission: the reading "how-often-map-cover-sphere" of the inquiry "degree" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.degree.degree.needle-through-the-cloth/checks/
mathematics: dev.top.degree.degree.needle-through-the-cloth/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

An elastic tablecloth is fixed to the rim of a round table, all the way round. In the middle it lies in folds, as the last guest has left it. Now push a needle straight down through the cloth into the table.

:::write guess line
Through how many layers does the needle go? Can it be none? Can it be two?
:::

The cloth may be crumpled in any way, and may even hang over the rim here and there. All one knows is that it is in one piece and where its rim is.

## From the side

Cut the scene open along a straight line and look at it [from the side][^side]. Now the cloth is a strip. A point $x$ of the strip lies above a point $f(x)$ of the table, for $a \le x \le b$, and its ends are fixed, $f(a) = a$ and $f(b) = b$. The needle stands at $p$, between $a$ and $b$. The layers are the solutions of the equation $f(x) = p$.

[^side]: ![side]
  A strip with two folds. The needle goes through three layers, and in the middle one the cloth runs back.

We assume that $f$ is differentiable and that the slope is not zero at any of these solutions. Then the strip crosses the needle there. Give a layer the sign $+1$ if the strip runs to the right there, and $-1$ if it runs back. Follow the strip from its left end. You begin on the left of the needle. So the first crossing is to the right, the next one back, then again to the right, and so on. At the end you are on the right.

So there is always one more crossing to the right than back. *The number of layers can be any odd number, but the sum of the signs is* $1$.

:::pause
What is the sum of the signs if both ends of the strip lie on the left of the needle? And if the left end is on the right of the needle and the right end on the left?
+++
In the first case one comes back as often as one goes, and the sum is $0$. The needle may miss the strip, or go through $2$ layers, or $4$. In the second case the sum is $-1$.

In each case the sum depends only on the position of the two ends.
:::

The intermediate value theorem says that a value between $f(a)$ and $f(b)$ is taken. This is a sharper version. It counts how often.

::live top-degree/own-cloth

## In the plane

Now the whole cloth. Let $\Omega$ be the inside of the disc and $f$ a smooth map from the closed disc to the plane. The needle stands at a point $p$. A layer is a point $x$ with $f(x) = p$. When does it count as plus and when as minus?

A small piece of cloth around $x$ is moved by $f$ almost as by [its derivative][^derivative] $Df(x)$, a linear map. If its determinant is positive, the upper side of the cloth is up. If it is negative, the piece lies [turned over][^over], like a right hand that has become a left one. So let the sign of a layer be the sign of $\det Df(x)$. We must assume that it is not $0$, and that no point of the rim lies at $p$.

[^derivative]: *Recall.* $f(x + h) = f(x) + Df(x) h$ up to an error that is small in comparison with $h$. [What takes the place of the slope?](/read/dev.ana.linearise.derivative.step-that-vanished)

[^over]: ![over]
  At a fold two layers begin, one the right way up and one turned over.

Move the needle. As long as no layer has the determinant $0$, each layer just moves along. At a fold something happens. In the simplest case the cloth lies there as in $f(x, y) = (x^2, y)$. For $p = (\varepsilon, 0)$ with $\varepsilon > 0$ there are the two layers $x = \pm \sqrt{\varepsilon}$. The determinant is $2x$, so one counts as plus and the other as minus. For $\varepsilon < 0$ there is none. *Two layers have come or gone, and the sum has not noticed.*

So one is tempted to look at all kinds of places where the determinant is $0$ and to check each of them. But that never comes to an end. Folds meet in points, and in higher dimensions there are kinds that nobody has listed. One needs a proof that does not have to look there.

## A thick needle

Replace the needle by a blurred one. Let $\varphi$ be a smooth function that is zero outside a small ball around $p$, with $\varphi \ge 0$ and $\int \varphi = 1$. And replace counting by integrating:
$$I(f) = \int_\Omega \varphi(f(x)) \, \det Df(x) \, dx.$$

If the ball is small enough, this is the sum of the signs. For only pieces of cloth that lie above the ball contribute. Near each layer $f$ maps a piece bijectively onto the ball, and there [the rule for a change of variables][^volume] gives $\int \varphi = 1$, with the sign of the determinant.

[^volume]: *Recall.* A small volume is multiplied by $|\det Df(x)|$. [How does a volume begin to change?](/read/dev.ana.linearise.determinant.percents-add)

The advantage is that $I(f)$ makes sense for every smooth cloth, with folds or without. What happens if one moves the cloth? Look at the strip first. There
$$\begin{aligned} I(f) &= \int_a^b \varphi(f(x)) \, f'(x) \, dx \\ &= \Phi(f(b)) - \Phi(f(a)), \end{aligned}$$
where $\Phi$ is a function with $\Phi' = \varphi$. *Everything between the ends has disappeared by itself.* On the left of the needle $\Phi$ is $0$ and on the right it is $1$, if one chooses it so. That is the rule about the ends, and no fold had to be looked at.

In the plane it is similar. Let $f_t$ be a family of smooth maps, for $0 \le t \le 1$, and let the needle never touch the rim, for no $t$. The number that is integrated belongs to a form, $\varphi(y) \, dy_1 \, dy_2$, carried back from the table to the cloth. This form is closed, because there is nothing of degree three in the plane. So [the sum over the surface][^stokes] of the solid body $[0, 1] \times \Omega$ is $0$. Below stands $I(f_0)$, above stands $I(f_1)$, and on the side walls there is nothing, for they belong to the rim and the needle stays away from it. So $I(f_0) = I(f_1)$.

[^stokes]: That was the reason why an integral does not change when one moves the loop. There the body was a square. [What can integrals of differential forms detect?](/read/dev.ana.forms.winding.tongs-around-a-cable)

*The integral is a whole number for a good needle, and it does not change during a deformation.* Now one can also treat maps that are only continuous. One takes a smooth map close by, and all that are close enough give the same number.

:::atom top.degree.degree | The degree
Let $\Omega$ in $\mathbb{R}^n$ be open and bounded, let $f$ be a continuous map from $\Omega$ with its border $\partial \Omega$ to $\mathbb{R}^n$, and let $p$ be a point that is not in $f(\partial \Omega)$. There is a whole number $\deg(f, \Omega, p)$ with the following properties.

- *It counts.* If $f$ is smooth and $\det Df(x) \ne 0$ for all $x$ in $\Omega$ with $f(x) = p$, there are finitely many such $x$, and the degree is the sum of the signs of these determinants.
- *It is stable.* It does not change if $f$ and $p$ are deformed continuously, as long as $p$ never lies in the image of the border. So it depends only on $p$ and on the values of $f$ on the border.
- *It finds.* If it is not $0$, there is an $x$ in $\Omega$ with $f(x) = p$.
:::

Back to the table. At the rim $f(x) = x$. Deform the cloth into the flat one by $(1 - t) f(x) + t x$. The rim does not move, so a needle inside the table never touches it. The flat cloth has one layer. *So the degree is* $1$. The needle always goes through the cloth. If it does not hit a place where the determinant is $0$, the number of layers is odd. If there are exactly two layers, the determinant is $0$ in at least one of them, as when the needle just touches a fold.

::drills layers

## Equations that must have a solution

The third property is the one that is used most. To show that an equation has a solution, deform it into one that can be solved, and watch the border.

Take the equation $x + h(x) = p$ in $\mathbb{R}^n$, where $h$ is any bounded continuous map, $|h(x)| \le M$. If $h$ were not there, $x = p$ would be the solution. Consider $x + t h(x)$ on a ball around $0$ with a radius greater than $|p| + M$. On its border $|x + t h(x)| > |p|$, so $p$ is never hit there. For $t = 0$ the degree is $1$, so it is $1$ for $t = 1$ too. *A bounded disturbance cannot destroy the solution*, whatever it looks like.

:::pause
Let $g$ be a continuous map from the closed unit ball to itself. Why is there a point with $g(x) = x$?
+++
If such a point lies on the border, we are done. If not, consider $x - t g(x)$ for $|x| = 1$. For $t < 1$ we have $|t g(x)| < 1$, so this is not $0$, and for $t = 1$ it is not $0$ by assumption. So $x - g(x)$ has the same degree at $0$ as $x$, and that is $1$. Hence there is an $x$ with $x - g(x) = 0$.

This is [Brouwer's theorem][^brouwer].
:::

[^brouwer]: One can also prove it by colouring the corners of a net. [Must some point stay where it is?](/read/dev.top.simplicial.brouwer.crumpled-sheet)

Polynomials are another example. On a large disc in the plane of the complex numbers $z^n + a_{n-1} z^{n-1} + \dots + a_0$ can be deformed into $z^n$, since on the border $z^n$ is larger than all the rest together. The degree of $z^n$ at $0$ is the same as at $1$, since one can move the point there without touching the border, and $z^n = 1$ has $n$ solutions. The derivative of a complex polynomial is the multiplication by a complex number $c$, and as a real linear map this has the determinant $|c|^2$. So every layer counts as plus, and the degree is $n$. *For* $n \ge 1$ *each polynomial of degree* $n$ *has a zero, and if no zero is a zero of the derivative, there are exactly* $n$.

## Can one comb a sphere?

At each point of the earth the wind has a direction along the ground. Is there always a place without wind? On a circle one can go around with the same speed everywhere. On a sphere one gets into trouble at some place, wherever one begins.

Let $S^m$ be the unit sphere in $\mathbb{R}^{m + 1}$. A tangent field gives a vector $v(x)$ at right angles to $x$ to each $x$ in $S^m$, and it depends continuously on $x$.

:::atom top.degree.hairy-ball | Which spheres can be combed
Let $m \ge 1$. There is a tangent field without a zero on $S^m$ if and only if $m$ is odd.
:::

If $m$ is odd, $m + 1$ is even, and one can join the coordinates in pairs and turn each pair by a right angle: $v(x) = (-x_2, x_1, -x_4, x_3, \dots)$.

Now suppose that there is a field without a zero. Then $x$ knows a direction, and so it knows [a way][^way] to the point opposite to it, along half a great circle. If $v(x)$ has the length $1$, this way is
$$H_t(x) = \cos(\pi t) \, x + \sin(\pi t) \, v(x).$$
All these points lie on the sphere. If every $x$ walks along its way, then *all points together are moved from* $x$ *to* $-x$, and at each moment one has a continuous map.

[^way]: ![way]
  A direction at $x$ shows half a circle that leads to $-x$.

Continue these maps to the ball, by $H_t(r x) = r H_t(x)$ for $0 \le r \le 1$. On the border there is never a zero. So the degree at $0$ is the same for $x \mapsto x$ and for $x \mapsto -x$. The first one is $1$. The second one is the sign of the determinant of $-1$ in $\mathbb{R}^{m + 1}$, and this is $(-1)^{m + 1}$. So $m + 1$ is even. $\blacksquare$

On the earth, $m = 2$, there is always a place without wind. The proof does not say where it is. There is [a second proof][^milnor] that needs no degree, only volumes.

[^milnor]: Move the points of a shell a little along the field and calculate the volume in two ways. [John Milnor's proof](/atom/top.degree.hairy-ball.proof-by-a-volume)

::drills sphere

:::recall guess
The needle goes through at least one layer. If the determinant is $0$ in none of them, their number is odd, because the sum of the signs is one. So if there are exactly two layers, the determinant is $0$ in at least one of them.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Count the solutions of $f(x) = p$ with the sign of $\det Df(x)$. Single solutions come and go, but in pairs with opposite signs.
- The sum depends only on $p$ and on the values of $f$ at the border. The proof replaces the point by a bump and the count by an integral.
- To prove that an equation has a solution, deform it into a simple one so that no solution crosses the border.
- A field without zeros on a sphere would move each point to the opposite one. This is possible only in odd dimensions.
:::

:::write whole-proof proof | No comb for the sphere
Let $m \ge 2$ be even. Prove that each continuous tangent field $v$ on $S^m$ has a zero. You may use the properties of the degree.
+++ hint
If $v$ has no zero, one can assume that $|v(x)| = 1$. Where can the point $x$ go?
+++
Suppose that $v$ has no zero. Divide $v(x)$ by its length. This is still continuous, so let $|v(x)| = 1$ for all $x$.

Let $B$ be the open unit ball in $\mathbb{R}^{m+1}$. For $|x| = 1$, $0 \le r \le 1$ and $0 \le t \le 1$ let
$$H_t(r x) = r \bigl( \cos(\pi t) \, x + \sin(\pi t) \, v(x) \bigr).$$
For $r = 0$ this is $0$ for each $x$, so $H_t$ is well defined on the closed ball. It is continuous in $t$ and in the point, also at $0$, because $|H_t(rx)| = r$. Here we have used that $x$ and $v(x)$ are at right angles and have the length $1$. In particular $|H_t(x)| = 1$ on the border, so $0$ is never in the image of the border.

Hence $\deg(H_0, B, 0) = \deg(H_1, B, 0)$. We have $H_0(y) = y$, and this has one zero with the determinant $1$, so the degree is $1$. And $H_1(y) = - y$ has one zero with the determinant $(-1)^{m + 1} = -1$, since $m$ is even. So $1 = -1$, a contradiction.
:::

## Problems

:::write cube proof | A value between, in several unknowns
Let $Q$ be the cube of all $x$ in $\mathbb{R}^n$ with $|x_i| \le 1$, and let $f = (f_1, \dots, f_n)$ be a continuous map from $Q$ to $\mathbb{R}^n$. Let $f_i(x) < 0$ if $x_i = -1$, and $f_i(x) > 0$ if $x_i = 1$, for each $i$. Show that $f$ has a zero in $Q$. What is this for $n = 1$?
+++ hint
Deform $f$ into the map that leaves each point where it is.
+++
Let $H_t(x) = (1 - t) f(x) + t x$ for $0 \le t \le 1$. A point of the border of $Q$ has a coordinate $x_i = 1$ or $x_i = -1$. If $x_i = 1$, the coordinate $i$ of $H_t(x)$ is $(1 - t) f_i(x) + t > 0$. If $x_i = -1$, it is $(1 - t) f_i(x) - t < 0$. So $H_t(x) \ne 0$ on the border.

For $t = 1$ the degree at $0$ is $1$, since there is one zero with the determinant $1$. So it is $1$ for $t = 0$ as well, and $f$ has a zero in the inside of $Q$.

For $n = 1$ it is the intermediate value theorem: a continuous function on $[-1, 1]$ that is negative on the left and positive on the right has a zero.
:::

:::write opposite proof | Stay or go to the other side
Let $m \ge 2$ be even and $f$ a continuous map from $S^m$ to itself. Show that there is an $x$ with $f(x) = x$ or an $x$ with $f(x) = - x$. Is this also true for odd $m$?
+++ hint
If $f(x) \ne -x$ for all $x$, the segment from $f(x)$ to $x$ does not contain $0$.
+++
Continue $f$ to the ball by $F(r x) = r f(x)$ for $|x| = 1$. This is continuous, and on the border it has no zero.

If $f(x) \ne -x$ for all $x$, then $(1 - t) f(x) + t x \ne 0$ for all $t$. For if it is $0$, then $(1 - t) f(x) = - t x$. Both sides have the lengths $1 - t$ and $t$, so $t = \frac 12$ and $f(x) = - x$. So $F$ can be deformed into $y \mapsto y$ without a zero on the border, and its degree at $0$ is $1$.

If $f(x) \ne x$ for all $x$, then in the same way $(1 - t) f(x) - t x \ne 0$, and $F$ can be deformed into $y \mapsto -y$. Its degree is $(-1)^{m + 1} = -1$.

Both cannot be true at once. So one of the two kinds of points exists.

For odd $m$ it is false. Turn each of the pairs $(x_1, x_2), (x_3, x_4), \dots$ by a right angle. Then $f(x)$ is at right angles to $x$, so it is neither $x$ nor $- x$.
:::
