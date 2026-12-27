---
id: dev.ana.complex.open-mapping.pins-on-a-table
title: Where can such a function be largest?
status: draft
commission: the reading "where-can-it-be-largest" of the inquiry "holomorphic" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.complex.open-mapping.pins-on-a-table/checks/
mathematics: dev.ana.complex.open-mapping.pins-on-a-table/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Put some pins into the edge of a round table of radius $1$. One pin or many, wherever you like, several in one hole if you wish. Now choose a point of the table, measure its distances to all pins, and [multiply them][^table].

In the centre all distances are $1$, so the product is $1$. At a pin it is $0$. Try to place the pins cleverly, so that the product is at most $1$ all along the edge.

[^table]: ![table]
  Three pins. The strokes outside show how large the product is at the points of the edge. In the centre it is $1$.

You will not succeed. For every arrangement there is a point on the edge where the product is at least $2$.

:::write guess line
Where on the edge is the product largest for one pin? For two pins at opposite ends of a diameter? How large is it there?
:::

## No peak

What have pins to do with complex numbers? If the pins stand at the points $\zeta_1, \dots, \zeta_n$, the distance from $z$ to the first is $|z - \zeta_1|$. So the product is $|p(z)|$ with the polynomial

$$p(z) = (z - \zeta_1)(z - \zeta_2)\cdots(z - \zeta_n) .$$

Think of $|p(z)|$ as the height of a landscape above the plane. What do we know about it? The value of a holomorphic function at the centre of a circle [is the average of its values on the circle][^average]. An average cannot be larger than all the numbers that it is made of. So there should be no peaks.

[^average]: If the closed disc lies in the open set where the function is holomorphic. [What does a circle know about its inside?](/read/dev.ana.complex.cauchy-formula.four-points)

:::pause
Let $f$ be holomorphic on a connected open set, and let $|f(z)| \le |f(a)|$ for all $z$ on a small disc around $a$. The average over a circle in this disc with the centre $a$ is $f(a)$. What must the values on the circle be?
+++
All equal to $f(a)$. If $f(a) = 0$, this is clear. If not, multiply $f$ by a number of absolute value $1$ such that $f(a) = M$ is positive. On the circle $|f| \le M$, so the real part of $f$ is at most $M$. The average of the real part is $M$. As $f$ is continuous, the real part cannot be smaller than $M$ anywhere on the circle. So it is $M$, and with $|f| \le M$ there is no room for an imaginary part.
:::

This holds for every small circle with the centre $a$. So $f$ is constant on a disc around $a$, and then [it is constant on the whole connected open set][^spread]. A peak, or even a flat hilltop, is possible only if there is no landscape at all.

[^spread]: Holomorphic functions that agree on a disc agree on the whole connected open set. [How much of such a function decides all of it?](/read/dev.ana.complex.identity.halving-each-time)

What does this say about the table? The closed disc is bounded and contains its edge, so [$|p|$ has a largest value there][^largest]. It is not taken inside, for $p$ is not constant. So it is taken on the edge, and there it is larger than the value $1$ in the centre. You cannot keep the product at $1$ or below. That it reaches $2$ we shall see at the end.

::live ana-complex/pins

[^largest]: A continuous real function on a closed and bounded part of the plane that is not empty [has a largest and a least value](/atom/ana.contract.compact).

## All values nearby

We can say more. Let $f(a) = c$. If $f$ took no value with a larger absolute value than $|c|$ near $a$, that would be a peak. But why should only larger values occur? Perhaps $f$ takes *all* values close to $c$.

:::write open proof | No value is left out
Let $U$ be open and connected, let $f$ be holomorphic on $U$ and not constant, and let $a$ be a point of $U$.

1. Show that there are a circle around $a$, lying in $U$ with its inside, and an $m > 0$ with $|f(z) - f(a)| \ge m$ for all $z$ on the circle.
2. Let $|w - f(a)| < \frac m2$, and suppose that $f$ never takes the value $w$. Look at $\frac1{f - w}$, on the circle and at $a$. What is wrong?
+++ hint
Why can $f - f(a)$ not have a zero on every small circle around $a$?
+++
1. Otherwise on every small circle around $a$ there would be a point with $f(z) = f(a)$. These points crowd at $a$, so $f$ would be constant. So there is a circle without such a point. On it the continuous function $|f(z) - f(a)|$ has a least value, and this is a number $m > 0$.
2. $h = \frac1{f - w}$ is holomorphic on $U$. On the circle $|f(z) - w| \ge m - \frac m2 = \frac m2$, so $|h| \le \frac2m$ there. But $h(a)$ is the average over the circle, so $|h(a)| \le \frac2m$, too. On the other hand $|f(a) - w| < \frac m2$, so $|h(a)| > \frac2m$. This is impossible. So $w$ is a value of $f$.
:::

:::atom ana.complex.open-mapping | The image is open, and there is no peak
Let $U$ be open and connected, and let $f$ be holomorphic on $U$ and not constant.

- The set of all values of $f$ is open: with each value $c$ also all numbers close to $c$ are values.
- The function $|f|$ has no largest value on $U$.
:::

On the line this is quite different. The function $x^2$ takes no negative value, although it takes the value $0$. In the plane $z^2$ takes all values.

::drills peak

## And no hollow?

An average is not smaller than all its numbers, either. So by the same argument there should be no hollow. Is that right?

:::pause no
Let $f$ be holomorphic on a connected open set and not constant. Is it impossible that $|f|$ has a least value there? Look at $f(z) = z$.
+++
No, it is possible. The height is $|z|$, and at $0$ it is $0$. This is a hollow, and no lower one is possible. The argument fails, because it is about $f$ and not about $|f|$: the numbers on a small circle around $0$ have the average $0$, but each of them has the absolute value $r > 0$. Large numbers can have a small average, if they point in different directions. Small numbers cannot have a large one.
:::

But we may turn the landscape upside down. Let $f$ be holomorphic on a connected open set and not constant. *If $f$ is not $0$ near $a$*, then $\frac1f$ is holomorphic there, and a hollow of $|f|$ is a peak of $|\frac1f|$. This is impossible. So hollows exist, but only one kind: *every hollow is a zero.*

This is worth more than it seems. For [a polynomial][^landscape] that is not constant the landscape rises on all sides, if one goes far away: the term with the highest power outweighs all others.

[^landscape]: ![landscape]
  Lines of equal height for $|p|$, with a polynomial $p$ of degree $3$. The three pits are the roots. At the two small rings there are passes, where $p' = 0$ and $p \ne 0$. One sees no peak.

:::pause
Conclude: a polynomial $p$ that is not constant has a root in the plane.
+++
Far away $|p(z)|$ is larger than $|p(0)|$, let us say for $|z| \ge R$. On the closed disc $|z| \le R$ the continuous function $|p|$ has a least value. It is at most $|p(0)|$, so it is not taken on the edge, but at a point $z_0$ inside. This is a hollow. So $p(z_0) = 0$.
:::

:::atom ana.complex.fundamental-algebra | The fundamental theorem of algebra
Every polynomial $c_nz^n + \cdots + c_1z + c_0$ with complex coefficients, $n \ge 1$ and $c_n \ne 0$, has a complex root.
:::

One needs no integral to see that there is always [a way down][^proofs]. Let $p(z_0) = b \ne 0$. For small $w$ the polynomial begins with

$$p(z_0 + w) = b + b_kw^k + \cdots, \qquad b_k \ne 0 ,$$

where $k \ge 1$ is the first power that occurs. Every complex number has a $k$-th root. So one can choose the direction of $w$ such that $b_kw^k$ points exactly against $b$. For a small step in this direction the further terms are too small to spoil it, and the height becomes less.

[^proofs]: There are quite different proofs, one from Liouville's theorem, one with groups of symmetries and one with matrices. [What each of them needs from the real numbers](/atom/ana.complex.fundamental-algebra.comparison)

Divide by $z - \zeta$ for a root $\zeta$, and go on. So every polynomial is a product of factors $z - \zeta$ and a constant. And [every operator on a complex space][^eigen] of finite dimension has an eigenvalue, if the space is not $0$.

[^eigen]: An eigenvalue is a root of the characteristic polynomial. [What does an eigenvalue depend on?](/read/dev.lin.invariant.field.quarter-turn)

::drills hollow

## A disc into itself

Now a game. Let $D$ be the open disc $|z| < 1$. A holomorphic function $f$ moves its points about inside $D$, and leaves the centre where it is: $f(0) = 0$. How far away from the centre can it move a point $z$?

:::write divide proof | Divide by $z$
1. Why is there a holomorphic function $g$ on $D$ with $f(z) = z\,g(z)$? What is $g(0)$?
2. Let $0 < r < 1$. How large can $|g|$ be on the circle $|z| = r$? How large inside it?
3. Let $r$ go to $1$. What follows for $|f(z)|$? And what if $|f(z)| = |z|$ for one $z \ne 0$?
+++ hint
$|f| < 1$ everywhere. On the circle one divides by $r$.
+++
1. $f$ has a zero at $0$, so one can take out the factor $z$ (if $f = 0$, take $g = 0$). As $\frac{f(z)}z \to f'(0)$, we have $g(0) = f'(0)$.
2. On the circle $|g(z)| = \frac{|f(z)|}r < \frac1r$. On the closed disc $|g|$ has a largest value. If $g$ is not constant, it is taken on the circle only. If $g$ is constant, it is taken there as well. So $|g| < \frac1r$ in the whole closed disc.
3. A fixed $z$ lies in the closed disc of radius $r$ for all $r$ close to $1$. So $|g(z)| \le \frac1r$ for all these $r$, and hence $|g(z)| \le 1$, which is $|f(z)| \le |z|$. If $|f(z)| = |z|$ for one $z \ne 0$, then $|g|$ has at this point its largest possible value $1$. So $g$ is a constant $c$ with $|c| = 1$. The same follows if $|f'(0)| = 1$, for this is $|g(0)|$.
:::

:::atom ana.complex.schwarz | Schwarz's lemma
Let $f$ be a holomorphic map of the disc $D$ into itself with $f(0) = 0$. Then

$$|f(z)| \le |z| \ \text{ for all } z \text{ in } D, \quad |f'(0)| \le 1 .$$

If $|f(z)| = |z|$ for some $z \ne 0$, or if $|f'(0)| = 1$, then $f(z) = cz$ for all $z$, with a number $c$ of absolute value $1$. So $f$ is a turn.
:::

[No point can move outwards.][^inside] And if a single point other than the centre keeps its distance, all do. A map in one real variable knows nothing of the kind: $\sin\frac{\pi x}2$ maps the numbers between $-1$ and $1$ to such numbers and leaves $0$ fixed, but it pushes all others outwards.

[^inside]: ![inside]
  The point $z \ne 0$ may go to every point $w$ of the green disc, for example by the map that multiplies all points by $\frac wz$. It cannot go to the part outside.

What are the *symmetries* of $D$, that is, the holomorphic maps from $D$ to $D$ that have a holomorphic inverse? If one leaves $0$ fixed, neither it nor its inverse moves a point outwards. So all distances from the centre stay, and it is a turn. But there are also symmetries that move the centre.

:::atom ana.complex.disc-automorphisms | The symmetries of the disc
For a point $a$ of $D$ let

$$\varphi_a(z) = \frac{z - a}{1 - \bar az} .$$

This is a symmetry of $D$ that takes $a$ to $0$, and its inverse is $\varphi_{-a}$. The symmetries of $D$ are exactly the maps $c\,\varphi_a$ with $a$ in $D$ and $|c| = 1$.
:::

:::write symmetries proof | Bring the point back to the centre
1. Show that $|1 - \bar az|^2 - |z - a|^2 = (1 - |a|^2)(1 - |z|^2)$. What does this say about $\varphi_a$?
2. Let $f$ be any symmetry of $D$, and let $a$ be the point with $f(a) = 0$. Show that $f = c\,\varphi_a$ with $|c| = 1$. You may use that $\varphi_{-a}$ undoes $\varphi_a$.
+++ hint
Which symmetry leaves the centre fixed?
+++
1. $|1 - \bar az|^2 = 1 - \bar az - a\bar z + |a|^2|z|^2$ and $|z - a|^2 = |z|^2 - \bar az - a\bar z + |a|^2$. The difference is $1 - |z|^2 - |a|^2 + |a|^2|z|^2$, and this is the product. For $a$ and $z$ in $D$ it is positive. So $|z - a| < |1 - \bar az|$: the denominator is not $0$, and $\varphi_a(z)$ lies in $D$.
2. $g = f \circ \varphi_{-a}$ is a symmetry, and $g(0) = f(a) = 0$. So $g$ is a turn, $g(z) = cz$. Hence $f = g \circ \varphi_a = c\,\varphi_a$.
:::

In the eyes of these maps the centre is a point like all others. That is why one can use Schwarz's lemma everywhere: *move the point to the centre, and look there.*

::drills disc

## The pins once more

We still owe the $2$. Again it is an average that helps, but not over the whole circle.

:::pause
Let $p(z) = z^n + c_{n - 1}z^{n - 1} + \cdots + c_0$ with $|c_0| = 1$. Take the average of $p$ over the $n$ points with $z^n = c_0$. What do the powers contribute?
+++
These points are the corners of a regular polygon on the unit circle. The powers $z, z^2, \dots, z^{n - 1}$ [have the average $0$ there][^corners]. The constant term contributes $c_0$. And $z^n$ has at every corner the value $c_0$! So the average is $2c_0$, with the absolute value $2$. Then at least one of the $n$ values has an absolute value of at least $2$.
:::

[^corners]: Turn the polygon by one place: the corners change places, but each term is multiplied by a number that is not $1$. [What does a circle know about its inside?](/read/dev.ana.complex.cauchy-formula.four-points)

For the pins $c_0$ is, up to the sign, the product of all $\zeta_j$, so $|c_0| = 1$. We have found a point of the edge where the product is at least $2$.

:::recall guess
For one pin the farthest point of the edge is the opposite one, at the distance $2$. For two pins at $1$ and $-1$ the product is $|z^2 - 1|$, and it is largest at $i$ and $-i$, again $2$. If $n$ pins divide the edge evenly, turn the table until one of them stands at $1$. Then the largest product is exactly $2$, for $|z^n - 1| \le 2$. No arrangement is better.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The absolute value of a holomorphic function has no peak inside a connected open set, unless the function is constant. For the value at a point is an average.
- A holomorphic function on a connected open set that is not constant takes with one value all values close by.
- If it is not constant, its only hollows are zeros. If a function is not $0$, look at its reciprocal.
- So a polynomial that is not constant has a root: its landscape rises on all sides, and the lowest point is a zero.
- A holomorphic map of the disc into itself that keeps the centre moves no point outwards. For another point, move it to the centre first.
- To find a large value, take an average over points at which the terms that you do not know cancel.
:::

## Problems

:::write two-fixed proof | Two points that stay
Let $f$ be a holomorphic map of the disc $D$ into itself, and let $f(a) = a$ and $f(b) = b$ for two different points $a$ and $b$ of $D$. Show that $f(z) = z$ for all $z$.
+++ hint
Move $a$ to the centre.
+++
Let $\varphi = \varphi_a$ and $g = \varphi \circ f \circ \varphi^{-1}$. This is a holomorphic map of $D$ into itself, with $g(0) = \varphi(f(a)) = 0$. For $w = \varphi(b)$ we have $w \ne 0$, because $b \ne a$, and $g(w) = \varphi(f(b)) = w$. So $|g(w)| = |w|$, and by Schwarz's lemma $g(z) = cz$ for all $z$. From $g(w) = w$ we get $c = 1$. So $g$ does nothing, and $f = \varphi^{-1} \circ g \circ \varphi$ does nothing, either.
:::

:::write plate proof | The hottest place of a plate
A thin plate of one and the same metal has the shape of the closed disc $|z| \le 1$. Its edge is kept at temperatures that differ from place to place, but do not change in time. Its two faces are insulated, and nowhere inside is it heated or cooled. After a long time the temperature $u(z)$ inside does not change any more. In the usual model of heat $u$ is then on the open disc the real part of a holomorphic function $f$. We take this from physics. Up to the edge $u$ is continuous.

1. Show that the plate has its highest and its lowest temperature on the edge.
2. Show that the temperatures of the edge determine those of the inside.
3. The edge has the temperature $\cos 2t$ at the place $e^{it}$. How warm is it at $\frac12$, and how warm in the centre?
+++ hint
$|e^{f(z)}| = e^{u(z)}$. For the third part look for a function that you know.
+++
1. $e^f$ is holomorphic for $|z| < 1$, and $|e^f| = e^u$. If $u$ had its largest value at a point inside, so would $|e^f|$, and $e^f$ would be constant inside. Then $u$ is constant inside, and by continuity on the edge, too. In every case the largest value is also taken on the edge. For the least value look at $-f$.
2. Let $u_1$ and $u_2$ have the same values on the edge. Then $u_1 - u_2$ is the real part of a holomorphic function and is $0$ on the edge. By the first part its largest and its least value are $0$. So $u_1 = u_2$.
3. The real part of $z^2$ is $r^2\cos 2t$ at $re^{it}$, and on the edge it is $\cos 2t$. Since the edge determines the inside, this is the temperature. At $\frac12$ it is $\frac14$, and in the centre $0$, the average of the edge.
:::
