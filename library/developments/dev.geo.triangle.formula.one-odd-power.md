---
id: dev.geo.triangle.formula.one-odd-power
title: Why is the incentre harder to find than the orthocentre?
status: draft
commission: the reading "odd-one-out" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.formula.one-odd-power/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.centres.seventy-thousand-points, dev.geo.triangle.arcs.ring-and-coin]
---

Three points $a$, $b$, $c$ lie on a circle around $0$. The orthocentre of their triangle is $a + b + c$. The centroid is a third of this.

Find such a formula for the incentre. You may use sums and products of the corners, their mirror images $\bar a, \bar b, \bar c$, and any fixed numbers. The formula may be as long as you like.

*There is none.*

:::write guess line | Write your guess
How could one show that something has no formula, among infinitely many possible ones?
:::

## Weights that are the same for all triangles

Begin with the simplest formulas. A point of the plane can be written with weights on the corners and on the circumcentre $O$. Take real numbers $\alpha, \beta, \gamma$ as weights that are fixed once and for all, for every triangle:

$$O + \alpha(A - O) + \beta(B - O) + \gamma(C - O) .$$

:::pause
The result should not depend on which corner is called $A$. What does this say about $\alpha$, $\beta$, $\gamma$?
+++
If one exchanges the names of $A$ and $B$, the point changes by $(\alpha - \beta)(B - A)$. This must be $0$, and $B \ne A$. So $\alpha = \beta$, and in the same way $\beta = \gamma$.
:::

So only one real number $t$ is free, and with the circumcentre as origin the point is $t(a + b + c)$.

:::atom geo.shapes.fixed-weights | Fixed weights stay on one line
Let $O$ be the circumcentre and $H$ the orthocentre of a triangle that is not equilateral. The points that arise from $O$ and the corners with fixed real weights, the same for each naming of the corners, are exactly the points $O + t(H - O)$ of the line $OH$. For $t = 0, \frac13, \frac12, 1$ they are the circumcentre, the centroid, the centre of the circle of the nine points, and the orthocentre.
:::

*All the easy centres are on Euler's line, because there is no other place for easy centres.* So if the incentre is not on this line for some triangle, no fixed weights give it. In the triangle with the sides $13, 14, 15$ it misses the line, if only by about $0.06$.

## When is it on the line?

If two sides are equal, each centre is on the axis, and so the incentre is on the line. Are there other triangles?

Let the circumcircle be the unit circle, and let $u, v, w$ be the square roots of the corners with [$j = -(uv + vw + wu)$](/read/dev.geo.triangle.arcs.ring-and-coin) for the incentre. Put

$$e_1 = u + v + w, \qquad e_2 = uv + vw + wu, \qquad e_3 = uvw .$$

The incentre is $-e_2$, and the point $n = \frac{a + b + c}2$ of Euler's line satisfies $n - j = \frac{e_1^2}2$. So the incentre is on the line through $0$ and $n$ exactly if $e_2$ and $e_1^2$ point in the same or in opposite directions, that is, if $\frac{e_2}{e_1^2}$ is real. (Neither number is $0$ if the triangle is not equilateral.)

:::pause
On the unit circle $\bar u = \frac1u$, and so on. Compute $\overline{e_1}$ and $\overline{e_2}$. When is $\frac{e_2}{e_1^2}$ equal to its mirror image?
+++
$\overline{e_1} = \frac1u + \frac1v + \frac1w = \frac{e_2}{e_3}$ and $\overline{e_2} = \frac1{uv} + \frac1{vw} + \frac1{wu} = \frac{e_1}{e_3}$. So the mirror image of $\frac{e_2}{e_1^2}$ is $\frac{e_1}{e_3} \cdot \frac{e_3^2}{e_2^2} = \frac{e_1e_3}{e_2^2}$. The two are equal exactly if $e_2^3 = e_1^3e_3$.
:::

One equation, of degree six in three unknowns. One would like to see when it holds, and for this one has to factor it. We know some cases in which it is true: two equal sides. If the sides at $a$ are equal, the arcs from $a$ to $b$ and from $c$ to $a$ are equal, so $a^2 = bc$, and up to sign $u^2 = vw$.

:::pause
Guess the factors. Then test your guess at $u = 2$, $v = w = 1$, where the letters may be any numbers.
+++
$e_1^3e_3 - e_2^3 = (u^2 - vw)(v^2 - wu)(w^2 - uv)$. For $u = 2$, $v = w = 1$ we have $e_1 = 4$, $e_2 = 5$, $e_3 = 2$. The left side is $128 - 125 = 3$, and the right side is $3 \cdot (-1) \cdot (-1) = 3$. (One value is a test and no proof. The proof is to multiply out.)
:::

So if the incentre is on the line, one factor is $0$, for instance $u^2 = vw$. Then $a^2 = bc$, so $\frac ab = \frac ca$, and $|a - b| = |\frac ab - 1| = |\frac ca - 1| = |c - a|$.

:::atom geo.shapes.incentre-line | Only with two equal sides
In a triangle that is not equilateral the incentre is on the line through the circumcentre and the orthocentre if and only if two sides are equal.
:::

::drills line

## Longer formulas

Fixed weights were only the beginning. Products are allowed, too, such as $ab\bar c$ or $a^2b\bar c - 3bc$. There are infinitely many formulas, and we cannot try them one after the other. *So look for something that all of them have in common and that the incentre does not have.*

To find it, let the triangle move. Take $b = 1$ and $c = -1$, and let $a$ run on the upper half of the circle. Write $a = u^2$ with $u = e^{it}$, $0 < t < 90^\circ$.

:::pause
Find the middles of the three arcs and the incentre in terms of $u$.
+++
The arc from $b = 1$ to $a = u^2$ has the middle $u$. The arc from $a$ to $c = -1$ has the middle $iu$, because $(iu)^2 = -u^2 = ac$, and it lies between them. The lower arc from $c$ to $b$ has the middle $-i$. So the incentre is $u + iu - i = (1 + i)u - i$.
:::

Now put the same corners into any of the allowed formulas. The corners are $u^2$, $1$, $-1$, and their mirror images are $u^{-2}$, $1$, $-1$.

:::pause
Which powers of $u$ can occur in the result? Which one occurs in the incentre?
+++
Only *even* powers, because $u$ enters only as $u^2$ and $u^{-2}$. The incentre contains $u$ itself, an *odd* power.
:::

Is this a contradiction? The two expressions look different, but could they not have the same values? Suppose that $\sum_k c_ku^{2k} = (1 + i)u - i$ for all these $u$. Multiply by a high even power of $u$, so that no negative exponents are left. Then a polynomial in $u$ is $0$ at infinitely many places. So all its coefficients are $0$. But the coefficient of the odd power is $-(1 + i)$.

:::atom geo.shapes.no-formula | No polynomial
There is no polynomial in $a, b, c, \bar a, \bar b, \bar c$ with complex coefficients that gives the incentre for every three different points $a, b, c$ of the unit circle.
:::

*One moving triangle was enough against all formulas.* The proof does not speak of a single formula. It compares even and odd.

::drills parity

## What the root hides

With square roots there is a formula, $-(uv + vw + wu)$. So the obstacle is the square root, and one may ask what is so bad about it. A number other than $0$ has *two* square roots, and no rule without a jump chooses one of them all the way around the circle.

Let the corner $a$ walk once around the circle, and let its root $u$ go along without a jump. When $a$ is back, $u$ has gone only half around. It has become $-u$.

:::pause
What has become of the point $-(uv + vw + wu)$, if $v$ and $w$ have stayed the same?
+++
$uv - vw + wu$. This is the excentre opposite to $a$.
:::

::live geo-triangle/own-walk

*The triangle has returned, and the point has not.* It has become another of the four points that have the same distance from the three side lines. Only after a second round is it back.

Now take a polynomial in $a$ and $\bar a$ that gives the incentre along a first piece of the walk. It agrees with our point for infinitely many places of $a$, so it agrees with it on the whole walk, by the argument with the coefficients. But the polynomial returns after one round, and the point does not. *So there is no such polynomial.*

(The incentre itself does not become an excentre, of course. Suppose that $a$ comes first to $b$ and then to $c$. When $a$ passes through $b$ there is no triangle for a moment, and both points come to $b$. The short arc between $a$ and $b$ closes and opens again, and its middle goes on without a jump. But the arc from $b$ to $c$ without $a$ is now the other one, and so is the arc from $c$ to $a$ without $b$. Their middles jump to the opposite points. The incentre [turns a corner][^corner] at $b$, and the point that goes on smoothly with the root $u$ is now $-m_a - m_b + m_c$. This is $2m_c - j$, the excentre opposite to $c$. When $a$ passes through $c$, the signs of $m_a$ and $m_c$ change in the same way. Then the point is $m_a - m_b - m_c = 2m_a - j$, the excentre opposite to $a$.)

[^corner]: Let $M$ be the limit of $m_b$ just before $a$ comes to $b$. Then $m_a$ is $-M$ before this moment and $M$ after it. On each side $m_b$ and $m_c$ turn together, by half the angle that $a$ walks, and $m_a$ is fixed. So $j = m_a + m_b + m_c$ runs on a circle about $-M$ before and on a circle about $M$ after. At $b$ the arrows from the two centres are $b + M$ and $b - M$. They are perpendicular, because $|b| = |M| = 1$, and neither is $0$, because $M^2 = bc \ne b^2$. So the way of the incentre turns by a right angle there.

This does not mean that one cannot construct the incentre. The compass takes square roots, and halving angles is one of the first things that one learns with it. *"No polynomial" excludes only the formulas made of sums and products.* In the formula with the roots one has to choose the signs, and the choice depends on the whole triangle: each of the three middles must lie on the arc that does not contain the third corner.

:::write whole-proof proof | No formula, from memory
Show without looking back that no polynomial in $a, b, c, \bar a, \bar b, \bar c$ gives the incentre for all triangles with corners on the unit circle. You may use that the incentre is the sum of the middles of the three arcs.
+++ hint
Take $b = 1$, $c = -1$ and $a = u^2$.
+++
Let $b = 1$, $c = -1$ and $a = u^2$ with $u = e^{it}$, $0 < t < \frac\pi2$. The middles of the arcs from $b$ to $a$, from $a$ to $c$ and from $c$ to $b$ are $u$, $iu$ and $-i$. So the incentre is $(1 + i)u - i$.

Suppose that a polynomial $f$ gives the incentre. The corners and their mirror images are $u^2, 1, -1, u^{-2}, 1, -1$. So $f$ gives a finite sum $\sum_k c_ku^{2k}$, where $k$ may be negative and the $c_k$ do not depend on $u$. For infinitely many $u$ we have $\sum_kc_ku^{2k} - (1 + i)u + i = 0$. Multiply by $u^{2K}$ with $K$ so large that no exponent is negative. A polynomial with infinitely many zeros has only the coefficients $0$. But the coefficient of $u^{2K + 1}$ is $-(1 + i)$. This is a contradiction.
:::

:::recall guess
One looks for something that all formulas have in common. Here it was that only even powers of $u$ appear. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that there is no formula, do not look at formulas. Look for a property that all of them have, such as even powers.
- One family of examples with a parameter is stronger than many single examples.
- An equation of high degree becomes a statement if one can factor it. The known solutions suggest factors, and multiplying out tells whether they are right.
- A square root is a choice. If one goes around once, the choice comes back changed, and a rule without a choice cannot follow it.
:::

## Problems

:::write distance-no-polynomial proof | The square of the distance
Let $j$ be the incentre of three points $a, b, c$ of the unit circle.

(a) Is $|j|^2$ a polynomial in $a, b, c, \bar a, \bar b, \bar c$?

(b) Let $j_a, j_b, j_c$ be the three excentres. Show that $j + j_a + j_b + j_c = 0$.

(c) Show that $|j|^2 + |j_a|^2 + |j_b|^2 + |j_c|^2 = 12$.
+++ hint
For (a) use the same moving corner. For (b) and (c) use $j = m_a + m_b + m_c$ and $j_a = 2m_a - j$.
+++
(a) No. For $b = 1$, $c = -1$ and $a = u^2$ with $u = e^{it}$, $0 < t < \frac\pi2$, the incentre is $(1 + i)u - i$, and its mirror image is $(1 - i)u^{-1} + i$. The product is $2 + 1 + i(1 + i)u - i(1 - i)u^{-1} = 3 - (1 - i)u - (1 + i)u^{-1}$. It contains odd powers of $u$, and a polynomial would give only even ones. The same argument with infinitely many zeros shows that it cannot be one.

(b) $j_a + j_b + j_c = 2(m_a + m_b + m_c) - 3j = 2j - 3j = -j$.

(c) Let $m_a, m_b, m_c$ be the middles, with the absolute value $1$. With the signs $\varepsilon$ the four points are $m_a + m_b + m_c$, $m_a - m_b - m_c$, $-m_a + m_b - m_c$ and $-m_a - m_b + m_c$. In $|\varepsilon_1m_a + \varepsilon_2m_b + \varepsilon_3m_c|^2$ the squares give $3$ each time, and the mixed terms have the factors $\varepsilon_1\varepsilon_2$, $\varepsilon_2\varepsilon_3$, $\varepsilon_3\varepsilon_1$. Each of these is twice $1$ and twice $-1$ in the four points. So they cancel, and the sum is $12$. *The square of the distance is no polynomial for the incentre, but the sum of the four squares is even a constant.*

This is no accident. Suppose that a polynomial in $u, v, w$ and their mirror images does not change if one changes the sign of any of the three roots. Take the average over all eight choices of the signs. It is the same polynomial in value, and each term in which $u$ and $\bar u$ together appear an odd number of times has cancelled, and so for $v$ and $w$. In the terms that are left one can use $u\bar u = 1$, $u^2 = a$, $\bar u^2 = \bar a$, and so on. So the roots are gone.
:::

:::write corner-walks proof | Which formula follows?
Let $b$ and $c$ be two fixed points of the unit circle, and let $a$ be a third one that walks once around the circle, against the clock.

(a) When $a$ meets $b$ or $c$, there is no triangle for a moment. Fill these two gaps in the way of the orthocentre by its limits. How many times does it go around the point $b + c$?

(b) Show that no function that is continuous on the whole circle and gives a square root of $a$ for each $a$ exists.
+++ hint
For (b) divide the function by $e^{it/2}$.
+++
(a) The orthocentre is $a + b + c$, and this has the limits $2b + c$ and $b + 2c$ at the two gaps. So the whole way is given by $a + b + c$. It runs on the unit circle around $b + c$, once, together with $a$.

(b) Suppose that $s$ is such a function, $s(a)^2 = a$. For $0 \le t \le 2\pi$ put $q(t) = s(e^{it})e^{-it/2}$. This is continuous, and $q(t)^2 = 1$, so $q$ takes only the values $1$ and $-1$. A continuous function on an interval that takes only two values is constant. But $q(0) = s(1)$ and $q(2\pi) = s(1)e^{-i\pi} = -s(1)$. These are different, because $s(1) \ne 0$. This is a contradiction.
:::
