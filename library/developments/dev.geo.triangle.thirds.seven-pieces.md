---
id: dev.geo.triangle.thirds.seven-pieces
title: What do the thirds of the angles make?
status: draft
commission: the reading "thirds-of-the-angles" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.thirds.seven-pieces/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.turns.gallows-are-gone, dev.geo.triangle.arcs.ring-and-coin]
---

Halve the three angles of a triangle, and the three lines meet in one point. This was known to Euclid. Now divide each angle into *three* equal parts, by two rays from each corner. Beside each side run two of these rays, one from each end, and they meet in a point. So there are three points.

Measure their distances.

::live geo-triangle/own-thirds

*They are equal. For every triangle.* Frank Morley found this only in 1899, more than two thousand years after Euclid.

:::write guess line | Write your guess
How would you begin a proof? Write down the first thing that you would try.
:::

## The way that one tries first

One knows the angles and one side. So one computes the distances to the three points with sines, then the sides of the inner triangle with cosines, and hopes that all three are the same. This works. It fills a page with sines of thirds of angles, and at the end three long expressions agree. One is convinced, and one has seen nothing.

*Begin at the other end.* The strange thing in the figure is the equilateral triangle. So take it as given, and build the rest around it.

Is this allowed? We shall come back to it.

## Six triangles around one

Let the angles of the given triangle be $3\alpha$, $3\beta$, $3\gamma$, in degrees. So $\alpha + \beta + \gamma = 60$. Write $\alpha^+ = \alpha + 60$ and $\alpha^{++} = \alpha + 120$, and so on.

Take an equilateral triangle $p, q, r$ with the side $1$, against the clock. On the side $pr$ we need a triangle with the corner $a$, on $pq$ one with $b$, and on $qr$ one with $c$. At the outer corners their angles should be $\alpha$, $\beta$, $\gamma$. Which angles should they have at the sides of the equilateral triangle?

:::pause
In the triangle $a, p, r$ the angle at $a$ is $\alpha$. The two others have the sum $180 - \alpha$. Write this number with $\beta$ and $\gamma$ in the most symmetric way.
+++
$180 - \alpha = 120 + (60 - \alpha) = 120 + \beta + \gamma = \beta^+ + \gamma^+$. So choose $\beta^+$ at $p$ and $\gamma^+$ at $r$.
:::

In the same way let the triangle $b, q, p$ have the angles $\beta, \gamma^+, \alpha^+$, and the triangle $c, r, q$ the angles $\gamma, \alpha^+, \beta^+$. Now three triangles stand on the three sides. Between them there are three gaps: $a, b, p$ and $b, c, q$ and $c, a, r$.

[^around]: ![around]
  The equilateral triangle, the three triangles on its sides, and the three gaps.

[What are the angles in the gap $a, b, p$?][^around]

:::pause
Go once around the point $p$. You meet the angle of the equilateral triangle, the angles of the two triangles at its sides, and the gap. How large is the gap?
+++
$360 - 60 - \beta^+ - \alpha^+ = 180 - \alpha - \beta = 120 + \gamma = \gamma^{++}$. This is less than $180$.
:::

For the gap to fit, its angles at $a$ and $b$ should be $\alpha$ and $\beta$. The sum would be right: $\alpha + \beta + \gamma^{++} = 180$. But the sum does not yet say how the rest is divided. For this we need the lengths of $ap$ and $bp$.

:::pause
In a triangle the sides are in the ratio of [the sines of the opposite angles](/read/dev.geo.triangle.arcs.ring-and-coin). Compute $|ap|$ in the triangle $a, p, r$ and $|bp|$ in the triangle $b, q, p$. In both the side of length $1$ is opposite to the outer corner.
+++
$|ap| = \frac{\sin\gamma^+}{\sin\alpha}$, because $\gamma^+$ is the angle at $r$. And $|bp| = \frac{\sin\gamma^+}{\sin\beta}$, because $\gamma^+$ is the angle at $q$. So $|ap| : |bp| = \sin\beta : \sin\alpha$.
:::

*The numerators are the same. This is the reason for the choice of the angles.* A triangle with the angles $\alpha, \beta, \gamma^{++}$ has the same angle between two sides with the same ratio. So the gap is similar to it, and it has the angles $\alpha$ at $a$ and $\beta$ at $b$.

By the same argument the other gaps have the angles $\beta, \gamma, \alpha^{++}$ and $\gamma, \alpha, \beta^{++}$.

:::pause
Now look at the corner $a$. Which angles meet there? What are the points $p$ and $r$ in the large triangle $a, b, c$?
+++
Three triangles meet at $a$: the gap $a, b, p$, the triangle $a, p, r$ and the gap $c, a, r$. Each has the angle $\alpha$ there, and they lie side by side. So the angle of the large triangle is $3\alpha$, and $ap$ and $ar$ divide it into three equal parts. The same holds at $b$ and $c$. So $p$, $q$, $r$ are the three points of the theorem.
:::

::drills around

## Why one may begin with the end

We have found *one* triangle with the angles $3\alpha, 3\beta, 3\gamma$ for which the theorem is true. What about the given one?

:::pause
Finish the proof.
+++
The given triangle has the same angles. So it is similar to the one that we have built. A similarity carries angles to equal angles, so it carries thirds to thirds, and an equilateral triangle to an equilateral triangle.
:::

:::atom geo.plane.morley | Morley's theorem
In a triangle draw at each corner the two rays that divide its angle into three equal parts. The three points in which the two rays beside each side meet are the corners of an equilateral triangle.
:::

This is the idea of John Conway's proof. *One may begin with the end if the claim passes from a figure to every similar one, and if what one builds is, up to similarity, everything that there is.* Here it works because a similarity keeps thirds of angles and equal lengths, and because the angles determine a triangle up to similarity. This works also if the three sides are given: they determine the angles, one begins with an inner side of length $1$, and at the end one multiplies all lengths by the ratio of a given side to the side that has been built in its place.

::drills end

## Three turns

The proof is short and complete. It does not say how anybody could have found the theorem. Here is another way, from Alain Connes. It uses [turns](/read/dev.geo.triangle.turns.gallows-are-gone).

Let the corners $a, b, c$ run against the clock. Let $f_1$ be the turn about $a$ by $2\alpha$, $f_2$ the turn about $b$ by $2\beta$ and $f_3$ the turn about $c$ by $2\gamma$, all against the clock. Why twice the third of the angle? Because of mirrors: if one reflects first in a line $\ell$ and then in a line $\ell'$ through the same point, the result is the turn by *twice* the angle from $\ell$ to $\ell'$.

:::pause
Let $\ell$ be the whole line that contains the ray from $a$ beside $ab$, and $m$ the line that contains the ray from $b$ beside $ab$. Let $ab$ mean the whole side line, too. Write $f_1$ and $f_2$ with the mirrors $s_\ell$, $s_m$ and $s_{ab}$. What is $f_1f_2$ (first $f_2$, then $f_1$)?
+++
$\ell$ arises from $ab$ by the turn by $\alpha$ about $a$, so $f_1 = s_\ell s_{ab}$. And $ab$ arises from $m$ by the turn by $\beta$ about $b$, so $f_2 = s_{ab}s_m$. In the product $s_{ab}$ cancels: $f_1f_2 = s_\ell s_m$.
:::

[The point $p$ lies on $\ell$ and on $m$][^mirrors]. So both mirrors leave it where it is. *The point $p$ is the fixed point of $f_1f_2$.* In the same way $q$ is the fixed point of $f_2f_3$, and $r$ is that of $f_3f_1$.

[^mirrors]: ![mirrors]
  The side $ab$, and the mirrors $\ell$ and $m$. A turn by $\alpha$ about $a$ carries the line $ab$ to the line $\ell$, and a turn by $\beta$ about $b$ carries the line $m$ to the line $ab$. The turns $f_1$ and $f_2$ go twice as far.

:::pause
$f_1^3$ is the turn about $a$ by $6\alpha$, twice the angle of the triangle. Write it with the mirrors in the sides. What is $f_1^3f_2^3f_3^3$?
+++
$f_1^3 = s_{ca}s_{ab}$, $f_2^3 = s_{ab}s_{bc}$, $f_3^3 = s_{bc}s_{ca}$. In the product everything cancels: $f_1^3f_2^3f_3^3 = 1$.
:::

So the three points are the fixed points of $f_1f_2$, $f_2f_3$, $f_3f_1$, and the cubes of the three turns cancel. The calculation needs no particular angle and no particular length. It uses the sum of the angles, their bounds and the cubes. Only at the end, to see that the three points are different, we look at the rays again. Now let the plane be the plane of complex numbers. The turns are maps $z \mapsto a_iz + b_i$. The product $a_1a_2a_3$ is the turn by $2\alpha + 2\beta + 2\gamma = 120^\circ$, that is $\omega = e^{2\pi i/3}$. The rest is a calculation with these maps, and it gives

$$p + \omega q + \omega^2r = 0 .$$

This is the [equation of the equilateral triangles](/read/dev.geo.triangle.parts.two-that-run-round): it holds exactly if $p, q, r$ are the corners of an equilateral triangle that follow each other against the clock, or all three are the same point. *Here one sees where the third of a full turn comes from:* it is the product of the three turns.

:::pause
You want to see the calculation?
+++
Choose the origin at $a$, so $f_1(z) = a_1z$, $f_2(z) = a_2z + b_2$, $f_3(z) = a_3z + b_3$. The cube of $f_i$ is $z \mapsto a_i^3z + (a_i^2 + a_i + 1)b_i$. So $f_1^3f_2^3f_3^3 = 1$ at $z = 0$ says

$$(a_2^2 + a_2 + 1)\,b_2 + a_2^3\,(a_3^2 + a_3 + 1)\,b_3 = 0 .$$

The angles $2\beta$ and $2\gamma$ are between $0^\circ$ and $120^\circ$, so neither bracket is $0$. So there is a number $t$ with $b_2 = t\,a_2^3(a_3^2 + a_3 + 1)$ and $b_3 = -t\,(a_2^2 + a_2 + 1)$.

Now compute the fixed points. For $u \ne 1$ the only fixed point of $z \mapsto uz + v$ is $\frac v{1 - u}$. Here $u$ is the product of two of the $a_i$, a turn by an angle between $0^\circ$ and $120^\circ$, so it is not $1$. Use $a_1a_2a_3 = \omega$ and $x^2 + x + 1 = (x - \omega)(x - \omega^2)$. The result is

$$\begin{gathered}
p = t\,\omega\,a_2^2\,(a_3 - \omega^2), \\[2pt]
q = -t\,a_2\,(a_2a_3 + a_2 + 1), \\[2pt]
r = -t\,a_2\,(a_2 - \omega^2) .
\end{gathered}$$

In the sum $p + \omega q + \omega^2r$ take out $ta_2$. What remains is $\omega a_2a_3 - a_2 - \omega a_2a_3 - \omega a_2 - \omega - \omega^2a_2 + \omega = -a_2(1 + \omega + \omega^2) = 0$.

The three points are not all equal, because $p$ and $r$ are on two different rays from $a$ and neither is $a$. So they form an equilateral triangle against the clock.
:::

::drills turns

::proofs from-both-ends

:::write whole-proof proof | From the inside, from memory
Let $\alpha, \beta, \gamma > 0$ with $\alpha + \beta + \gamma = 60^\circ$. An equilateral triangle $p, q, r$ with the side $1$ is given. On its sides stand outside the triangles $a, p, r$ with the angles $\alpha, \beta + 60^\circ, \gamma + 60^\circ$ and $b, q, p$ with the angles $\beta, \gamma + 60^\circ, \alpha + 60^\circ$, in the order of the corners. Show without looking back that the triangle $a, b, p$ has the angles $\alpha$ at $a$ and $\beta$ at $b$.
+++ hint
Compute the angle at $p$, and the ratio of the two sides at $p$.
+++
Around $p$ there are the angle $60^\circ$ of the equilateral triangle, $\beta + 60^\circ$ and $\alpha + 60^\circ$. So the angle between $pa$ and $pb$ is $360^\circ - 180^\circ - \alpha - \beta = 180^\circ - \alpha - \beta$, which is less than $180^\circ$.

In the triangle $a, p, r$ the side $pr = 1$ is opposite to $\alpha$ and the side $ap$ is opposite to the angle $\gamma + 60^\circ$ at $r$. So $|ap| = \frac{\sin(\gamma + 60^\circ)}{\sin\alpha}$. In the triangle $b, q, p$ the side $bp$ is opposite to the angle $\gamma + 60^\circ$ at $q$. So $|bp| = \frac{\sin(\gamma + 60^\circ)}{\sin\beta}$. Hence $|ap| : |bp| = \sin\beta : \sin\alpha$.

Take any triangle $a', b', p'$ with the angles $\alpha$, $\beta$ and $180^\circ - \alpha - \beta$. There the sides opposite to $\beta$ and $\alpha$ are $a'p'$ and $b'p'$, and their ratio is also $\sin\beta : \sin\alpha$. The two triangles have an equal angle between sides with the same ratio. So they are similar, and the angles at $a$ and $b$ are $\alpha$ and $\beta$.
:::

:::recall guess
If you wanted to calculate forwards from the corners, this works as well, with much more effort. Did you think of the equilateral triangle as a beginning? This was your first idea:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the end of a problem is simpler than the beginning, build from the end. Then say why this covers all cases.
- Choose the unknown angles as symmetrically as possible. The proof works because the same sine appears twice.
- A turn is a product of two mirrors, and there is freedom in the choice of the mirrors. Choose them so that they cancel.
- A proof can be short and complete and still not say how it was found. A second proof may answer this.
:::

## Problems

:::write seven-triangles proof | Seven triangles
The angles of a triangle are $90^\circ$, $60^\circ$ and $30^\circ$.

(a) Find the angles of the six triangles around the equilateral one.

(b) The equilateral triangle has the side $1$. Let $a$ be the corner with the angle $90^\circ$, $b$ the one with $60^\circ$. How long is $ab$? Give a number with two decimals.
+++ hint
$\alpha = 30^\circ$, $\beta = 20^\circ$, $\gamma = 10^\circ$.
+++
(a) The triangles on the sides of the equilateral one have the angles $\alpha, \beta^+, \gamma^+ = 30^\circ, 80^\circ, 70^\circ$ and $\beta, \gamma^+, \alpha^+ = 20^\circ, 70^\circ, 90^\circ$ and $\gamma, \alpha^+, \beta^+ = 10^\circ, 90^\circ, 80^\circ$. The gaps have the angles $\alpha, \beta, \gamma^{++} = 30^\circ, 20^\circ, 130^\circ$ and $\beta, \gamma, \alpha^{++} = 20^\circ, 10^\circ, 150^\circ$ and $\gamma, \alpha, \beta^{++} = 10^\circ, 30^\circ, 140^\circ$. Each sum is $180^\circ$.

(b) In the triangle $a, p, r$ we have $|ap| = \frac{\sin70^\circ}{\sin30^\circ} \approx 1.879$. In the gap $a, b, p$ the side $ap$ is opposite to $20^\circ$ and $ab$ is opposite to $130^\circ$. So $|ab| = |ap|\frac{\sin130^\circ}{\sin20^\circ} \approx 1.879 \cdot 2.240 \approx 4.21$.
:::

:::write halves-again proof | The same idea for halves
Prove with mirrors that the three bisectors of a triangle $a, b, c$ (against the clock, with the angles $2\alpha, 2\beta, 2\gamma$) meet in one point. Let $f_1, f_2, f_3$ be the turns about $a, b, c$ by $2\alpha, 2\beta, 2\gamma$ against the clock.

(a) Show that $f_1 = s_\ell s_{ab} = s_{ca}s_\ell$, where $\ell$ is the bisector at $a$.

(b) Let $j$ be the common point of the bisectors at $a$ and $b$. Show that $f_1f_2$ fixes $j$, and that $f_1^2f_2^2f_3^2 = 1$.

(c) Show that the distances of $j$ from the three side lines are equal. You may use that $j$ lies inside the triangle. Conclude that $j$ is on the third bisector.
+++ hint
For (c): $s_\ell$ carries the line $ab$ to the line $ca$.
+++
(a) The line $\ell$ arises from the line $ab$ by the turn by $\alpha$ about $a$, and the line $ca$ arises from $\ell$ by the same turn. Two mirrors give the turn by twice the angle, so both products are the turn by $2\alpha$ about $a$.

(b) Let $m$ be the bisector at $b$. In the same way $f_2 = s_{ab}s_m$. So $f_1f_2 = s_\ell s_{ab}s_{ab}s_m = s_\ell s_m$, and both mirrors fix $j$. The turn $f_1^2$ has the angle $4\alpha$, twice the angle of the triangle, so $f_1^2 = s_{ca}s_{ab}$, and in the same way $f_2^2 = s_{ab}s_{bc}$ and $f_3^2 = s_{bc}s_{ca}$. The product is $1$.

(c) The mirror $s_\ell$ carries the line $ab$ to the line $ca$ and fixes $j$. It keeps distances, so $j$ has the same distance from both lines. With $s_m$ one sees the same for $ab$ and $bc$. So $j$ has equal distances from $bc$ and $ca$. It lies inside the triangle, because the two bisectors meet there. A point inside the angle at $c$ with equal distances from its two sides is on the bisector at $c$.
:::
