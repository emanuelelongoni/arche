---
id: dev.geo.triangle.parts.two-that-run-round
title: What is a triangle made of?
status: draft
commission: the reading "what-triangle-made-of" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.parts.two-that-run-round/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.turns.gallows-are-gone, dev.geo.affine.average.ask-everybody]
---

Take any triangle, as crooked as you like. Call its corners $a$, $b$, $c$.

There are two *equilateral* triangles that give yours if they are added corner by corner. In one of them the letters $a$, $b$, $c$ run against the clock, and in the other with the clock. (Sometimes one of the two is only a point.) Nothing else is needed, except a shift.

::live geo-triangle/own-parts

:::write guess line | Write your guess
Pull a corner until one of the two triangles is almost a point. What do you see then? What would you see if it were a point exactly? And what do you see if both are equally large?
:::

## Points as numbers

To add points and to turn them we use one kind of number for both. This is all that we need from complex numbers:

- The point $(x, y)$ is the number $x + iy$. Adding numbers is adding arrows.
- Multiplying by $i$ is a quarter turn against the clock about $0$. Since $i \cdot i$ is half a turn, $i^2 = -1$. With this one can multiply as usual.
- $|z|$ is the distance from $0$, and $|zw| = |z||w|$. *Multiplying by a number with $|z| = 1$ is a turn about $0$.*
- The mirror image $\bar z = x - iy$ satisfies $z\bar z = |z|^2$ and $\overline{zw} = \bar z\,\bar w$.

One turn is our favourite, that by $120^\circ$. Its number is called $\omega$.

:::pause
Why is $\omega^3 = 1$? Why is $1 + \omega + \omega^2 = 0$? Try to see the second one without coordinates.
+++
Three turns by $120^\circ$ are a full turn. And the sum $1 + \omega + \omega^2$ is a sum of three arrows. If one turns all three by $120^\circ$, each becomes the next one, and the sum stays the same. But only the arrow $0$ stays the same when it is turned.
:::

In coordinates $\omega = -\frac12 + \frac{\sqrt3}2i$, and $\omega^2 = \bar\omega$ is its mirror image. We shall need $\omega - \omega^2 = i\sqrt3$.

## How to find the parts

An equilateral triangle around $0$, with its letters against the clock, is $(Q, \, \omega Q, \, \omega^2 Q)$ with one number $Q$, its first corner. If the letters run with the clock, it is $(P, \, \omega^2 P, \, \omega P)$. So the claim is that every triangle can be written as

$$\begin{gathered}
a = g + Q + P, \\[2pt]
b = g + \omega Q + \omega^2 P, \\[2pt]
c = g + \omega^2 Q + \omega P .
\end{gathered}$$

Three numbers are given and three are looked for. So we can hope.

:::pause
Add the three equations. What do you get? Now invent a second combination of $a$, $b$, $c$ in which $g$ and $P$ disappear.
+++
The sum is $3g$, because $1 + \omega + \omega^2 = 0$. So $g$ is the centroid.

For $Q$ undo its turns before adding: $a + \omega^2 b + \omega c$. Then $Q$ has the factor $1 + \omega^3 + \omega^3 = 3$, while $g$ has the factor $1 + \omega^2 + \omega = 0$ and $P$ has $1 + \omega^4 + \omega^2 = 1 + \omega + \omega^2 = 0$. In the same way $a + \omega b + \omega^2 c = 3P$.
:::

$$\begin{gathered}
g = \frac{a + b + c}3, \\[2pt]
Q = \frac{a + \omega^2 b + \omega c}3, \\[2pt]
P = \frac{a + \omega b + \omega^2 c}3 .
\end{gathered}$$

If one puts these numbers into the three equations, they hold. For example $g + Q + P$ contains $a$ with the factor $\frac{1 + 1 + 1}3$ and $b$ with the factor $\frac{1 + \omega^2 + \omega}3 = 0$. *So the two parts always exist, and there is only one choice.*

[^sum]: ![sum]
  A triangle, and its two parts around the centroid. At each corner two arrows are added.

If one looks for the equilateral triangle that is "in" a crooked one, one expects an unclean rest. [The rest is as beautiful as the first part.][^sum] It only runs the other way round.

::drills find

## What the sizes say

Call $|Q|$ and $|P|$ the *sizes* of the parts. Each of them is the distance from the centre to the corners. How do we find the sides?

:::pause
Compute $b - c$ from the three equations, and then $|b - c|^2$. (For two numbers $|z - w|^2 = |z|^2 + |w|^2 - 2\operatorname{Re}(z\bar w)$.)
+++
$b - c = (\omega - \omega^2)Q + (\omega^2 - \omega)P = i\sqrt3\,(Q - P)$. So $|b - c|^2 = 3\bigl(|Q|^2 + |P|^2 - 2\operatorname{Re}(Q\bar P)\bigr)$.
:::

For the next side one replaces $Q$ by $\omega Q$ and $P$ by $\omega^2 P$. The sizes stay, and $Q\bar P$ gets the factor $\omega \cdot \overline{\omega^2} = \omega \cdot \omega = \omega^2$. For the third side it gets the factor $\omega^4 = \omega$. *So the three squares differ only in the last term, and the three last terms cancel* when one adds them.

The area can be found in the same way. For a triangle with a corner at $0$ and the two others at $z$ and $w$ it is $\frac12\operatorname{Im}(\bar zw)$, positive if $0, z, w$ run against the clock. (Turn the plane by the number $\frac{\bar z}{|z|}$. Then $z$ goes to the number $|z|$ on the first axis, and $w$ to $\frac{\bar zw}{|z|}$. So the height over the side from $0$ to $z$, with its sign, is $\frac{\operatorname{Im}(\bar zw)}{|z|}$. For $z = 0$ both sides are $0$.) So for $a, b, c$ around the centroid it is the sum of three such terms, [and again the mixed ones cancel](/atom/geo.shapes.parts.proof).

:::atom geo.shapes.parts | Two sizes know the squares and the area
Let $Q$ and $P$ be the parts of $a, b, c$. Then

$$\begin{gathered}
|b - c|^2 + |c - a|^2 + |a - b|^2 = 9\,\bigl(|Q|^2 + |P|^2\bigr), \\[2pt]
F = \frac{3\sqrt3}4\,\bigl(|Q|^2 - |P|^2\bigr) .
\end{gathered}$$

Here $F$ is the area, with a plus if $a, b, c$ run against the clock and with a minus if they run with it.
:::

*The sum of the squares of the sizes is one thing, and the difference is the other.* From this one can read off:

- The larger part decides in which direction the letters run.
- If both parts are equally large, the area is $0$, and the three points are on one line.
- If exactly one part is $0$, the triangle is equilateral. If both are $0$, the three corners are one point.

:::pause
How large can the area be, if the sum of the squares of the sides is given? Which triangle is best?
+++
A difference of two numbers that are not negative is at most their sum. So $|F| \le \frac{3\sqrt3}4 \cdot \frac19\bigl(|b - c|^2 + |c - a|^2 + |a - b|^2\bigr)$, that is,

$$|b - c|^2 + |c - a|^2 + |a - b|^2 \ge 4\sqrt3\,|F| .$$

Equality holds exactly if at least one of the parts is $0$, that is, for an equilateral triangle or for three equal corners. *So among the triangles the equilateral one is best again.* This inequality is named after Roland Weitzenböck, who published it in 1919.
:::

::drills sizes

## What a construction does to the parts

[Napoleon's theorem](/read/dev.geo.triangle.turns.gallows-are-gone) says that the centres of the equilateral triangles that stand outside on the sides form an equilateral triangle. The turns gave a reason. The parts give another one, which one can see at a glance.

The centre of the equilateral triangle on the side from $b$ to $c$ has the form $ub + vc$ with two fixed numbers $u$ and $v$. For the next side it is $uc + va$, with *the same* numbers. So we do the same thing at each side.

:::pause
What does such a construction $a' = ub + vc$, $b' = uc + va$, $c' = ua + vb$ do to an equilateral triangle $(Q, \omega Q, \omega^2 Q)$? And to $(P, \omega^2 P, \omega P)$?
+++
The first becomes $a' = (u\omega + v\omega^2)Q$, and $b' = (u\omega^2 + v)Q = \omega a'$, and $c' = (u + v\omega)Q = \omega^2a'$. *It is only multiplied by a number*, $u\omega + v\omega^2$. The second is multiplied by $u\omega^2 + v\omega$.
:::

So a construction of this kind cannot mix the two parts. It multiplies each of them by a number. *Napoleon's construction is a construction for which one of the two numbers is zero.*

Let us check it. Let $a, b, c$ run against the clock. The centre $r$ of the triangle on the side from $b$ to $c$, outside, satisfies: the turn by $120^\circ$ about $r$ carries $c$ to $b$. So $b - r = \omega(c - r)$, and $r = \frac{b - \omega c}{1 - \omega}$. So $u = \frac1{1 - \omega}$ and $v = \frac{-\omega}{1 - \omega}$.

:::pause
Compute the two numbers.
+++
For $P$: $u\omega^2 + v\omega = \frac{\omega^2 - \omega^2}{1 - \omega} = 0$. For $Q$: $u\omega + v\omega^2 = \frac{\omega - \omega^3}{1 - \omega} = \frac{\omega - 1}{1 - \omega} = -1$. The centroid stays, because $u + v = 1$.
:::

So the three centres are $g - Q$, $g - \omega Q$, $g - \omega^2 Q$. *The outer triangle of Napoleon is the larger part, turned by half a turn.* Now put each triangle on the other side, that is, on the side of the line on which the third corner lies. (It need not fit into the given triangle.) Then $Q$ disappears instead, and the centres are $g - P$, $g - \omega^2P$, $g - \omega P$. The smaller part is left. (If $a, b, c$ run with the clock, $Q$ and $P$ change their roles, and so do $\omega$ and $\omega^2$. Then $P$ is the larger part, and the triangles outside leave $P$.) Both parts can be drawn with compass and ruler.

The two proofs of the theorem do different things. The turns explain why the triangle in the middle drops out, and they also work for tips with unequal angles. The parts explain what remains, and how large it is.

::drills effects

:::write whole-proof proof | The two parts, from memory
Let $a, b, c$ be complex numbers. Show without looking back that there are exactly one $g$, one $Q$ and one $P$ with $a = g + Q + P$, $b = g + \omega Q + \omega^2 P$ and $c = g + \omega^2 Q + \omega P$. Then show that the area is $0$ if one can write $|Q| = |P|$, using the formula for the area.
+++ hint
Which three combinations of $a, b, c$ leave only one of the unknowns?
+++
Suppose that $g, Q, P$ satisfy the equations. With $1 + \omega + \omega^2 = 0$ and $\omega^3 = 1$ one gets $a + b + c = 3g$, $a + \omega^2 b + \omega c = 3Q$ and $a + \omega b + \omega^2 c = 3P$. So there is at most one choice.

Conversely define $g, Q, P$ by these formulas. In $3(g + Q + P)$ the number $a$ has the factor $3$, and $b$ and $c$ have the factors $1 + \omega^2 + \omega = 0$. In $3(g + \omega Q + \omega^2 P)$ the factor of $a$ is $1 + \omega + \omega^2 = 0$, that of $b$ is $1 + \omega^3 + \omega^3 = 3$, and that of $c$ is $1 + \omega^2 + \omega^4 = 0$. In $3(g + \omega^2 Q + \omega P)$ in the same way only $c$ is left, with the factor $3$.

The area is $\frac{3\sqrt3}4(|Q|^2 - |P|^2)$, and this is $0$ for $|Q| = |P|$.
:::

:::recall guess
If exactly one part is a point, the triangle is equilateral. If both are equally large, the three corners are on one line. This was your guess about the two parts:
:::

The two parts come back in several places. Their two numbers are [the whole content of a derivative](/read/dev.geo.triangle.ellipse.two-nails). If the three corners are not all equal, the ratio of $P$ to $Q$ is a point on a sphere (with a point $\infty$ for $Q = 0$), and there one can ask [how likely an obtuse triangle is](/read/dev.geo.triangle.sphere.three-darts). And polygons with more corners [have more parts, which one can remove one by one](/read/dev.geo.triangle.rounds.crooked-quadrilateral).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something is moved around in a cycle, look for the pieces on which the cycle is only a multiplication. For three points these are the centroid and two equilateral triangles, each of which can shrink to a point.
- To find a piece, undo its turns and take the average. The others cancel.
- Sizes are easier than positions. The sum of the squares of the two sizes, times $9$, is the sum of the squares of the sides. The difference of the squares gives the area.
- A construction $a' = ub + vc$, with the same numbers $u$, $v$ at each side, multiplies each of the two parts by a number. If it always gives an equilateral triangle or a point, one of the two numbers is zero. To see this, try a triangle in which neither part is $0$.
:::

## Problems

:::write one-i-minus-one proof | A triangle with a right angle
Let $a = 1$, $b = i$, $c = -1$.

(a) Compute $|Q|^2$ and $|P|^2$ from the sides and the area, without computing $Q$ and $P$.

(b) Compute $3Q$ and compare.

(c) Compare the triangle of the outer centres in Napoleon's theorem with that of the inner ones, where each equilateral triangle stands on the side of the third corner. What is the quotient of their sides, and what is that of their areas?
+++ hint
(a) The sum and the difference of the two unknowns are known.
+++
(a) The sides have the squares $|b - c|^2 = 2$, $|c - a|^2 = 4$, $|a - b|^2 = 2$, with the sum $8$. The area is $1$, and the letters run against the clock. So $|Q|^2 + |P|^2 = \frac89$ and $|Q|^2 - |P|^2 = \frac4{3\sqrt3} = \frac{4\sqrt3}9$. So $|Q|^2 = \frac{4 + 2\sqrt3}9$ and $|P|^2 = \frac{4 - 2\sqrt3}9$.

(b) $3Q = 1 + \omega^2 i - \omega$. Here $1 - \omega = \frac32 - \frac{\sqrt3}2i$ and $\omega^2 i = \bigl(-\frac12 - \frac{\sqrt3}2i\bigr)i = \frac{\sqrt3}2 - \frac12i$. So $3Q = \frac{3 + \sqrt3}2 - \frac{1 + \sqrt3}2i$, and $9|Q|^2 = \frac{(12 + 6\sqrt3) + (4 + 2\sqrt3)}4 = 4 + 2\sqrt3$. This agrees.

(c) The areas are $\frac{3\sqrt3}4|Q|^2$ and $\frac{3\sqrt3}4|P|^2$. Their difference is the area $1$ of the given triangle. (*This is so for every triangle.*) Their quotient is $\frac{4 + 2\sqrt3}{4 - 2\sqrt3} = \frac{(4 + 2\sqrt3)^2}{4} = 7 + 4\sqrt3$, so the area of the outer triangle is almost fourteen times that of the inner one. The quotient of the sides is $\frac{|Q|}{|P|} = 2 + \sqrt3$, for $(2 + \sqrt3)^2 = 7 + 4\sqrt3$.
:::

:::write walk-the-sides proof | A point on each side
Let $0 \le t \le 1$. On each side of a triangle $a, b, c$ mark the point that divides it in the same way: $a' = (1 - t)b + tc$, $b' = (1 - t)c + ta$, $c' = (1 - t)a + tb$.

(a) By which number is each part multiplied? Show that both numbers have the same absolute value, and compute it.

(b) How large is the area of the new triangle, compared with the old one?

(c) Repeat the construction again and again with the same $t$, where $0 < t < 1$. What happens to the triangle? Does it become more and more equilateral?
+++ hint
The two numbers are mirror images of each other.
+++
(a) With $u = 1 - t$ and $v = t$ the part $Q$ is multiplied by $\kappa = (1 - t)\omega + t\omega^2$ and $P$ by $(1 - t)\omega^2 + t\omega = \bar\kappa$. And $|\kappa|^2 = |(1 - t) + t\omega|^2 = (1 - t)^2 + t^2 - t(1 - t) = 1 - 3t + 3t^2$, because $\operatorname{Re}\omega = -\frac12$.

(b) Both $|Q|^2$ and $|P|^2$ are multiplied by $1 - 3t + 3t^2$, and so is the area. For $t = \frac12$ this is $\frac14$.

(c) For $0 < t < 1$ we have $1 - 3t(1 - t) < 1$. So both parts shrink to $0$ and the triangle shrinks to its centroid. The numbers $\kappa$ and $\bar\kappa$ turn the two parts by opposite angles. But both *sizes* are multiplied by the same number $\sqrt{1 - 3t + 3t^2}$, which is at least $\frac12$. So the quotient of the smaller size by the larger one stays the same for ever. (For three equal corners there is no quotient, and nothing changes.) The quotients of the sides may change. But the number

$$\frac{4\sqrt3\,|F|}{|b - c|^2 + |c - a|^2 + |a - b|^2} = \frac{\bigl||Q|^2 - |P|^2\bigr|}{|Q|^2 + |P|^2}$$

does not change, and it is $1$ exactly for equilateral triangles. If the shapes came closer and closer to an equilateral one, it would have to tend to $1$. But it stays where it is. *So the triangle becomes smaller, but if it was not equilateral, its shapes do not tend to an equilateral one.* This construction treats both sizes alike. To make a triangle more and more regular, a construction of this kind must shrink one part more than the other.
:::
