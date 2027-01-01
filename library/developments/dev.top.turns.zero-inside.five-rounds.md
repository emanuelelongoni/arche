---
id: dev.top.turns.zero-inside.five-rounds
title: What can a turning number prove?
status: draft
commission: the reading "what-can-turning-number-prove" of the inquiry "loops-first" in docs/proposals/levels
mathematics: dev.top.turns.zero-inside.five-rounds/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Let $p(z) = z^5 + z + 1$, and let $z$ walk once around the circle $|z| = 3$. Then $z^5$ goes five times around $0$, at the distance $3^5 = 243$. The rest, $z + 1$, is never longer than $4$, so it cannot carry $p(z)$ to the other side of $0$. *So $p(z)$ goes around $0$ five times too.*

Now shrink the walk of $z$, from the radius $3$ down to $0$. In the end nothing moves, and $p(z)$ stands still at $p(0) = 1$. *Five rounds have become none.*

:::write guess line | How can a whole number do that?
The number of turns around $0$ does not change if a loop is deformed in the plane without $0$. And here it has changed. What must have happened on the way?
:::

## The moment of the change

As long as $p(z)$ is not $0$, it has a direction, and [the number of its turns](/read/dev.top.loops.degree-homotopy.four-bearings) is defined. It is a whole number that changes continuously with the radius, so it does not change at all. There is only one way out: *at some moment the image passed through $0$*. This means that $p(z) = 0$ for some $z$.

So the polynomial has a root, and we have found it without looking for it. For the opening example one can [follow the number of turns][^radii] from circle to circle.

[^radii]: ![images]
  The images of the circles with the radii $3$, $1.2$, $0.9$ and $0.3$ under $p$, each at its own scale. They turn $5$, $5$, $1$ and $0$ times around the marked point $0$.

::live top-loops/dog

:::pause
Between the radii $0.9$ and $1.2$ the number of turns falls from $5$ to $1$. What can you say about the roots?
+++
There is a root $z$ with $0.9 < |z| < 1.2$, and another one with $0.3 < |z| < 0.9$. In this example one can say more, for $z^5 + z + 1 = (z^2 + z + 1)(z^3 - z^2 + 1)$. The first factor has two roots with $|z| = 1$. That the four numbers of turns are right will be proved below.
:::

## The same for continuous maps

Which part of this has to do with polynomials? Almost none. Let $D$ be the closed disc $|z| \le 1$, and $S$ its rim. For a continuous map $f$ from $S$ to the plane that is never $0$ let $W(f)$ be the number of turns that $f(z)$ makes around $0$, while $z$ goes round once. It is the degree of $\frac f{|f|}$.

:::atom top.turns.zero-inside | If it turns on the rim, there is a zero inside
(a) Let $f$ and $g$ be continuous maps from $S$ to the plane with $|g(z)| < |f(z)|$ for all $z$. Then $W(f + g) = W(f)$.

(b) Let $F$ be a continuous map from the disc $D$ to the plane that is not $0$ on the rim. If it makes a number of turns on the rim that is not $0$, then $F$ is $0$ somewhere inside.

(c) Let $n$ be a positive integer and $c \ne 0$ a complex number, and let $g$ be a continuous map of the plane to itself with $\frac{g(z)}{|z|^n} \to 0$ for $|z| \to \infty$. Then $c z^n + g(z) = 0$ for some $z$.
:::

*(a) is the argument of the beginning.* Add the disturbance $g$ little by little. The map $f + tg$ is never $0$, for $|f + tg| \ge |f| - |g| > 0$. So its direction is defined for all $t$ from $0$ to $1$, and this is a homotopy. For complex functions that are differentiable on an open set around the disc and not $0$ on its rim, [the number of turns is the number of zeros inside, counted with their orders](/read/dev.ana.complex.argument.dog-on-a-leash). So there (a) says that $f$ and $f + g$ have equally many zeros. This is *Rouché's theorem*. Here we know only that the functions do not jump. If the number of turns is not $0$, we learn from (b) only that there is a zero.

*(b) is the shrinking.* If $F$ had no zero, the maps $z \mapsto F(tz)$ on the rim would be a homotopy, through maps without a zero, from a constant to $F$. A constant makes no turns.

*(c)* follows from both. On a large circle $|z| = R$ the term $c z^n$ is larger than $g(z)$. So by (a) there are $n$ turns, and by (b) there is a zero inside.

:::pause
Prove now that the images of the circles with the radii $3$, $1.2$, $0.9$ and $0.3$ under $z^5 + z + 1$ turn $5$, $5$, $1$ and $0$ times. For the third one no term is larger than the two others together. Use the factors.
+++
For $r = 3$ and $r = 1.2$ we have $r^5 > r + 1$, so $z^5$ decides. For $r = 0.3$ we have $1 > r + r^5$, so the constant decides.

For $r = 0.9$ the number of turns of the product is the sum over its factors. By (a) a factor $z - c$ turns once if $|c| < 0.9$, and not at all if $|c| > 0.9$. The two roots of $z^2 + z + 1$ have $|z| = 1$. For the other factor there is a number $a$ between $0.75$ and $0.76$ with $a^3 + a^2 = 1$, and then
$$z^3 - z^2 + 1 = (z + a) \bigl( z^2 - (1 + a) z + a (1 + a) \bigr).$$
The last factor has two conjugate roots, since $(1 + a)^2 < 4a(1 + a)$. So the square of their absolute value is $a (1 + a) = \frac1a > 1$. Only the root $-a$ lies inside the circle, and there is one turn.
:::

:::pause
Where in this proof was it used that $n \ge 1$? And why does (c) contain the theorem that each polynomial which is not constant has a complex root?
+++
For $n = 0$ there are no turns on the large circle, and (b) says nothing. For a polynomial $c_n z^n + \dots + c_0$ let $g$ consist of all terms but the first. Each of them, divided by $|z|^n$, tends to $0$.
:::

:::atom ana.complex.fundamental-algebra | The fundamental theorem of algebra
Every polynomial with complex coefficients that is not constant has a complex root.
:::

*Polynomials are only one example.* The equation $z^7 + \overline z^{\,3} + \cos |z| = 0$ has a solution for the same reason.

::drills on-the-rim

## What a disc cannot do

Imagine a drum. Can one pull the whole skin continuously to the rim, such that the points of the rim stay where they are? It would have to tear.

:::atom top.loops.no-retraction | The drum
There is no continuous map $r$ from the disc $D$ to its rim $S$ with $r(z) = z$ for all $z$ on the rim.
:::

For such a map would have no zero, and on the rim it is $z \mapsto z$ and turns once.

## A point that stays

Stir a cup of coffee without splashing, in a plane way. Is there a point that is in the end where it was at the beginning? Let $f$ be any continuous map from the disc to itself.

*First idea: repeat the map and wait until the points settle.* If the map is a quarter of a turn about the centre, all other points move for ever.

*Second idea: look between left and right.* The leftmost point of the disc cannot move to the left, and the rightmost one cannot move to the right. So some point between them, or one of these two, does neither. But it may move up or down. *One number at a time is not enough.* What we need is a statement about two numbers at once, and a turn is such a statement.

Suppose that no point stays. Then for each $x$ the points $f(x)$ and $x$ are different. Draw [the ray that starts at $f(x)$ and passes through $x$][^ray]. Let $r(x)$ be the point where it leaves the disc.

[^ray]: ![ray]
  From $f(x)$ through $x$ to the rim. If $x$ is on the rim already, the ray leaves the disc there.

:::pause
What is $r(x)$ if $x$ lies on the rim? What have we built?
+++
Then $r(x) = x$. The part of the ray before $x$ lies in the disc, and after $x$ it is outside. So $r$ is a map that pulls the drum to its rim, if it is continuous. Such a map does not exist.
:::

That $r$ is continuous can be seen from a formula. With $u = \frac{x - f(x)}{|x - f(x)|}$ one has $r(x) = x + \lambda u$, where $\lambda \ge 0$ is [the larger solution][^quadratic] of $|x + \lambda u|^2 = 1$. It depends continuously on $x$ and $u$.

[^quadratic]: $\lambda = -x \cdot u + \sqrt{1 - |x|^2 + (x \cdot u)^2}$. If $|x| = 1$, then $x \cdot (x - f(x)) = 1 - x \cdot f(x) \ge 0$, so $x \cdot u \ge 0$ and $\lambda = 0$.

:::atom top.loops.brouwer | Brouwer's theorem for the disc
Every continuous map from the closed disc to itself has a fixed point.
:::

:::note
*Two other proofs* use no turns at all. One [colours the points of a triangle](/atom/top.loops.brouwer.proof-by-coloured-triangles) by the direction in which they move, and the other plays [the board game Hex](/atom/top.loops.brouwer.proof-by-hex).
:::

The word *closed* cannot be left out. On the disc without its rim the map $z \mapsto \frac{z + 1}2$ has no fixed point, for $z = 1$ is missing. And on a ring one can turn everything by a quarter. *The proof needs that the disc has no hole and that its rim belongs to it.*

:::recall guess
The image must have passed through $0$, for only there is the number of turns not defined. The theorems on roots, on the drum and on the fixed point all rest on this.
:::

::drills something-exists

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The number of turns can change only at a moment at which the loop passes the point around which one counts.
- If a continuous map on a disc goes round zero on the rim, it is zero somewhere inside. This gives a root of every polynomial that is not constant.
- A disturbance that is always smaller than the main term does not change the number of turns. This is part (a).
- A closed disc cannot be mapped continuously to its rim in such a way that every point of the rim stays where it is. And so every continuous map of a closed disc to itself has a fixed point.
- All this says that something exists. It does not say how many, and it gives no formula.
:::

## Problems

:::write equations proof | Equations with a solution for a reason of rounds
(a) Show that there is a complex number $z$ with $|z| < 2$ and $z^3 + \overline z^{\,2} + 2 \cos |z| = 0$.

(b) Let $n, m \ge 0$ be whole numbers with $n \ne m$, and let $c$ be a complex number. Show that $z^n + \overline z^{\,m} + c = 0$ has a solution.

(c) Show that for $n = m$ this is false.

(d) The map $F(z) = |z|^2 - \frac14$ has zeros in the unit disc. How often does it turn around $0$ on the rim? What does this say about the theorem?
+++ hint
For (a), which term is the largest on the circle $|z| = 2$?
+++ hint
In (b) let $n > m$ first. For $m > n$ take the complex conjugate of the equation.
+++
(a) On the circle $|z| = 2$ the first term has the absolute value $8$, and the two others together at most $4 + 2 = 6$. So the left side makes three turns there. Hence it has a zero with $|z| < 2$.

(b) If $n > m$, then $n \ge 1$, and $\frac{\overline z^{\,m} + c}{|z|^n} \to 0$ for $|z| \to \infty$. So part (c) of the theorem gives a solution. If $m > n$, the equation $z^m + \overline z^{\,n} + \overline c = 0$ has a solution $z$ for the same reason. Its complex conjugate says $\overline z^{\,m} + z^n + c = 0$.

(c) $z^n + \overline z^{\,n}$ is always real. So for $c = i$ there is no solution.

(d) On the rim $F$ is constant, $\frac34$, so it makes no turns. The theorem says that a map that turns has a zero inside. It does not say that a map without turns has none.
:::

:::write memory proof | From memory
Prove that every continuous map $f$ from the closed disc $D$ to itself has a fixed point. You may use that the number of turns of a map from the circle to the circle does not change during a deformation.
+++ hint
First show that there is no continuous map from $D$ to its rim that leaves the rim fixed.
+++
*No such map $r$ exists.* Otherwise $(z, t) \mapsto r(tz)$, for $|z| = 1$ and $0 \le t \le 1$, would be a homotopy of maps from the circle to itself. For $t = 0$ it is constant and makes no turns. For $t = 1$ it is $z \mapsto z$ and makes one turn. This is a contradiction.

*A map without a fixed point would give one.* Let $f(x) \ne x$ for all $x$. Let $u(x)$ be the unit vector in the direction $x - f(x)$. The equation $|x + \lambda u|^2 = 1$ says $\lambda^2 + 2 \lambda \, x \cdot u + |x|^2 - 1 = 0$. Let $\lambda(x) = -x \cdot u + \sqrt{(x \cdot u)^2 + 1 - |x|^2}$, which is continuous, and $r(x) = x + \lambda(x) u(x)$. Then $|r(x)| = 1$. If $|x| = 1$, then $x \cdot (x - f(x)) = 1 - x \cdot f(x) \ge 0$, so $x \cdot u \ge 0$ and $\lambda(x) = -x \cdot u + |x \cdot u| = 0$. So $r$ leaves the rim fixed, a contradiction.
:::

:::write outward proof | Arrows that never point inwards on the rim
At each point $x$ of the closed unit disc $D$ an arrow $F(x)$ is given, a vector of the plane that depends continuously on $x$. For $|x| = 1$ let $x \cdot F(x) \ge 0$, so on the rim no arrow points inwards.

(a) Show that $F(x) = 0$ for some $x$ in $D$.

(b) Now let the arrows on the rim be of the kind $x \cdot F(x) \le 0$ instead, so none points outwards. Is there still a zero?

(c) Must there be a zero if on the rim every arrow points along the rim, $x \cdot F(x) = 0$? And what if this is asked on a ring instead of a disc?
+++ hint
Suppose that $F$ is never $0$. Which continuous map from $D$ to its rim can you make out of $F$? Where could a fixed point of it lie?
+++
(a) Suppose that $F(x) \ne 0$ for all $x$. Then $g(x) = -\frac{F(x)}{|F(x)|}$ is a continuous map from $D$ to its rim. As a map from $D$ to $D$ it has a fixed point $x$. As $x = g(x)$, it lies on the rim, and $F(x) = -|F(x)| \, x$. So $x \cdot F(x) = -|F(x)| < 0$. This contradicts the assumption.

(b) Yes. The arrows $-F(x)$ satisfy the assumption of (a), and they have the same zeros.

(c) On the disc there is a zero, for this is a special case of (a). On a ring there need not be one: let each arrow be $x$ turned by a right angle. It is never $0$ on the ring $1 \le |x| \le 2$, and it points along both rims.
:::
