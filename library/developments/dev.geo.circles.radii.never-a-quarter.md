---
id: dev.geo.circles.radii.never-a-quarter
title: Why are all these radii one over a whole number?
status: draft
commission: the reading "whole-radii" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.radii.never-a-quarter/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.vectors.circle-and-line, dev.geo.circles.keeps.chain-of-coins]
---

Take a circle of radius $1$, and put two circles of radius $\frac12$ side by side into it, so that they touch each other and the large one. Fill every gap with the circle that touches all three sides of it. Now there are new gaps. Fill them, too, and go on for ever.

::live geo-circles/own-packing

The figure is called an *Apollonian packing*. All radii are one over a whole number: $\frac13, \frac16, \frac1{11}, \frac1{14}, \frac1{15}, \dots$ But $\frac14$, $\frac15$ and $\frac17$ never come, however long one goes on. *Why whole numbers? And why not these?*

:::write guess line | Write your guess
Write into each circle one over its radius. (For the large circle take $-1$, because it contains the others.) Look at three circles that touch each other and at the two circles that touch all three. What could the five numbers have to do with each other?
:::

## Two places

We use the [*curvature*](/read/dev.geo.curves.wheel.three-drivers), one over the radius. A [line has the curvature $0$](/read/dev.geo.circles.vectors.circle-and-line). If a circle contains the others, we stand on its other side, and we give it a minus sign. So the large circle has the curvature $-1$.

Take three circles that touch each other in three different points. How large is a fourth one that touches all three? With the Pythagorean theorem one gets a quadratic equation, and in each step a square root. That the roots always disappear then looks like luck.

*But there are two places for the fourth circle, and they belong to the two solutions of the equation.* (The places are always different. The sizes can be equal. Then the equation for the size has a double solution.) One lies in the gap between the three. The other one lies on the other side, or goes around them, or is a line.

:::pause
Look at the first three circles, with the curvatures $-1$, $2$, $2$. Which are the two circles that touch all three? Then take $2$, $2$ and $3$. One circle that touches all three is the large one. Where is the other one?
+++
For the first three they are the two circles of radius $\frac13$, above and below. For $2, 2, 3$ the other one lies in the small gap between the three. It is the one with the curvature $15$.
:::

## The circles as vectors

[A circle or line with a side is a vector $v$][^vector] with $\langle v, v\rangle = 1$, and its first entry is its curvature. Choose the sides so that the insides of our three circles do not overlap. If two of them touch, then

$$\langle v_i, v_j\rangle = -1 .$$

For two circles outside of each other this is the calculation $\delta = s + s'$. For a circle that contains the other the sign of its vector is changed, and $1$ becomes $-1$.

[^vector]:
  *The product.* A circle with the centre $a$ and the radius $s$ is $v = (k, w, m) = \bigl(\frac1s, \frac as, \frac{|a|^2 - s^2}s\bigr)$, and $\langle v, v'\rangle = \operatorname{Re}(w\bar w') - \frac12(km' + k'm)$. For $-v$ the inside is what lies outside of the circle. For a line it is one of the two half planes. We call $\langle v, v\rangle$ the *length*, although it can be negative.

Let $u$ be the vector of a fourth circle that touches all three, with a side that does not overlap theirs. So we look for all $u$ with

$$\langle u, v_1\rangle = \langle u, v_2\rangle = \langle u, v_3\rangle = -1 \qquad\text{and}\qquad \langle u, u\rangle = 1 .$$

The first three equations are *linear*. Only the last one is quadratic.

:::pause
Let $n = v_1 + v_2 + v_3$. Compute $\langle n, v_1\rangle$ and $\langle n, n\rangle$. What do you see?
+++
$\langle n, v_1\rangle = 1 - 1 - 1 = -1$, and the same for $v_2$ and $v_3$. *So $n$ already satisfies the three linear equations.* But $\langle n, n\rangle = -1 - 1 - 1 = -3$. So the length is wrong.
:::

So $u = n + e$ with $\langle e, v_i\rangle = 0$ for all three $i$. The space has dimension $4$. So the vectors that are perpendicular to $v_1, v_2, v_3$ form a line. (The three vectors are independent: if $\sum c_iv_i = 0$, multiply by $v_i$. This gives $2c_i = c_1 + c_2 + c_3$ for each $i$. So all $c_i$ are equal to one $c$ with $2c = 3c$, and $c = 0$.)

Let $d_0$ be a vector that spans this line. Suppose that $\langle d_0, d_0\rangle > 0$. Then $d_0$ has a multiple $d$ with $\langle d, d\rangle = 1$. The vector $-d$ is another one, and we take the one whose first entry is not negative. (If the first entry is $0$, we may take either.)

:::pause
Find all solutions $u = n + td$ of $\langle u, u\rangle = 1$.
+++
$\langle n + td, n + td\rangle = -3 + 0 + t^2$, because $\langle n, d\rangle = 0$. This is $1$ for $t = 2$ and $t = -2$. *So there are exactly two solutions, $u_+ = n + 2d$ and $u_- = n - 2d$.*
:::

Now look at their sum. The vector $d$, in which the square root is hidden, has disappeared:

$$u_+ + u_- = 2(v_1 + v_2 + v_3) .$$

The first entries of these vectors are the curvatures.

:::atom geo.circles.fourth-circle | Two places, and what they have in common
Let three circles or lines touch each other in three different points. Then exactly two other circles or lines touch all three. If $k_1, k_2, k_3$ are the curvatures of the three, for sides that do not overlap, then those of the two places satisfy

$$\begin{gathered}
k_+ + k_- = 2(k_1 + k_2 + k_3), \\[2pt]
k_\pm = k_1 + k_2 + k_3 \pm 2\sqrt{k_1k_2 + k_2k_3 + k_3k_1} .
\end{gathered}$$
:::

:::pause
This is all that we need. The large circle, the two halves and one circle of radius $\frac13$ have the curvatures $-1, 2, 2, 3$. Why are now all curvatures whole numbers?
+++
Each new circle fills one of two places next to three circles that touch each other. The circle in the other place is already there. So the new curvature is twice the sum of the three others minus the old one. *Whole numbers give whole numbers, and no root ever appears.*

For example $2, 2, 3$ with the old one $-1$ gives $2 \cdot 7 + 1 = 15$. And $-1, 2, 3$ with the old one $2$ gives $2 \cdot 4 - 2 = 6$.
:::

The equation for one place alone [is due to Descartes][^gap], who wrote it to Elisabeth of Bohemia in 1643. In our letters it is $(k_1 + k_2 + k_3 + k_4)^2 = 2(k_1^2 + k_2^2 + k_3^2 + k_4^2)$. [It is the same as the formula with the root.](/atom/geo.inversion.descartes)

[^gap]: ![gap]
  Three circles that touch each other, and their two places. The dashed circle goes through the three points where they touch.

::drills fourth

## Two things still to prove

We have taken two things for granted.

*Why is $\langle d_0, d_0\rangle > 0$?* In our space there are vectors with a negative length. We know one, $n$, with $\langle n, n\rangle = -3$. If also $\langle d_0, d_0\rangle \le 0$, then all vectors $xn + yd_0$ would have the length $-3x^2 + y^2\langle d_0, d_0\rangle \le 0$. So there would be a whole plane without a vector of positive length.

:::pause
The vectors $(k, w, -k)$ have the length $|w|^2 + k^2$. How large is the space of these vectors? What does a plane in dimension $4$ have in common with it?
+++
It has dimension $3$, and all its vectors except $0$ have a positive length. A plane and a space of dimension $3$ in a space of dimension $4$ have a common line, because $2 + 3 > 4$. So every plane contains a vector of positive length. *There is no room for two perpendicular directions with a minus.*
:::

So $d$ exists, and it is the vector of a circle or line. As it is perpendicular to $v_1, v_2, v_3$, its circle crosses the three at right angles, and it goes through the three points of contact. The reflection $v \mapsto v - 2\langle v, d\rangle d$ leaves the three in their places and exchanges $u_+$ and $u_-$. *So the inversion in this circle exchanges the two places.* (If the first entry of $d$ is $0$, it is a line, and the inversion is the mirror at this line. Then the two places have the same curvature. This is so for the three circles at the beginning.)

*Can a circle touch the three with other signs?* If each of its two sides overlaps at least one of them, one gets the product $1$ with some and $-1$ with others. [One can show](/atom/geo.circles.fourth-circle.proof) that then it is one of the three circles itself.

## Which numbers do not come?

The curvatures begin with $-1, 2, 2, 3$, and in each step one of the four numbers $k$ is replaced by $2(\text{sum of the other three}) - k$. To exclude $4$, $5$ and $7$ we look for something that does not change.

:::pause
Look at the remainders of the four numbers on division by $4$. (One says *modulo $4$*, and $\equiv$ means that two numbers have the same remainder.) What are they at the beginning? What happens to a number in one step?
+++
$-1, 2, 2, 3$ are $3, 2, 2, 3$ modulo $4$. If one replaces a $3$, one gets $2(2 + 2 + 3) - 3 = 11 \equiv 3$. If one replaces a $2$, one gets $2(3 + 2 + 3) - 2 = 14 \equiv 2$. *So modulo $4$ nothing ever changes.* All curvatures leave the remainder $2$ or $3$.
:::

This excludes $4$, $5$, $8$, $9$, but not $7$ and $10$. Modulo $3$ something changes, but not much. At the beginning the four remainders are $2, 2, 2, 0$. Replacing the $0$ gives $0$ again. Replacing a $2$ gives $2(2 + 2 + 0) - 2 = 6 \equiv 0$, so the four become $2, 2, 0, 0$. There replacing a $0$ gives $2(2 + 2 + 0) - 0 \equiv 2$, and replacing a $2$ gives $2(2 + 0 + 0) - 2 = 2$. *The remainder $1$ never appears.*

:::atom geo.circles.residues | Remainders that never come
Every curvature in this figure leaves the remainder $2$, $3$, $6$ or $11$ after division by $12$. So the radii $\frac14, \frac15, \frac17, \frac18, \frac19, \frac1{10}$ do not occur.
:::

The large circle fits, too: $-1$ leaves the remainder $11$.

What is excluded does not come. But does everything come that is not excluded? The first numbers are $2, 3, 6, 11, 14, 15, 18, 23, 26, 27, 30, \dots$ and none is missing for a long time. [The first one that is missing is $78$.][^search] It has the right remainder, and it is no curvature. After it there are more, but they become rare. Summer Haag, Clyde Kertzer, James Rickards and Katherine Stange found by computer that up to $10^{10}$ only $61$ are missing, the largest being $97\,287$. *Whether there are any beyond, nobody knows.* For many other figures of this kind one had believed for twenty years that all large numbers with a good remainder come. In 2023 the same four people proved that this is false for all such figures (with curvatures without a common factor) except two types. Our figure belongs to one of the two, and their reason does not apply to it.

[^search]: *How one sees it.* Let $a \le b \le c \le d$ be the curvatures of four circles of the figure that touch each other. When one goes on filling gaps, one replaces $a$, $b$ or $c$. (To replace $d$ means to go back, or it is the step from $3$ to the other $3$ at the beginning, which gives the same four numbers.) The new number is at least $2(a + b + d) - c$, and this is larger than $d$, because $a + b > 0$ and $d \ge c$. So the largest number grows in each step, and one can stop as soon as it is larger than $78$. There remain $31$ different quadruples, the first one included. They contain all allowed numbers from $1$ to $77$, but not $78$.

::drills remainders

:::write whole-proof proof | Why the root disappears
Three circles touch each other in three different points, and $v_1, v_2, v_3$ are their vectors, with $\langle v_i, v_i\rangle = 1$, and $\langle v_i, v_j\rangle = -1$ for $i \ne j$. Find without looking back all vectors $u$ with $\langle u, u\rangle = 1$ and $\langle u, v_i\rangle = -1$ for $i = 1, 2, 3$. Then prove that all curvatures of the figure at the beginning are whole numbers. You may use that a vector $d$ with $\langle d, d\rangle = 1$ exists that is perpendicular to the three, and that every other such vector is a multiple of $d$.
+++ hint
One vector that satisfies the linear equations is easy to guess.
+++
Let $n = v_1 + v_2 + v_3$. Then $\langle n, v_i\rangle = 1 - 1 - 1 = -1$, and $\langle n, n\rangle = -3$. If $u$ satisfies the three linear equations, then $u - n$ is perpendicular to all $v_i$, so $u = n + td$. Then $\langle u, u\rangle = -3 + t^2$, since $\langle n, d\rangle = 0$. So $u = n \pm 2d$.

The sum of the two solutions is $2n$. The curvature is the first entry, so $k_+ + k_- = 2(k_1 + k_2 + k_3)$. At the beginning there are four circles that touch each other, with the curvatures $-1, 2, 2, 3$. Each new circle touches three circles that touch each other, and the other place next to these three is already taken by a circle of the figure. By induction the four curvatures are whole. If the circle in the other place has the curvature $k$, the new one has $2(k_1 + k_2 + k_3) - k$. So it is whole, too.
:::

:::recall guess
The curvatures of the two circles that touch all three add up to twice the sum of the three. So a new one is a whole number if the old ones are. This was your guess:
:::

If one looks for *one* place, a square root comes. If one looks for both together, it goes. The sum of the two solutions of a quadratic equation never needs a root. And here one of the two is always there already: a new circle divides its gap into three new ones, and for each of these the third circle of the old gap is the other place. The chain with the curvatures $n^2 + 2$ is a part of our figure. [There the whole numbers came from a stack of coins.](/read/dev.geo.circles.keeps.chain-of-coins)

In space there is one direction more. Then the vectors perpendicular to three given ones form a plane, and [instead of two places there is a ring of them](/read/dev.geo.circles.balls.always-six).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Separate the linear equations from the quadratic one. One solution of the linear part, plus what is perpendicular, gives all.
- If a root disturbs you, take both solutions together. Their sum has no root.
- To show that something never happens, look for what does not change. Here it is a remainder.
- That a number is not excluded does not mean that it occurs.
:::

## Problems

:::write one-more-gap proof | Three equal coins
Three coins of radius $1$ touch each other.

(a) Find the radii of the two circles that touch all three.

(b) Are the curvatures of the figure that one gets by filling all gaps whole numbers? Can one stretch the figure so that they are?
+++ hint
Use the formula with the root.
+++
(a) $k_\pm = 3 \pm 2\sqrt3$. The small one in the middle has the radius $\frac1{3 + 2\sqrt3} = \frac{2\sqrt3 - 3}3 \approx 0.155$. For the other place $3 - 2\sqrt3 \approx -0.464$, so it is a circle around the three with the radius $\frac1{2\sqrt3 - 3} = \frac{2\sqrt3 + 3}3 \approx 2.155$.

(b) No. And no stretching helps: it multiplies all curvatures by the same number, and the quotient of $3 + 2\sqrt3$ and $1$ is not rational. *In the sum of the two places the root always disappears. But only if the first four curvatures are whole does it follow that all are.*
:::

:::write fractions-circles proof | A circle over every fraction
For each fraction $\frac pq$ in lowest terms with $q \ge 1$ draw the circle with the radius $\frac1{2q^2}$ above the real line that touches the line at $\frac pq$. (A whole number $p$ is $\frac p1$. These are the *Ford circles*.)

(a) Show that two different circles of this kind never overlap, and that those of $\frac pq$ and $\frac rs$ touch exactly if $ps - qr = \pm1$.

(b) Suppose that they touch. Which circle touches both and the line, and stands between them?
+++ hint
(a) Compare the square of the distance of the centres with the square of the sum of the radii.
+++
(a) The square of the distance of the centres minus the square of the sum of the radii is
$$\begin{gathered}
\Bigl(\frac pq - \frac rs\Bigr)^2 + \Bigl(\frac1{2q^2} - \frac1{2s^2}\Bigr)^2 - \Bigl(\frac1{2q^2} + \frac1{2s^2}\Bigr)^2 \\[2pt]
= \frac{(ps - qr)^2 - 1}{q^2s^2} .
\end{gathered}$$
As the fractions are different, $ps - qr$ is a whole number other than $0$. So this is never negative, and it is $0$ exactly for $ps - qr = \pm1$.

(b) That of $\frac{p + r}{q + s}$. We have $(p + r)q - (q + s)p = rq - sp = \mp1$ and $(p + r)s - (q + s)r = ps - qr = \pm1$. So the fraction is in lowest terms, and by (a) its circle touches both. It lies between the two others. It is the only one between them. For let a circle of radius $t$ touch the line at a point strictly between the two fractions, and let it touch both circles. Then it lies above the line. And it touches them from outside: if one of two circles on the same side of a line lies in the other and both touch the line, they touch it at the same point. So by the Pythagorean theorem the points where the two touch the line are at the distance $2\sqrt{\frac t{2q^2}} = \frac{\sqrt{2t}}q$. For the other one it is $\frac{\sqrt{2t}}s$. Together this is $\bigl|\frac pq - \frac rs\bigr| = \frac1{qs}$. So $\sqrt{2t} = \frac1{q + s}$, and this fixes the radius and the point. In curvatures: $0 + 2q^2 + 2s^2 \pm 2\sqrt{4q^2s^2} = 2(q \pm s)^2$. *Here the sum of the two places is the equation $(q + s)^2 + (q - s)^2 = 2(q^2 + s^2)$.*
:::

:::write strip proof | Between two lines
Begin with two parallel lines at the distance $2$ and two circles of radius $1$ between them that touch each other. The curvatures are $0, 0, 1, 1$. Fill all gaps.

(a) Show that all curvatures are whole. Which remainders modulo $3$ can the four numbers have at the same time?

(b) Show that $2$ and $3$ never occur as a curvature, and find the first three that occur after $1$.
+++ hint
(b) Look at the remainders modulo $4$ as well.
+++
(a) As before, each new curvature is $2(k_1 + k_2 + k_3) - k$ for four numbers that are whole. At the beginning the remainders modulo $3$ are $0, 0, 1, 1$. Replacing a $0$ gives $2(0 + 1 + 1) - 0 = 4 \equiv 1$, so $0, 1, 1, 1$. Replacing a $1$ gives $2(0 + 0 + 1) - 1 = 1$. In $0, 1, 1, 1$ the $0$ is replaced by $6 \equiv 0$ and a $1$ by $2(0 + 1 + 1) - 1 = 3 \equiv 0$, so $0, 0, 1, 1$. So these are the two patterns, and the remainder $2$ never appears.

(b) So $2$ never occurs. Modulo $4$ the numbers $0, 0, 1, 1$ stay as they are: replacing a $0$ gives $2 \cdot 2 - 0 \equiv 0$, and replacing a $1$ gives $2 \cdot 1 - 1 = 1$. So $3$ has the wrong remainder modulo $4$. The remainders allowed modulo $12$ are $0, 1, 4, 9$. From $0, 0, 1, 1$ one gets $4$, from $0, 1, 1, 4$ one gets $2(0 + 1 + 4) - 1 = 9$ and $2(1 + 1 + 4) - 0 = 12$. So after $1$ come $4$, $9$ and $12$, and by the remainders none lies between them.
:::
