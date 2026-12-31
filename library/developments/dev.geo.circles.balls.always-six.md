---
id: dev.geo.circles.balls.always-six
title: How many balls fit in a ring around three balls that touch?
status: draft
commission: the reading "six-balls" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.balls.always-six/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.radii.never-a-quarter]
---

Two balls of radius $1$ touch. In the gap between them lies a ball of radius $\frac1{12}$ and touches both. [Now put a ring of balls around the three.][^ring] Each one has to touch all three and the one before it from outside, and it must not be the one that came two places before it.

[^ring]: ![ring]
  The ring around the three balls, cut by the plane halfway between the two large ones. The point below is where these touch. On the right the six vectors. The numbers are one over the radius.

Begin with a ball of radius $\frac1{24}$. The next ones have the radii $\frac1{19}, \frac19, \frac14, \frac19, \frac1{19}$, and then the ring is closed. Begin with a ball of any other radius between $\frac1{24}$ and $\frac14$. Again the seventh ball is the first one.

:::write guess line | Write your guess
Replace the small ball by another one, or take three balls of quite different sizes. How many balls does the ring have then? What does the number depend on?
:::

::live geo-circles/own-ring

For [beads between two circles](/read/dev.geo.circles.beads.four-in-a-ring) the number depends on the two circles, and most rings do not close at all. So one expects that here three sizes decide. *But whenever there is a ring, it has six balls.*

## One direction more

In the plane [there are two places for a circle or line that touches three circles, if these touch each other in three different points](/read/dev.geo.circles.radii.never-a-quarter). We repeat that argument, but in space. First we look for vectors, and later we ask which of them belong to balls.

A ball with the centre $a \in \mathbb R^3$ and the radius $s$ becomes the vector

$$v = \Bigl(\frac1s,\ \frac as,\ \frac{|a|^2 - s^2}s\Bigr), \qquad \langle v, v'\rangle = w \cdot w' - \tfrac12(km' + k'm) .$$

Only the middle entry has changed. It now has three coordinates. So these vectors lie in the space of all $(k, w, m)$, and it has dimension $5$. As before, $\langle v, v\rangle = 1$, and two balls touch from outside exactly if $\langle v, v'\rangle = -1$.

:::pause
Let $v_1, v_2, v_3$ be the vectors of three balls that touch each other from outside. We look for the vectors $u$ of a ball that touches all three. Which equations are there? Which solution of the linear ones do we know? What is the dimension of the space of vectors perpendicular to $v_1, v_2, v_3$?
+++
$\langle u, v_i\rangle = -1$ for all $i$, and $\langle u, u\rangle = 1$. The vector $n = v_1 + v_2 + v_3$ satisfies the linear equations, and $\langle n, n\rangle = -3$. The perpendicular space has the dimension $5 - 3 = 2$. *It is a plane and not a line.*
:::

So $u = n + t$, where $t$ lies in a plane $P$, and $\langle t, t\rangle = 4$. In our space of dimension $5$ there is only one minus sign, and it is used up by $n$. So on $P$ we have $\langle t, t\rangle > 0$ for $t \ne 0$, and $P$ is a plane as we know it, with angles and with the lengths $\sqrt{\langle t, t\rangle}$. *The vectors $t$ form a circle of radius $2$ in it.*

In the plane there were two points, $2d$ and $-2d$. Here there is a circle of them. So there is room for a ring.

::drills vectors

## Two neighbours

Now take two balls $u = n + t$ and $u' = n + t'$ that both touch the three, and which also touch each other.

:::pause
Which equation do we get for $t$ and $t'$? What is the angle between them in the plane $P$?
+++
$-1 = \langle n + t, n + t'\rangle = -3 + \langle t, t'\rangle$, because $t$ and $t'$ are perpendicular to $n$. So $\langle t, t'\rangle = 2$. Both have the length $2$. So the cosine of the angle is $\frac2{2 \cdot 2} = \frac12$, and *the angle is $60^\circ$*.
:::

That is the whole secret. From one ball to the next the vector turns by $60^\circ$. As the next ball must not be the one before, it always turns in the same direction. After six steps it has turned by $360^\circ$.

The sizes of the three balls appear nowhere in this calculation. They are hidden in $n$ and in the position of the plane $P$, but not in the angle.

:::atom geo.circles.six-balls | Always six
Let three balls with the radii $a, b, c$ touch each other from outside. Suppose that one can put seven balls one after the other so that each touches all three and the one before it from outside, and none is the same as the ball two places before it. Then the seventh ball is the first one, and the first six are different. Two opposite balls of the ring have together the curvature
$$2\Bigl(\frac1a + \frac1b + \frac1c\Bigr) .$$
:::

This is the theorem of Frederick Soddy, who published it in 1936 and called the six balls a *hexlet*. [A Japanese tablet of 1822 already shows six such balls with their sizes.][^walls]

[^walls]: ![walls]
  If the point where the two large balls touch goes to infinity, their surfaces become two walls, and the ring becomes six equal balls around a seventh. On the right a cut through the middle, at right angles to the walls.

:::pause
Why do two opposite balls have the sum $2(\frac1a + \frac1b + \frac1c)$?
+++
Opposite means turned by $180^\circ$. So the vectors are $n + t$ and $n - t$ with the sum $2n$. The first entry of $n$ is $\frac1a + \frac1b + \frac1c$.
:::

## The same with an inversion

There is another way to see it. *Send the point where two of the three balls touch to infinity.* Then the surfaces of these two become parallel planes, the walls. The two balls themselves [become what lies beyond the walls][^solid]. All balls that touch these two from outside become balls between the walls. The third ball touches both walls, and so does every ball of the ring. So all have the same size, half the distance of the walls. Seen from above they are equal coins, and those of the ring lie around the one in the middle.

:::pause
Why do exactly six equal coins fit around an equal one, if each touches the next?
+++
The centres of the middle coin and of two neighbours form a triangle with three sides of length $2s$. So the angle at the middle is $60^\circ$, and $360 = 6 \cdot 60$.
:::

[^solid]: Take the inversion with the centre $0$ and the radius $1$, and put $x = \frac y{|y|^2}$ into $|x - C|^2 \le s^2$. This gives $(|C|^2 - s^2)|y|^2 - 2\,C \cdot y + 1 \le 0$. If the ball has the radius $s = a$ and $0$ is on its surface, then $C = ae$ with an arrow $e$ of length $1$, and one gets $e \cdot y \ge \frac1{2a}$. This is a wall and all that lies beyond it, seen from $0$. If $0$ is outside of the ball, $D = |C| > s$, one gets the ball with the centre $\frac C{D^2 - s^2}$ and the radius $\frac s{D^2 - s^2}$.

This picture is shorter, and the vectors do more. They give all six radii.

::drills count

## The six radii

Let $x_j$ be the first entry of $t_j$. So the ball with the number $j$ has the curvature $S + x_j$ with $S = \frac1a + \frac1b + \frac1c$.

:::pause
Take a vector in a plane, turn it by $60^\circ$, and turn the result by $60^\circ$ once more in the same direction. Look at the three vectors. How can one get the middle one from the two others? What does it say about the curvatures?
+++
$t_1 = t_0 + t_2$, for the three corners of a regular hexagon. So $x_1 = x_0 + x_2$. *If one knows two neighbours, one gets all*: $x_2 = x_1 - x_0$ and so on.
:::

Our example has the curvatures $1$, $1$ and $12$, so $S = 14$. The first ball has the curvature $24$ and the second $19$. So $x_0 = 10$ and $x_1 = 5$, and we go on with $x_2 = -5$, $x_3 = -10$, $x_4 = -5$, $x_5 = 5$. The curvatures are $24, 19, 9, 4, 9, 19$.

::drills radii

## Does the ring always exist?

The theorem says: *if* one can put seven balls in a row, the ring closes after six. But are there balls at all?

:::pause
Every $t$ on the circle gives a vector $u = n + t$ with the right products. When is it the vector of a ball outside of the three, [and not of a plane or of a ball that contains them][^other]?
+++
If its first entry is positive. The first entry is $S + x$, and $x$ is the first entry of $t$. If the circle is large in this direction, $x$ can be smaller than $-S$.
:::

[^other]: Let $a_i$ be the centres and $s_i$ the radii of the three, and $u = (k, w, m)$. *If $k = 0$*, then $|w| = 1$, and $\langle u, v_i\rangle = -1$ says $w \cdot a_i = \frac m2 - s_i$. So the plane $w \cdot z = \frac m2$ touches all three. *If $k < 0$*, let $R = -\frac1k$ and $c = \frac wk$. Then $|c - a_i| = |R - s_i|$. So of this ball and each of the three one contains the other. It cannot lie in one of the three, since then it could neither contain nor lie in another one. So it contains all three. The other five first entries are positive, because $S \ge \sqrt{3\Sigma}$ (see below) and at most one of the six directions is less than $30^\circ$ away from the one with the least $x$. Such a ball with the radius $s$ has the product $-1$, $-5$ or $-7$ with $u$. If $d$ is the distance of the centres, this product is $\frac{d^2 - R^2 - s^2}{2Rs}$. It is at most $-1$, so $d \le |R - s|$, and one of the two contains the other. The ball touches the three from outside, so it cannot contain the large one. So it lies in it.

[On the circle $x$ takes the values from $-2\sqrt\Sigma$ to $2\sqrt\Sigma$][^cosine], with $\Sigma = \frac1{ab} + \frac1{bc} + \frac1{ca}$. The six values are $2\sqrt\Sigma\cos(\varphi + 60^\circ j)$.

[^cosine]: Put the centres of the three balls into the plane $z_3 = 0$. There we know [the two places $n \pm 2d$ of the plane](/read/dev.geo.circles.radii.never-a-quarter), with the first entries $S \pm 2\sqrt\Sigma$. We choose the sign of $d$ so that $n + 2d$ belongs to the plus. Then the first entry of $d$ is $\sqrt\Sigma$. In space there is one more vector that is perpendicular to the three: $e = (0, w, 0)$ with $w = (0, 0, 1)$. It has $\langle e, e\rangle = 1$ and $\langle d, e\rangle = 0$. So the circle consists of the vectors $t = 2\cos\varphi\,d + 2\sin\varphi\,e$, and their first entry is $2\sqrt\Sigma\cos\varphi$.

:::atom geo.circles.ring-exists | When there is a ring
Three balls that touch each other from outside have a ring of six balls that touch each of them and their two neighbours from outside if and only if the three are not all equally large.
:::

:::pause
Check this for three balls of radius $1$. How small can one keep the largest of the numbers $-\cos(\varphi + 60^\circ j)$?
+++
$S = 3$ and $\Sigma = 3$, so we need $3 + 2\sqrt3\cos(\varphi + 60^\circ j) > 0$, that is $\cos(\dots) > -\frac{\sqrt3}2$ for all six $j$. The six directions are $60^\circ$ apart, so one of them is at most $30^\circ$ away from the direction with the cosine $-1$. There the cosine is at most $-\cos30^\circ = -\frac{\sqrt3}2$. So at least one fails. *In the best case two of the six are parallel planes.*
:::

If the three are not equal, $S^2 > 3\Sigma$, because $S^2 - 3\Sigma$ is half the sum of the squares of the differences of the three curvatures. So $S > \sqrt3\sqrt\Sigma$. Begin with $\varphi = 30^\circ$. Then the smallest of the six curvatures is $S - \sqrt3\sqrt\Sigma > 0$, and all six are balls.

::drills exists

:::write whole-proof proof | Why always six
Let $v_1, v_2, v_3$ be the vectors of three balls that touch each other from outside. You may use that $\langle v, v\rangle = 1$ for the vector of each ball, that two balls touch from outside exactly if their product is $-1$, and that the vectors perpendicular to all three form a plane on which $\langle t, t\rangle > 0$ for $t \ne 0$. A *ring* consists of at least three different balls in a circular order. Each of them touches the three balls from outside and the next one from outside, and the last one touches the first. Prove that a ring around three balls has six members.
+++ hint
Write the vector of a ball in the ring as $v_1 + v_2 + v_3 + t$.
+++
Let $n = v_1 + v_2 + v_3$. Then $\langle n, v_i\rangle = -1$ and $\langle n, n\rangle = -3$. The vector $u_j$ of the ball with the number $j$ satisfies $\langle u_j, v_i\rangle = -1$. So $t_j = u_j - n$ lies in the plane. It is perpendicular to $n$, and so $1 = \langle u_j, u_j\rangle = -3 + \langle t_j, t_j\rangle$ gives $\langle t_j, t_j\rangle = 4$. As neighbours touch, $-1 = -3 + \langle t_j, t_{j+1}\rangle$, so $\langle t_j, t_{j+1}\rangle = 2$.

So in the plane all $t_j$ have the length $\sqrt4 = 2$, and the cosine of the angle between neighbours is $\frac24 = \frac12$. So $t_{j+1}$ is $t_j$ turned by $60^\circ$ in one of the two directions. If the direction changed, one would have $t_{j+1} = t_{j-1}$, but the balls are different. So it never changes, and $t_j$ is $t_0$ turned by $60^\circ j$. After six steps $t_0$ comes back, and not before. So there are at most six balls. And the last one touches the first, so $t_0$ must be one step after the last vector. So there are exactly six.
:::

:::recall guess
If there is a ring, it has six balls, whatever the three sizes are. The sizes decide whether there is one: for three equal balls there is none. How large the six are depends on the three sizes and on the first ball. This was your guess:
:::

Six equal coins around a seventh are the beginning of a pattern that goes on over the whole plane, with small gaps. That no other way to lay equal coins covers a larger part of the plane is true, but [much harder to prove](/atom/geo.packing.hexagonal). And in space: how many balls of radius $1$ can touch a ball of radius $1$ at the same time, if no two overlap? [The answer is $12$][^kissing], and it was proved only in the twentieth century.

[^kissing]: K. Schütte and B. L. van der Waerden, *Das Problem der dreizehn Kugeln*, Mathematische Annalen 125 (1953), pages 325 to 334. We use nothing of it here.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Repeat a good argument with one dimension more, and see what changes. Two points became a circle.
- If a number does not depend on the data, look for the quantity in which the data disappear. Here it is an angle of $60^\circ$.
- "If there is a ring, it has six balls" and "there is a ring" are two claims.
- A picture with infinity in the right place shows *why*, and the vectors tell *how large*.
:::

## Problems

:::write other-four proof | From two neighbours
Three balls touch each other and have the curvatures $2$, $3$ and $6$. Two balls with the curvatures $23$ and $17$ touch all three, and they touch each other.

(a) Go on with the rule and find the next four curvatures. What do you notice?

(b) For a vector $t$ in the plane $P$ with the length $2$ let $x$ and $x'$ be the first entries of two neighbours $t, t'$. Show that $x^2 - xx' + x'^2 = 3\Sigma$ with $\Sigma = \frac1{ab} + \frac1{bc} + \frac1{ca}$, where $a, b, c$ are the radii of the three balls, and check it for the given numbers.
+++ hint
(b) $x = 2\sqrt\Sigma\cos\theta$ and $x' = 2\sqrt\Sigma\cos(\theta + 60^\circ)$.
+++
(a) $S = 11$, so $x_0 = 12$ and $x_1 = 6$. Then $x_2 = x_1 - x_0 = -6$, $x_3 = -12$, $x_4 = -6$, $x_5 = 6$. The curvatures are $23, 17, 5, -1, 5, 17$. *The fourth one is negative.* So this is not a ball that touches from outside, but one of radius $1$ that contains the three and the other five. The six vectors close, but it is not a ring in the sense of the theorem.

(b) With $\cos(\theta + 60^\circ) = \frac12\cos\theta - \frac{\sqrt3}2\sin\theta$ one gets $x'^2 - xx' = x'(x' - x) = 4\Sigma\bigl(\frac12\cos\theta - \frac{\sqrt3}2\sin\theta\bigr)\bigl(-\frac12\cos\theta - \frac{\sqrt3}2\sin\theta\bigr) = 4\Sigma\bigl(\frac34\sin^2\theta - \frac14\cos^2\theta\bigr)$. Together with $x^2 = 4\Sigma\cos^2\theta$ this is $4\Sigma\bigl(\frac34\sin^2\theta + \frac34\cos^2\theta\bigr) = 3\Sigma$. In the example $\Sigma = 6 + 18 + 12 = 36$, and $144 - 72 + 36 = 108 = 3 \cdot 36$.
:::

:::write flat proof | The centres lie in one plane
Three balls and a ring of six around them are given. Show that the centres of the six balls lie in one plane.
+++ hint
All vectors of the ring are $n + t$ with $t$ in a plane $P$. Find a linear equation for the coordinates of $u = (k, w, m)$ in which only $k$ and $w$ appear.
+++
The vectors $n + t$ with $t \in P$ all lie in the space $U$ of dimension $3$ that is spanned by $n$ and $P$. In the space of dimension $5$ this space is given by two independent linear equations in $k$, $w_1$, $w_2$, $w_3$ and $m$. One can combine the two so that the letter $m$ disappears, and what remains is an equation $\alpha k + \beta \cdot w = 0$ that is not $0 = 0$. For a ball $k = \frac1s \ne 0$ and $w = \frac as$. Multiply by $s$, and the centre $a$ satisfies $\alpha + \beta \cdot a = 0$. If $\beta$ were $0$, then $\alpha = 0$ as well. So this is a plane. 

*The centres also lie on a conic in this plane, as the centres of beads do.* As there is a ring, the three balls are not all equal. Let $A$, $B$ be the centres of two of them with the radii $a \ne b$. A ball of the ring with the centre $z$ and the radius $r$ has $|z - A|^2 = (r + a)^2$ and $|z - B|^2 = (r + b)^2$. In the difference of the two equations $|z|^2$ and $r^2$ cancel, and so $r = \ell(z)$ with a function $\ell$ of degree at most $1$. Then $|z - A|^2 = (\ell(z) + a)^2$ is an equation of degree $2$ in the plane. It is not $0 = 0$, since along a line on which $\ell$ is constant the left side grows without a bound.
:::

:::write two-proofs proof | How one sees the size in the other picture
Three balls touch each other from outside. Two of them are $A$ and $B$, with the radii $a$ and $b$. Send the point where $A$ and $B$ touch to infinity, by an inversion with the radius $1$. Let $h$ be the distance of the two walls.

(a) Show that $h = \frac1{2a} + \frac1{2b}$.

(b) Let a ball of radius $\frac h2$ between the walls have its centre at the distance $D$ from the centre of the inversion. Show that the inversion carries it to a ball with the curvature $\frac{2D^2}h - \frac h2$, if the centre of the inversion lies outside of it.
+++ hint
(a) The surface of a ball of radius $a$ that goes through the centre of the inversion becomes a plane. How far away is it? (b) Recall what an inversion does with a radius.
+++
(a) Put the centre of the inversion at $0$. The ball $|x - C|^2 \le s^2$ becomes the set of all $y$ with $(|C|^2 - s^2)|y|^2 - 2\,C \cdot y + 1 \le 0$, since $x = \frac y{|y|^2}$. For $A$ we have $s = a$ and $C = ae$ with $|e| = 1$. So this is $e \cdot y \ge \frac1{2a}$. So the wall that comes from $A$ is at the distance $\frac1{2a}$ from the centre of the inversion, and the one that comes from $B$ at the distance $\frac1{2b}$ on the other side.

(b) For $D = |C| > s$ the same inequality says $\bigl|y - \frac C{D^2 - s^2}\bigr| \le \frac s{D^2 - s^2}$. So the ball goes to a ball of radius $\frac s{D^2 - s^2}$. With $s = \frac h2$ the curvature is $\frac{D^2 - s^2}s = \frac{2D^2}h - \frac h2$. *So a ball in the ring is small if its equal image is far away. The six images of the ring are not all equally far from the centre of the inversion.* They would be only if this centre were straight above or below the middle of the seventh ball, or in it. But it lies between the walls, so its height differs from that of the middle by less than $\frac h2$. Then it would be inside the seventh ball, and it is outside.
:::
