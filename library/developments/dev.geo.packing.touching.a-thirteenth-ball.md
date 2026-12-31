---
id: dev.geo.packing.touching.a-thirteenth-ball
title: How many balls can touch one ball?
status: draft
commission: docs/commissions/atoms-2026-12/o-touching-balls.md
mathematics: dev.geo.packing.touching.a-thirteenth-ball/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Put a coin on the table and lay equal coins around it so that they touch it. Six fit, and they fit [as if made for it][^coins]: each touches the next, and none can be shifted along the middle one by itself.

[^coins]: ![coins]
  Two neighbours and the coin in the middle form a triangle with three equal sides.

Look from the middle of the first coin to the middles of two others. The three middles form a triangle in which two sides are two radii long, and the third is at least as long, because the outer coins do not overlap. So the two directions form an angle of at least $60^\circ$. All the way round there are $360^\circ$, which is enough for six such angles. If there are six, each is exactly $60^\circ$, and this fixes the whole figure up to a turn.

::drills coins

Now take oranges in place of coins. How many equal balls can touch one ball?

In a pile of oranges each one is touched by twelve: six around it in its own layer, three above and three below. Is there room for a thirteenth?

:::write guess line
Do you believe that thirteen balls can touch one? Say in one line what makes you think so.
:::

## Room left over

:::note
*An old question.* David Gregory, who talked with Newton in Cambridge in May 1694, wrote in a notebook that thirteen fit. Most accounts give Newton the answer twelve. The first proof came in 1953, from Kurt Schütte and Bartel van der Waerden.
:::

Let the balls have the radius $1$. A ball that touches the one in the middle is known by its direction, the vector $x$ of length $1$ that points from the middle towards its centre. The centre itself is $2x$. As for the coins, two balls are free of overlap if and only if their directions $x$ and $y$ form an angle of at least $60^\circ$. The scalar product $\langle x, y\rangle$ of two vectors of length $1$ is the cosine of the angle between them, so the condition is

$$\langle x, y\rangle \le \tfrac12 .$$

The question is now about points on a sphere: how many can there be, if no two are seen from the centre under less than $60^\circ$?

In the plane we added angles all the way round. On a sphere there is no way round, but there is area. Each point has [a cap of its own][^cap], of $30^\circ$ in every direction, and the caps do not overlap. One cap covers $\frac{1 - \cos 30^\circ}2$ of the sphere, which is about $6.7$ percent. Fifteen caps would cover more than the whole sphere, and so there are at most fourteen. But fourteen caps on a sphere leave gaps, and the area does not tell how large the gaps must be.

[^cap]: ![cap]
  A cap is what one ball hides of the sky, for somebody who sits at the centre.

Twelve caps cover four fifths of the sphere. The last fifth lies scattered between them. To collect more of it in one place, one would have to move the twelve balls. And they can be moved. For a number $t$ between $1$ and $\sqrt3$ let twelve balls lie in the directions of

$$(0, \pm1, \pm t), \quad (\pm t, 0, \pm1), \quad (\pm1, \pm t, 0) .$$

For $t = 1$ this is the pile of oranges. The vectors all have the length $\sqrt{1 + t^2}$. So the directions of $(0, 1, t)$ and $(t, 0, 1)$ have the first of the following scalar products, and those of $(0, 1, t)$ and $(0, -1, t)$ the second. No other two are closer.

$$\frac{t}{1 + t^2} \qquad\text{and}\qquad \frac{t^2 - 1}{1 + t^2} .$$

The first is at most $\frac12$ because $(t - 1)^2 \ge 0$, and the second because $t^2 \le 3$. So the balls roll over the middle one without ever running into each other. As soon as $t > 1$, and as long as $t < \sqrt3$, no outer ball touches another, and each has some freedom of its own.

::live geo-packing/balls show=loosen

On the way, at $t = \frac{1 + \sqrt5}2$, the balls lie at the twelve corners of an icosahedron, and any two of them are more than $63^\circ$ apart. The coins had one position. The balls have endlessly many.

:::atom geo.packing.false-twelve-one-way | Do twelve balls lie in one way only?
Any two arrangements of twelve balls that touch one ball in space are carried into each other by a rotation or a reflection.
:::

So why should a thirteenth not fit, if one pushes all the others cleverly aside? Try it.

::live geo-packing/balls show=thirteen

::drills caps

However one pushes, some angle seems to stay below $60^\circ$. But not to succeed is no proof, and there are infinitely many arrangements to try. We need a reason that speaks of all of them at once.

## A score for every pair

Take any points $x_1, \dots, x_N$ on the sphere, and add up the scalar products of all pairs, each point also paired with itself. The sum cannot be negative, wherever the points lie, because it is the square of a length:

$$\sum_{i,j} \langle x_i, x_j\rangle = \Bigl|\sum_i x_i\Bigr|^2 \ge 0 .$$

This is already a small obstacle to crowding. The products of neighbours are large, those of opposite points are negative, and there cannot be too many negative ones.

There are other sums of this kind. Take $\langle x_i, x_j\rangle^2 - \frac13$ for every pair. To see that these numbers too have a sum that is not negative, form the $3 \times 3$ matrix $M = \sum_i x_i x_i^{\mathsf T}$. The sum of the squares of its nine entries is $\sum_{i,j}\langle x_i, x_j\rangle^2$, and its diagonal has the sum $N$. Three numbers with the sum $N$ have squares that add up to [at least][^three] $\frac{N^2}3$, and the squares of the other six entries can only add to this. So $\sum_{i,j}\langle x_i, x_j\rangle^2 \ge \frac{N^2}3$, and this is what we wanted, because there are $N^2$ pairs.

[^three]: For three numbers $a, b, c$ the difference $3(a^2 + b^2 + c^2) - (a + b + c)^2$ is $(a - b)^2 + (b - c)^2 + (c - a)^2$.

These two are the beginning of a list. For every degree $k$ there is a polynomial $P_k$ with $P_k(1) = 1$ whose sum over all pairs is never negative, for any points on the sphere. The list begins with

$$\begin{aligned} P_0 &= 1, & P_2 &= \tfrac12(3t^2 - 1), \\ P_1 &= t, & P_3 &= \tfrac12(5t^3 - 3t) . \end{aligned}$$

Up to a factor, $P_2$ is our $t^2 - \frac13$. These are the polynomials that Legendre found when he studied gravitation. That [all of them have this property](/atom/geo.packing.positive-polynomials) is seen by writing each sum as a sum of squares, as we did for $P_1$.

Now mix them. Let $f = c_0 + c_1P_1 + c_2P_2 + \cdots + c_mP_m$ with coefficients that are not negative, and with $c_0 > 0$. We read $f(\langle x, y\rangle)$ as a score for the pair $x, y$. Since $P_0 = 1$ alone contributes $c_0$ for each of the $N^2$ pairs, and the others contribute nothing negative,

$$\sum_{i,j} f(\langle x_i, x_j\rangle) \ge c_0N^2 .$$

The total score is large. Suppose in addition that $f(t) \le 0$ for $-1 \le t \le \frac12$. Then no pair of different balls has a positive score, and only the $N$ pairs of a ball with itself count for something. They have the score $f(1)$ each, and so the total is at most $N f(1)$.

:::atom geo.packing.delsarte | Delsarte’s bound
Suppose that $f = \sum c_kP_k$ with $c_0 > 0$ and all $c_k \ge 0$, and that $f(t) \le 0$ for $-1 \le t \le \frac12$. Then the number $N$ of balls that touch one ball in space satisfies

$$N \le \frac{f(1)}{c_0} .$$
:::

One polynomial speaks about all arrangements together. For example, [this one][^thirteen] will do:

$$f(t) = (2t - 1)(3t + 1)^2(9t + 8)^2 .$$

[^thirteen]: ![thirteen]
  The square factors let the curve touch zero from below. It becomes positive only to the right of $\frac12$.

Its signs can be read off. Written with the polynomials $P_k$, it is

$$\begin{aligned} 348 &+ \tfrac{6866}7P_1 + 1310P_2 \\ &+ 1152P_3 + 648P_4 + \tfrac{1296}7P_5 . \end{aligned}$$

All coefficients are positive, and $\frac{f(1)}{c_0} = \frac{4624}{348} = 13.28\dots$ So at most thirteen balls touch one. The area gave fourteen.

::drills scores

## Why it never says twelve

One ball too many. Shall we look for a better polynomial?

Suppose there were one with $\frac{f(1)}{c_0} = 12$ exactly. Put twelve balls round one, in any way that is possible. Then

$$12^2c_0 \le \sum_{i,j} f(\langle x_i, x_j\rangle) \le 12f(1) = 12^2c_0 .$$

The two ends are equal, so nothing was lost on the way. But we left out the scores of all pairs of different balls, and none of them is positive. So every one of them is $0$.

:::pause
Remember the balls that roll. What does this say about $f$?
+++
While the twelve balls move from the pile of oranges on, the scalar product $\frac t{1 + t^2}$ takes all values from $\frac12$ down to $\frac{\sqrt3}4$. Each of them would be a zero of $f$. A polynomial with infinitely many zeros is $0$, and then $c_0$ is $0$ too.
:::

Every value that a scalar product takes while the balls roll would have to be a zero of $f$, and these are too many. So the method can never give twelve, for the very reason that twelve balls have room to move. Nor does it come close enough. One can show that $\frac{f(1)}{c_0} \ge \frac{521}{40}$ for [every polynomial that is allowed](/atom/geo.packing.delsarte-space), and this is a little more than $13$. Delsarte’s bound lets a thirteenth ball pass, whatever we do.

:::atom geo.packing.false-delsarte-exact | Is the bound always exact?
For every dimension from three on and every smallest angle, some polynomial gives in Delsarte’s bound the greatest possible number of points itself.
:::

## Look behind you

What did we ask of $f$ that we did not need? It should give no positive score to any two different balls. This is a condition for each pair by itself. But the balls that one ball sees are not independent of each other. Where one of them lies, no other can lie.

Sit on one of the balls and look at the place exactly opposite, on the other side of the middle. Only a few balls can lie [near that place][^near].

[^near]: ![near]
  Seen from above the place. Of four directions round a point, some two form at most a right angle.

At most three balls are closer to it than $45^\circ$. For suppose there were four, and call the place $p$. Seen from $p$ they lie in four directions, and since these go once round, some two of them form an angle $\varphi$ of at most $90^\circ$. Let $\alpha$ and $\beta$ be the distances of these two balls from $p$, measured as angles. Then their directions are $\cos\alpha\,p + \sin\alpha\,u$ and $\cos\beta\,p + \sin\beta\,v$, where $u$ and $v$ have the length $1$, are perpendicular to $p$ and form the angle $\varphi$. So the scalar product is

$$\begin{aligned} &\cos\alpha\cos\beta + \sin\alpha\sin\beta\cos\varphi \\ &\qquad\ge \cos\alpha\cos\beta \\ &\qquad> \tfrac1{\sqrt2}\cdot\tfrac1{\sqrt2} = \tfrac12 , \end{aligned}$$

and so they overlap. (If one of them lies at $p$ itself, the scalar product is the cosine of the distance of the other, and that is even larger.)

So let us allow the score to be positive in this zone, for scalar products below $-\frac1{\sqrt2}$. At most three balls can profit from it. In return we get more freedom in the choice of the polynomial. The idea is due to Oleg Musin, and here is a polynomial that uses it:

$$\begin{aligned} F = 105 &+ 186P_1 + 368P_2 \\ &+ 182P_3 + 209P_4 + 45P_9 . \end{aligned}$$

All coefficients are positive, so the scores of all pairs add up to at least $105N^2$. For scalar products from $-\frac1{\sqrt2}$ to $\frac12$ the score is negative. A ball with itself has the score $F(1)$, which is the sum of the coefficients, $1095$. And the balls behind?

- One ball behind has a score below $270$.
- Two balls behind cannot both be close to $p$, for they are $60^\circ$ apart. If one is at the distance $20^\circ$, the other is at least at $40^\circ$. If they are equally far, both are at least at $30^\circ$. Away from $p$ the score falls quickly, and together they stay below $270$.
- Three balls behind are pressed even further outward, and [the three together](/atom/geo.packing.space-polynomial) stay below $270$ as well.

The number of balls grows, their scores shrink, and the sum never reaches $270$. The curve of $F$ was chosen so that this comes out. To check it for two and three balls one puts [a parabola above the curve](/atom/geo.packing.three-near-a-pole), and for a parabola only a few extreme positions have to be tried.

Write the scores of all pairs into a square table, with one row for each ball. If no two balls overlap, then every row adds up to less than $1095 + 270$. Now look at this number:

$$1095 + 270 = 1365 = 13 \cdot 105 .$$

There are $N$ rows. Together they are less than $13 \cdot 105 \cdot N$, and they are at least $105N^2$. So $N < 13$.

:::atom geo.packing.twelve-in-space | At most twelve
At most twelve balls without overlap can touch an equal ball in space, and twelve can.
:::

::live geo-packing/scores

You can watch the proof at work. Thirteen balls would need rows with an average of at least $13 \cdot 105$, and as long as no two balls overlap, no row gets that far. For twelve balls the rows need an average of at least $12 \cdot 105 = 1260$, and this is possible. For the icosahedron the sums of $P_1$, $P_2$, $P_3$, $P_4$ and $P_9$ over all pairs are $0$, and every row is exactly $1260$.

:::recall guess
This was your guess. Did you think of the space that is left over, or of a reason why it cannot be used?
:::

::drills behind

## No freedom at all

In space we needed a second argument, because twelve balls can be moved. Is there a dimension in which they cannot?

In eight dimensions a point has eight coordinates, and lengths, scalar products and balls are defined as before. Two balls that touch the one in the middle are free of overlap if and only if $\langle x, y\rangle \le \frac12$. Take all vectors of these two kinds:

- two coordinates are $1$ or $-1$, and the other six are $0$: there are $\binom82 \cdot 4 = 112$ of them;
- all eight coordinates are $\frac12$ or $-\frac12$, with an even number of minus signs: there are $2^7 = 128$.

All these $240$ vectors have the length $\sqrt2$, and the scalar product of any two of them is a whole number. For two different ones it is less than $2$, and so it is at most $1$. Divided by $\sqrt2$ they become directions, and the scalar products become at most $\frac12$. So $240$ balls touch one ball.

For the bound we need the polynomials $P_k$ of dimension eight. They are others than in space: $P_2$ is $\frac17(8t^2 - 1)$, since now the trace is divided among eight squares. But they have the same property. And here there is a polynomial whose coefficients are positive and for which nothing is lost:

$$f(t) = (t + 1)\left(t + \tfrac12\right)^2t^2\left(t - \tfrac12\right) .$$

It has $f(1) = \frac94$ and $c_0 = \frac3{320}$, and the quotient is $240$. [Two hundred and forty](/atom/geo.packing.delsarte) is the greatest number. Now we use the argument again that spoiled our hopes in space. Take *any* $240$ balls that touch one. The bound is attained, so every pair of different balls has the score $0$, and every scalar product is a zero of $f$:

$$-1, \qquad -\tfrac12, \qquad 0, \qquad \tfrac12 .$$

:::figure eight
What the ball in the direction of $(1, 1, 0, 0, 0, 0, 0, 0)$ sees of the others. The score is never positive to the left of $60^\circ$, and all $239$ other balls stand at places where it is zero.
:::

We have asked only that no two balls overlap. The answer is that only four angles occur at all: $60^\circ$, $90^\circ$, $120^\circ$ and $180^\circ$. While balls move, the angles between them change without jumps. So here none of them can change, and the balls can only move together, as one rigid body.

::drills zeros

This leaves the question whether there are several rigid arrangements. Multiply the $240$ directions by $\sqrt2$, so that they become as long as the vectors of the example. All scalar products are now among $2, 1, 0, -1, -2$. Whole numbers are a strong condition. If $\alpha$ and $\beta$ are two of the vectors, then the mirror image of $\beta$ in the hyperplane perpendicular to $\alpha$ is $\beta - \langle\beta, \alpha\rangle\alpha$, a combination of the two with whole coefficients.

:::pause
Why must this mirror image be one of the $240$ vectors again?
+++
It has the length $\sqrt2$, and its scalar products with the $240$ vectors are whole numbers. If it were not one of them, each of these scalar products would be less than $2$, so at most $1$. Then it would give one more ball, the $241$st, that touches the middle one and overlaps none of the others. There is no room for it.
:::

So the $240$ vectors form a finite system that is carried into itself by the mirror of each of its members, and all their scalar products are whole numbers. Such systems are examples of *root systems*, and [all root systems are known](/atom/grp.root-systems.classification). Every one of them is made of pieces that are perpendicular to each other and cannot be divided further. If all vectors have one length, then a piece that spans $r \le 8$ dimensions has at most $30r$ vectors, and [only one piece reaches this number](/atom/geo.packing.eight-unique): the system $E_8$, for $r = 8$. The dimensions of our pieces add up to at most $8$, and their vectors to $240 = 30 \cdot 8$. So no piece may have less than its share. There is only one, and it is $E_8$, the example from which we started.

:::atom geo.packing.eight-unique | One way only
Any $240$ balls without overlap that touch an equal ball in eight dimensions lie as the $240$ vectors of $E_8$ do. Two such arrangements are carried into each other by rotations and reflections.
:::

So eight dimensions are like the table with the coins, and not like the pile of oranges. But one thing is different from the coins. The coins leave no gap in the circle round the middle one, while the caps of the $240$ balls cover less than a third of their sphere. In space four fifths are covered, and every ball can be loosened. In dimension eight more than two thirds are free, and nothing can be.

:::note
*Say why, not only that.* The bound is a chain of two inequalities. For each of them say what is thrown away.
:::

:::write whole-proof proof | The bound, with nothing in front of you
Let $f = \sum c_kP_k$ with $c_0 > 0$ and all $c_k \ge 0$, and let $f(t) \le 0$ for $-1 \le t \le \frac12$. Show that at most $\frac{f(1)}{c_0}$ balls touch one. You may use that the sums of $P_k$ over all pairs are not negative. Then say what follows for the arrangement if this number is attained.
+++ hint
Add up $f(\langle x_i, x_j\rangle)$ over all pairs, also over the pairs of a ball with itself. Estimate the sum from below and from above.
+++
Let $x_1, \dots, x_N$ be the directions, and let $S = \sum_{i,j} f(\langle x_i, x_j\rangle)$. Since $P_0 = 1$, the part with $c_0$ contributes $c_0N^2$. The parts with $c_k$ for $k \ge 1$ contribute nothing negative, so $S \ge c_0N^2$. For $i \ne j$ the scalar product is at most $\frac12$, so its score is at most $0$. The $N$ pairs with $i = j$ have the score $f(1)$. So $S \le Nf(1)$. If $N \ge 1$, division by $c_0N$ gives the bound.

If $N = \frac{f(1)}{c_0}$, then both estimates are equalities. So $f(\langle x_i, x_j\rangle) = 0$ for all $i \ne j$, and for each $k \ge 1$ with $c_k > 0$ the sum of $P_k$ over all pairs is $0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To exclude all arrangements at once, find a quantity that every arrangement must keep large and that a crowded one makes small.
- When an estimate comes out exactly, look at what it threw away. All of it was zero, and this often says how the thing must look.
- When a thing can still be moved so that its angles change, a bound of this kind cannot be exact for it.
- If a condition for each pair by itself is too weak, ask how many pairs can be bad at the same time.
- Room that is left over is not room for one more.
:::

## Problems

:::write right-angles proof | At least a right angle
Points lie on the sphere in space such that any two are at least $90^\circ$ apart. Use the score $f(t) = t(t + 1)$ to show that there are at most six. Which arrangements have six?
+++ hint
Write $t^2$ with $P_2$ and $P_0$.
+++
We have $t^2 = \frac13 + \frac23P_2$, so $f = \frac13 + P_1 + \frac23P_2$, with positive coefficients. For $-1 \le t \le 0$ we have $f(t) \le 0$. As in the proof of the bound, there are at most $\frac{f(1)}{1/3} = 6$ points. If there are six, every scalar product of two different points is a zero of $f$, so it is $0$ or $-1$. A point has only one opposite point, and in space at most three directions are perpendicular to each other. So the six points are three pairs of opposite points on three perpendicular axes, the corners of an octahedron. Up to a rotation there is only one way.
:::

:::write widest proof | As far apart as possible
Let $u = \frac1{\sqrt5}$. The twelve corners of an icosahedron have scalar products $u$, $-u$ and $-1$. Show that twelve points on the sphere can never be further apart: among any twelve, some two have a scalar product of at least $u$. Use $f(t) = (t - u)(t + u)^2(t + 1)$, and that its coefficients $c_0, \dots, c_4$ are positive.
+++ hint
The coefficient $c_0$ is the average of $f$ over the numbers from $-1$ to $1$.
+++ hint
If all products were less than $u$, what would each of them have to be? Then add up the products of one point with all twelve.
+++
Since $u^2 = \frac15$, we have $f(t) = \left(t^2 - \frac15\right)\left(t^2 + (1 + u)t + u\right)$. The averages of $t^4$ and $t^2$ from $-1$ to $1$ are $\frac15$ and $\frac13$, and those of $t^3$ and $t$ are $0$. So $c_0 = \frac15 + \left(u - \frac15\right)\frac13 - \frac u5 = \frac2{15}(1 + u)$. And $f(1) = \frac45 \cdot 2(1 + u)$. So $\frac{f(1)}{c_0} = 12$.

Suppose that twelve points have all scalar products below $u$. There $f$ is not positive, and the bound is attained. So each product is a zero of $f$ below $u$, that is $-u$ or $-1$, and is negative. And since $c_1 > 0$, the sum of all scalar products is $0$. So $\bigl|\sum x_i\bigr|^2 = 0$, and the products of $x_1$ with all twelve points add up to $0$. But they add up to at most $1 - 11u$, which is negative. This is a contradiction.
:::
