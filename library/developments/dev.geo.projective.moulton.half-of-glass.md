---
id: dev.geo.projective.moulton.half-of-glass
title: What do Pappus and Desargues know about numbers?
status: draft
commission: the reading "what-pappus-desargues-know-about" of the inquiry "projective" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.projective.moulton.half-of-glass/checks/
mathematics: dev.geo.projective.moulton.half-of-glass/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Fill the right half of the plane, where $x > 0$, with a strange glass. A line that falls to the right becomes [twice as steep][^glass] where it enters the glass. All other lines, the rising, the horizontal and the vertical ones, go on as if nothing were there.

Let these be the lines of our geometry, and let us forget the straight ones. We call this *the glass plane*.

[^glass]: ![glass]
  Three falling lines are bent at the glass, a rising one and a horizontal one are not.

:::pause
Which of these lines goes through $(-1, 2)$ and $(1, -1)$? Where does it enter the glass?
+++
It falls. Let it fall by $m$ on the way from $x = -1$ to $x = 0$. Then it falls by $2m$ on the way from $0$ to $1$. Together this is $3m = 3$. So $m = 1$, and the line enters the glass at $(0, 1)$.
:::

:::write guess line
Which theorem on points and lines is true in the usual plane and false in this one? Guess in one line.
:::

## Is this still a plane?

Two points still have exactly one line. If one is above the other, this is the vertical line. Otherwise look at two points with $x_1 < x_2$, and at a line that has the slope $m$ where there is no glass. On the way from $x_1$ to $x_2$ its height changes by $m(x_2 - x_1)$ if $m \ge 0$. If $m < 0$, it changes by $m$ times another positive number, in which the way through the glass counts twice. So if $m$ grows from $-\infty$ to $\infty$, then [this change grows][^slope] from $-\infty$ to $\infty$, too, and takes every value exactly once. For one $m$ it is the change that we need.

[^slope]: Let $w$ be the width of the way outside the glass and $w'$ that inside. One of them may be $0$, but not both. Then the change is $m(w + w')$ for $m \ge 0$ and $m(w + 2w')$ for $m < 0$.

Two lines that have the same slope $m$ outside the glass are the same or have no common point: one is the other, moved up or down. Two lines with different slopes meet in exactly one point, because their difference in height changes by a steady rate, on each side of the axis, and with the same sign. A vertical line meets every line that is not vertical in exactly one point, and no other vertical line. So through a point outside a line there is exactly one line that does not meet it. As in [a list of tables](/read/dev.geo.infinity.height.two-rails), we may add one point at infinity for each class of parallel lines, and one line that contains these new points, and get a projective plane: two points have one line, and two lines have one point.

:::write rules line
All rules on points and lines that we have used to define a plane are true here. How could one ever notice the glass, if one sees only which points are on which lines? Write down one idea.
:::

::drills glass

::live geo-projective/through-two

## One bend is enough

Look at the theorem of Desargues, which we have proved [with three sums](/read/dev.geo.infinity.duality.off-the-paper) in every projective space over a field. Two triangles $ABC$ and $A'B'C'$ are seen from a point $O$: three different lines through $O$ contain $A$ and $A'$, $B$ and $B'$, and $C$ and $C'$, where $O, A, A'$ are different, and also $O, B, B'$ and $O, C, C'$. Then the common points of $AB$ and $A'B'$, of $BC$ and $B'C'$, and of $CA$ and $C'A'$ lie on one line.

A figure in which all points lie to the left of the glass closes as always. So one must send a part of it into the glass, but as little as possible.

:::write bend proof | A figure on both sides
In the glass plane take the points
$$\begin{aligned} O &= (-9, 0), \\ A &= (-1, 0), & A' &= (-5, 0), \\ B &= (-3, 3), & B' &= (-5, 2), \\ C &= (-3, -3), & C' &= (-7, -1). \end{aligned}$$
Show that the two triangles are seen from $O$. Find the common points $P$ of $AB$ and $A'B'$, $Q$ of $BC$ and $B'C'$, and $R$ of $CA$ and $C'A'$. Is there a line of the glass plane that contains all three?
+++ hint
To the left of the glass you can calculate as usual. Two of the three points are there.
+++ hint
The lines $CA$ and $C'A'$ rise.
+++
All seven points lie to the left of the glass. The line $OA$ is the horizontal axis and contains $A'$. The line from $O$ with the slope $\frac12$ contains $B' = (-5, 2)$ and $B = (-3, 3)$. The line from $O$ with the slope $-\frac12$ contains $C' = (-7, -1)$ and $C = (-3, -3)$.

- The line $AB$ has the slope $-\frac32$, and $A'B'$ is vertical, $x = -5$. So $P = (-5, 6)$.
- The line $BC$ is vertical, $x = -3$, and $B'C'$ has the slope $\frac32$. So $Q = (-3, 5)$.
- The lines $CA$ and $C'A'$ have the slopes $\frac32$ and $\frac12$. They rise, so the glass does not bend them. They meet in $R = (1, 3)$, inside the glass.

The line through $P$ and $Q$ [falls][^bend], with the slope $-\frac12$. It enters the glass at the height $\frac72$ and then falls with the slope $-1$. For $x = 1$ it has the height $\frac52$, and not $3$. There is only one line through $P$ and $Q$. So no line contains $P$, $Q$ and $R$.
:::

[^bend]: ![bend]
  The line through $P$ and $Q$ is bent and misses $R$. The dashed line is the straight one.

In the usual plane the three points lie on the straight line $y = \frac72 - \frac x2$. There the figure closes. In the glass plane nine lines of the figure still contain the points that they contained before, and the tenth misses.

:::atom geo.projective.moulton | The glass plane
Take the points of $\mathbb R^2$. As lines take the vertical lines and, for all real numbers $m$ and $b$, the graphs of the functions that are $b + mx$ everywhere if $m \ge 0$, and $b + mx$ for $x \le 0$ and $b + 2mx$ for $x > 0$ if $m < 0$. This is an affine plane. The theorem of Desargues is false in it and in the projective plane that belongs to it.
:::

Forest Ray Moulton [found this plane](https://archive.org/details/sim_american-mathematical-society-transactions_1902-04_3_2) in 1902. Now think of what it means. Could one give new names $[x : y : z]$ to the points of the glass plane, with numbers from some field, so that its lines get equations $ax + by + cz = 0$? No, for then the theorem would be true. *No field has the numbers for this plane.* The bend at the axis was only our way to describe it. What one sees without any description is the figure that does not close.

::drills bend

::live geo-projective/moving-glass

## What the proof has used

So the theorem of Desargues says something about numbers. What exactly? Look at its proof again. One chooses vectors with

$$o = a + a' = b + b' = c + c' .$$

Then $a - b = b' - a'$ belongs to the first common point, $b - c$ to the second and $c - a$ to the third. The sum of these three is $0$.

:::pause
Which laws of calculation has this proof used? One law that you know from school is never needed. Which one?
+++
One adds and subtracts vectors, takes multiples, and divides by numbers different from $0$ to make the factors fit. Nowhere are two numbers multiplied and then exchanged. So $\lambda\mu = \mu\lambda$ is not needed.
:::

A *division ring* has all the rules of a field, except perhaps this one. The best known example is that of the *quaternions*. These are the numbers $a + bi + cj + dk$ with real $a, b, c, d$. Real numbers can be exchanged with all others, brackets do not matter, and

$$i^2 = j^2 = k^2 = -1, \quad ij = k, \quad ji = -k .$$

Every quaternion except $0$ [has an inverse][^inverse]. Vectors can have coordinates in a division ring. We let the numbers stand on the left, as in $\lambda(x, y) = (\lambda x, \lambda y)$. *So the theorem of Desargues holds over every division ring.* The glass plane does not even get its numbers from there. And the theorem cannot tell us whether two numbers may be exchanged.

[^inverse]: These rules give $ki = (ij)i = i(ji) = -ik = -i(ij) = j$, and in a similar way $jk = i$. So $(a + bi + cj + dk)(a - bi - cj - dk) = a^2 + b^2 + c^2 + d^2$. Divide by this real number.

There is a figure that can. It is older than the one of Desargues by more than a thousand years.

:::atom geo.plane.pappus | The figure of Pappus
Let $K$ be a division ring. Take points $A, B, C$ on one line of the plane $K^2$ through $0$, and $A', B', C'$ on another line through $0$, all different from $0$. Let $AB'$ be parallel to $BA'$, and $BC'$ parallel to $CB'$. Then $AC'$ is parallel to $CA'$ [for all such points][^pappus] if and only if $\lambda\mu = \mu\lambda$ for all $\lambda, \mu \in K$. Here a line is also parallel to itself.
:::

[^pappus]: ![pappus]
  The two pairs with full lines are parallel. Is the dashed pair parallel, too?

:::write whole-proof proof | A product, read in two orders
Prove it. A linear change of coordinates keeps lines and parallels, so you may take the two lines as the axes. Then $A = (a, 0)$, $B = (b, 0)$, $C = (c, 0)$ and $A' = (0, a')$, $B' = (0, b')$, $C' = (0, c')$.
+++ hint
The lines $AB'$ and $BA'$ are parallel if $(b, -a')$ is a multiple of $(a, -b')$. Call the factor $\lambda$. What does this say about $b$ and about $a'$?
+++ hint
Let $\mu$ be the factor of the second pair. Now express $c$ by $a$, and $a'$ by $c'$. In which order do $\lambda$ and $\mu$ stand?
+++
The line $AB'$ has the direction $(a, -b')$, and $BA'$ has the direction $(b, -a')$. They are parallel exactly if there is a number $\lambda$ with
$$b = \lambda a, \quad a' = \lambda b' .$$
In the same way $BC'$ is parallel to $CB'$ exactly if there is a number $\mu$ with
$$c = \mu b, \quad b' = \mu c' .$$
Put these together. Along the first axis we get $c = \mu\lambda\, a$, and along the second $a' = \lambda\mu\, c'$.

The lines $AC'$ and $CA'$ are parallel exactly if there is a $\nu$ with $c = \nu a$ and $a' = \nu c'$. As $a$ and $c'$ are not $0$, this $\nu$ must be $\mu\lambda$ and also $\lambda\mu$. *So the figure closes exactly if $\mu\lambda = \lambda\mu$.*

If all numbers can be exchanged, every such figure closes. Conversely, let $\lambda$ and $\mu$ be two numbers different from $0$. Begin with $a = c' = 1$ and put $b = \lambda$, $c = \mu\lambda$, $b' = \mu$ and $a' = \lambda\mu$. The two pairs of lines are parallel. If the figure closes, then $\lambda\mu = \mu\lambda$. And for $\lambda = 0$ or $\mu = 0$ this is true anyway.
:::

:::pause
Over the quaternions, write down the six points for $\lambda = i$ and $\mu = j$, beginning with $a = c' = 1$. Which are the directions of $AC'$ and $CA'$?
+++
We have $A = (1, 0)$, $B = (i, 0)$, $C = (ji, 0) = (-k, 0)$ and $C' = (0, 1)$, $B' = (0, j)$, $A' = (0, ij) = (0, k)$. So $AC'$ has the direction $(1, -1)$, and $CA'$ has the direction $(-k, -k)$, which is a multiple of $(1, 1)$. They are not parallel.
:::

One may also begin with the figures and look for the numbers. This is a longer way, and we go it [with nine card players](/read/dev.geo.affine.coordinates.nine-players). There the numbers of a plane come out of the figures of Desargues.

::drills order

::live geo-projective/two-orders

## A figure that knows one sum

Take four points of a projective plane, no three on a line. They can be paired in three ways, and each way gives a [*diagonal point*][^quad]: the common points of $ab$ and $cd$, of $ac$ and $bd$, and of $ad$ and $bc$. On a sheet of paper these three points never lie on one line, whatever you try. Is this a theorem on points and lines?

[^quad]: ![quad]
  Four points, the six lines through two of them, and the three diagonal points (light).

:::atom geo.projective.quadrilateral | The three diagonal points
Let $K$ be a field, and let $a, b, c, d$ be four points of the projective plane over $K$, no three of them on a line. The three diagonal points lie on one line if and only if $1 + 1 = 0$ in $K$.
:::

[An invertible linear map](/read/dev.geo.infinity.frames.boat-in-the-painting) carries the four points to $[1:0:0]$, $[0:1:0]$, $[0:0:1]$ and $[1:1:1]$. Now one can calculate.

:::pause
Find the three diagonal points of these four, and the determinant of the three vectors, up to its sign.
+++
The line through $[1:0:0]$ and $[0:1:0]$ is $z = 0$, and the line through $[0:0:1]$ and $[1:1:1]$ is $x = y$. They meet in $[1:1:0]$. In the same way one finds $[1:0:1]$ and $[0:1:1]$. The determinant of the rows $(1,1,0)$, $(1,0,1)$, $(0,1,1)$ is $-2$. The points lie on one line exactly if it is $0$, that is, if $1 + 1 = 0$.
:::

The theorem is also true over a division ring. In place of the determinant one uses $(1,1,0) - (1,0,1) = (0,1,-1)$. This is a multiple of $(0,1,1)$ only if $-1 = 1$.

The smallest field is $\{0, 1\}$ with $1 + 1 = 0$. Its projective plane [has seven points][^seven]. Whichever four of them you take, no three on a line, the diagonal points are the other three, and they form a line.

[^seven]: ![seven]
  The plane with seven points. Its seven lines are the three sides, the three lines through the middle, and the circle.

In the usual plane you know this figure with two points at infinity. If $a, b, d, c$ are the corners of a parallelogram in this order, then $ab$ and $cd$ are parallel, and so are $ac$ and $bd$. The third diagonal point is the common point of the diagonals $ad$ and $bc$. It is their midpoint, and to find it one divides by $1 + 1$. Over a field with $1 + 1 = 0$ the diagonals are parallel.

::drills four

## A dictionary

Each figure tests one property of the numbers, and none of them mentions a number.

| | Desargues closes | Pappus closes | diagonal points on a line |
|---|---|---|---|
| says of the numbers | they exist and form a division ring | $\lambda\mu = \mu\lambda$ | $1 + 1 = 0$ |
| the real plane | always | always | never |
| the plane over the quaternions | always | not always | never |
| the plane with seven points | always | always | always |
| the glass plane | not always | not always | not for a square |

The first entry of the first row needs [the way back](/atom/geo.coordinates.theorem): if the theorem of Desargues holds in a plane, then its points can be named by numbers from a division ring. For the glass plane and Pappus see the first problem below. For its last entry take a square to the left of the glass with horizontal and vertical sides. Two of its diagonal points are at infinity, and the third one, its centre, is not.

:::recall guess
This was your guess about the glass plane. What do you say now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Rules like "two points have one line" do not make a plane one that has numbers. The figure of Desargues decides it.
- To break a theorem, change as little as possible: nine lines keep their points, and one bend matters.
- Read a proof for what it does *not* use. It may then prove more.
- The figure of Pappus is a product, read in two orders.
- A figure can say that $1 + 1 = 0$.
:::

## Problems

:::write glass-pappus proof | Pappus in the glass
In the usual plane the theorem of Pappus also holds in this form. With $P$, $Q$ and $R$ at infinity it is the one with parallels. *Let $A, B, C$ be three different points on one line and $A', B', C'$ three different points on another, none of the six on both lines. If $AB'$ and $A'B$ meet in $P$, $BC'$ and $B'C$ in $Q$, and $CA'$ and $C'A$ in $R$, then $P$, $Q$, $R$ lie on one line.*

Take
$$\begin{aligned} A &= (-5, 0), & B &= (-1, -4), & C &= (-3, -2), \\ A' &= (-1, 1), & B' &= (-3, 3), & C' &= (-2, 2). \end{aligned}$$

1. Find $P$, $Q$ and $R$ in the glass plane.
2. Show that they lie on one line of the usual plane, but not on one of the glass plane.
3. Can you choose six points in the usual plane for which the glass changes nothing, although some lines of the figure are bent?
+++ hint
Which of the lines that you need for $P$, $Q$, $R$ fall? Where are the points that you need on them?
+++
1. The points $A, B, C$ lie on the line with the slope $-1$ through $(-5, 0)$, and $A', B', C'$ on the one with the slope $-1$ through $(-1, 1)$, all to the left of the glass. The line $AB'$ has the slope $\frac32$, and $A'B$ is vertical, so $P = (-1, 6)$. The line $BC'$ has the slope $-6$, and $B'C$ is vertical, so $Q = (-3, 8)$. The lines $CA'$ and $C'A$ rise, with the slopes $\frac32$ and $\frac23$, and meet in $R = (1, 4)$.

2. All three lie on $x + y = 5$. In the glass plane the line through $P$ and $Q$ enters the glass at the height $5$ and has the height $3$ for $x = 1$. So it does not contain $R$.

3. Yes. Take a figure of the usual plane that has a falling line and whose nine points all lie to the left of the glass, for example the one above, moved to the left by $2$. Its falling lines are bent, but only where the figure has no points.
:::

:::write no-draw proof | A game without a draw
Two players take turns. Each takes one of the seven points of the smallest projective plane that is still free. Who first has all three points of a line wins.

1. Let four of the seven points contain no line. Show that the other three points form a line.
2. Show that the game cannot end in a draw, even if both play badly.
3. Show that the player who begins can always win.
4. Now play with the $13$ points of the plane over the field with three elements, where a line has four points. Let one player have the six points $[1:0:0]$, $[0:1:0]$, $[0:0:1]$, $[1:2:0]$, $[0:1:2]$ and $[1:0:2]$, and the other one the remaining seven. Show that nobody has a line.
5. In which place does the proof of the first two parts use that $1 + 1 = 0$?
+++ hint
For the first part: no three of the four points lie on a line. What do you know about their diagonal points?
+++ hint
For the third part: suppose that the *second* player had a sure way to win. Could the first player use it?
+++
1. No three of the four points lie on a line, because a line has only three points. So they have three diagonal points. None of these is one of the four: if $a$ were on $cd$, then $a, c, d$ would lie on a line. And the three are different, since a common point of $ab$, $cd$ and of $ac$, $bd$ would be on $ab$ and $ac$, so it would be $a$. So the diagonal points are the three other points. As $1 + 1 = 0$, they lie on a line.

2. If all points are taken, the first player has four points and the second has three. If the four contain no line, then the three form one, by the first part. So somebody has a line.

3. Suppose that the second player had a sure way to win. Then the first player begins with any point, forgets it, and from now on plays as the second player would. If this way asks for the forgotten point, the first player already has it, takes any other free point, and forgets that one. A point too many never does harm. So the first player would win, too, and both cannot win. So the second player has no sure way to win. In a game that ends after at most seven moves and has no draw, one of the two players has a sure way to win. It is the first one.

4. Each of the $13$ lines $ax + by + cz = 0$ contains one of the six points. If one of $a, b, c$ is $0$, it is one of the first three. Otherwise all are $1$ or $2$, two of them are equal, and it is one of the last three. So the other player has no line. And no line has all its four points among the six. One checks this line by line. For example $x = 0$ contains $[0:1:0]$, $[0:0:1]$, $[0:1:2]$, and the fourth point $[0:1:1]$ belongs to the other player. The line $x + y + z = 0$ contains $[1:2:0]$, $[0:1:2]$, $[1:0:2]$, and the fourth point $[1:1:1]$ belongs to the other player.

5. At the end of the first part. Without $1 + 1 = 0$ the diagonal points form a triangle, as in the plane with $13$ points. The proof has also used that there are only three other points.
:::
