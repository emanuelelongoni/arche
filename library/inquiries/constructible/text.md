title: Every drawing has a twin
question: What can be drawn with a ruler and a compass?
design: constructible
needs: coordinates in the plane, equations of lines and circles, sine and cosine; polynomials and division with remainder; complex numbers and calculating with remainders from the fifth chapter on
colour: #1f6470
form: chapters

# Half way
@ What can a ruler do alone?

Two points $A$ and $B$ on a sheet of paper, and a ruler without marks. Find the point half way between them.

You may join two marks by a line, as long as you like. Where two lines cross, there is a new mark. If you need further points to begin with, you get them, but you cannot choose where they lie. Somebody else puts them down for you.

:::piece ruler
:::

*Press two marks to join them.* The ring shows where you want to arrive. Try it for a few minutes without the parallel. Then switch the parallel on and try again.

:::try parallel
With a line parallel to $AB$ it can be done, wherever the point $P$ lies. Find out how, and prove that your way leads exactly to the middle.
+++ A hint
Join $P$ with $A$ and with $B$. These lines meet the parallel in two points $C$ and $D$. There are only two marks that you have not joined with everything yet.
+++ Another hint
Stretch the plane from $P$, until $CD$ becomes $AB$. Where does the middle of $CD$ go? Then do the same from the point $Q$ in which $AD$ and $BC$ cross.
+++ Ours
Let $PA$ and $PB$ meet the parallel in $C$ and $D$, let $AD$ and $BC$ cross in $Q$, and draw $PQ$. It meets $AB$ in the middle.

Let $N$ be the middle of $CD$ and $M$ the middle of $AB$. A stretch from $P$ carries $C$ to $A$ and $D$ to $B$, because $CD$ and $AB$ are parallel. So it carries $N$ to $M$, and $P, N, M$ lie on one line. A stretch from $Q$, this time with a half turn, carries $C$ to $B$ and $D$ to $A$, so it also carries $N$ to $M$, and $Q, N, M$ lie on one line. Both are the line $NM$, so it is $PQ$.
:::

:::answer 0
Without the parallel you have probably come close to the middle and never met it. Now think of a compass as well, with which one can draw circles. **What can be drawn with a ruler and a compass?** Name something that you believe to be impossible, and say how you would convince somebody.
:::

## A photograph

Why should it be impossible? One may have tried a hundred ways and missed the hundred and first.

Take a photograph of a floor, from the side. Lines are lines in the photograph, and crossings are crossings. A drawing made with the ruler alone is again a drawing made with the ruler. But the middle of the edge of the floor is not in the middle of the edge in the photograph: the far half looks shorter. So a ruler, which knows nothing but lines and crossings, cannot know what "half way" means.

This is nearly a proof. The gap is in the points that somebody else puts down. In the photograph they lie elsewhere, and what if the construction was allowed to depend on where they lie? A famous argument of the same kind, about the centre of a circle, was told for decades with this gap in it. We close it by giving the other person a plan.

## A world without the middle

Let $C$ be the first point that is put down outside the line $AB$. Hang weights into the three corners: $x$ into $A$, $y$ into $B$, $z$ into $C$. They balance in the point
$$\frac{xA + yB + zC}{x + y + z} .$$
Weights may be negative, but their sum must not be $0$. *Each point of the plane is the balance point of some weights*, and the weights are fixed up to a common factor. The points of a line are those whose weights satisfy one equation $ux + vy + wz = 0$. The middle of $AB$ belongs to the weights $1, 1, 0$.

Now the other person decides to put down only points with weights of the form
$$x, \quad \sqrt2\,y, \quad z \qquad (x, y, z \text{ fractions}).$$
Let us call these points the *world* of the other person.

:::try weights
Show that a ruler cannot leave this world: if two lines each pass through two points of the world, and they cross, then the crossing belongs to the world. Do $A$ and $B$ belong to it? Does the middle?
+++ A hint
Describe a point of the world by the three fractions $x, y, z$. What does the equation of a line through two such points look like?
+++ Another hint
Two equations $ux + vy + wz = 0$ with fractions as coefficients can be solved without leaving the fractions.
+++ Ours
The balance point of $x, \sqrt2\,y, z$ is described by $(x, y, z)$, up to a common factor. An equation for its weights is also an equation $ux + vy + wz = 0$ for $(x, y, z)$, with other coefficients. If the line passes through two points with fractions $(x, y, z)$ and $(x', y', z')$, one finds $u, v, w$ from two linear equations, and they can be chosen as fractions. Two different lines give two such equations, and their common solution is again a triple of fractions, unique up to a factor. If the lines cross, the crossing has these weights. So it belongs to the world.

$A$ is $(1, 0, 0)$ and $B$ is $(0, 1, 0)$. The middle needs $z = 0$ and equal weights $x = \sqrt2\,y$, with $x$ not $0$. Then $\sqrt2 = \frac xy$ would be a fraction, and it is not.
:::

There are points of this world in every spot of the paper, however small, since fractions lie everywhere. So whatever region you name for your next point, the other person can serve you from the world. You never leave it, and the middle is not in it.

:::law A ruler alone cannot halve
Let $A$ and $B$ be two different points. There is no construction with a ruler alone that reaches the middle of $AB$ for every position of the further points.
:::

It was not enough to say that all ways fail. We found something that *all ways have in common*: a world that contains the beginning, that no stroke can leave, and in which the goal is missing.

:::read R:dev.geo.affine.ceva.masses-and-water | When do three lines meet, and what if they are parallel?
Weights in the corners of a triangle find crossings without any drawing. There they are used for a hundred other things.
:::

:::found
- A figure that halves a segment, if a parallel is given
- To show that something cannot be drawn: a world that no stroke can leave, without the goal in it
- One such world, made with $\sqrt2$, that keeps a ruler away from the middle
:::

# One root for each stroke
@ What does a compass add?

Now take the compass. Mark two points and call them $(0, 0)$ and $(1, 0)$. From here on nobody has to put down points for you. The rules are: draw the line through two marks. Draw the circle round a mark that passes through another mark. Where two different figures meet, there are new marks. Do this finitely many times.

A number $z$ is called *reachable* if one can mark the point $(z, 0)$ in this way.

With two circles of the same size round $A$ and $B$ one gets the line that halves $AB$ at a right angle. So halves are no problem any more, and neither are right angles. From right angles one gets parallels, and with parallels one can calculate.

:::try calculate
Let $a$ and $b$ be reachable. Find $a + b$, $a - b$, $ab$ and, if $a \neq 0$, $\frac1a$ by drawing. You may use upright and level lines through any mark, and parallels to any line through any mark.
+++ A hint
Draw the line from $(0, 1)$ to $(a, 0)$. What does its parallel through $(0, b)$ do on the level axis?
+++ Ours
With a circle round $(0,0)$ one carries $(a, 0)$ to $(0, a)$ and to $(-a, 0)$. So signs are no problem, and we have both axes. If $a$ or $b$ is $0$, there is nothing to do.

**Product.** The line from $(0, 1)$ to $(a, 0)$ goes $a$ to the right while it falls by $1$. Its parallel through $(0, b)$ goes $ab$ to the right while it falls by $b$. So it meets the axis in $(ab, 0)$.

**Inverse.** The parallel to the same line through $(1, 0)$ meets the upright axis in $(0, \frac1a)$.

**Sum.** The upright line through $(a, 0)$ and the level line through $(0, 1)$ cross in $(a, 1)$. Draw the parallel to the line from $(0, 1)$ to $(b, 0)$ through $(a, 1)$. It meets the axis in $(a + b, 0)$. With $-b$ one gets $a - b$.
:::

So all fractions are reachable. A set of real numbers that contains $1$ and in which one can add, subtract, multiply and divide (not by $0$) without leaving it is called a *field*. The fractions are a field, $\mathbb Q$. The reachable numbers are one too. If the ruler and the compass could do nothing else, we should be back in a narrow world.

## An equation in a circle

:::piece circle
:::

*Pull the point.* The circle always has the segment from $(0, 1)$ to your point as its diameter. Bring the two crossings with the level axis to $2$ and $3$. Then find a circle that misses the axis.

:::try carlyle
Which equation is solved by the crossings, if your point is $(s, p)$? Prove it.
+++ A hint
A point lies on a circle with a given diameter exactly if it sees the two ends of the diameter at a right angle, or is one of them.
+++ Ours
Let $(x, 0)$ be a crossing. The arrows from it to $(0, 1)$ and to $(s, p)$ are $(-x, 1)$ and $(s - x, p)$. They are perpendicular exactly if $-x(s - x) + p = 0$, that is
$$x^2 - sx + p = 0 .$$
So $s$ is the sum of the solutions and $p$ is their product. For $s = 5$, $p = 6$ one gets $2$ and $3$. If $s^2 < 4p$, there is no real solution, and the circle misses the axis.
:::

A book of John Leslie on geometry, in its edition of 1817, credits this circle to Thomas Carlyle, who had been his student and later became famous as a writer. One stroke of the compass solves a quadratic equation. In particular, for $s = 0$ and $p = -a$ it finds $\pm\sqrt a$ for every reachable $a > 0$.

## Nothing else

So one can add, subtract, multiply, divide and take square roots of positive numbers, as often as one likes, also one root inside another. Can one do more? Two circles are described by two equations of degree two. Together they could be worth more than one line and one circle.

:::try twocircles
Let two circles have equations $x^2 + y^2 + ax + by + c = 0$ and $x^2 + y^2 + a'x + b'y + c' = 0$ with coefficients in a field $F$. Show that their common points need only *one* square root of a number of $F$.
+++ A hint
Do nothing with the equations but subtract them.
+++ Ours
The difference is $(a - a')x + (b - b')y + (c - c') = 0$. If the circles are different and have a common point, then $a \neq a'$ or $b \neq b'$, so this is a line with coefficients in $F$, and the common points of the circles are those of this line with the first circle.

From the equation of the line one of the coordinates can be expressed by the other. Put it into the equation of the circle. This gives a quadratic equation with coefficients in $F$ for one number, and its solutions need one square root $\sqrt d$ with $d$ in $F$. The other coordinate is calculated from it.
:::

:::try parabolas
Curves of degree two are not harmless in general. Where do the parabolas $y = x^2$ and $y^2 = 2x$ meet? Why does the trick with the subtraction not help?
+++ Ours
From $x^4 = 2x$ one gets $x = 0$ or $x^3 = 2$. So they meet in $(0, 0)$ and in $(\sqrt[3]2, \sqrt[3]4)$. This is a cube root. In the equations of two circles the squares are the same, $x^2 + y^2$, and they cancel. In these two equations they are different.
:::

Let $F$ be a field, and let $d > 0$ be a number of $F$ that is not the square of a number of $F$. Write $F(\sqrt d)$ for the set of all numbers $p + q\sqrt d$ with $p$ and $q$ in $F$. It is a field again. For sums and products this is clear, and one divides like this:
$$\frac1{p + q\sqrt d} = \frac{p - q\sqrt d}{p^2 - q^2d} .$$
The number below is not $0$ unless $p = q = 0$, because $d$ is not a square in $F$.

:::law What can be reached
A number is reachable exactly if it lies in the last of finitely many fields
$$\mathbb Q = F_0,\quad F_1 = F_0(\sqrt{d_0}),\quad F_2 = F_1(\sqrt{d_1}),\quad \dots,\quad F_r ,$$
where each $d_i$ is a positive number of $F_i$ that is not a square in $F_i$.
:::

*Proof.* Everything in these fields is reached by calculating and by the circle of Carlyle. Conversely, follow a drawing. At the beginning the coordinates of the marks are $0$ and $1$. If all marks have coordinates in a field $F$, then the lines and circles that one draws have coefficients in $F$. Two lines cross in a point with coordinates in $F$. A line and a circle, or two circles, need at most one square root $\sqrt d$ with $d$ in $F$, and $d \ge 0$ since the point is there. If $\sqrt d$ is not in $F$ already, one climbs to $F(\sqrt d)$. $\square$

Let us call such a row of fields a *staircase* with $r$ steps. Each stroke climbs at most one step.

:::answer 1
Now we know what the strokes can do. **What can be drawn with a ruler and a compass?** Is $\sqrt[3]2$ out of reach? It is not *written* with square roots. Could it be equal to some long expression with square roots all the same?
:::

:::found
- Ruler and compass calculate, and one circle solves a quadratic equation
- Two circles are worth no more than a line and a circle, because their squares cancel
- The reachable numbers are those on a staircase of square roots
:::

# The twin
@ What does a drawing not know?

A regular pentagon, please, with one corner at $(1, 0)$ and its centre at $(0, 0)$. The first coordinate of the next corner is $\cos 72° = \frac{\sqrt5 - 1}4$, so one square root is enough for it. The instructions are short. *Go through them step by step, and look at both pictures.*

:::piece twin
:::

Each sentence of the instructions is true for both pictures. Only once, in the second step, is there something to choose: the circle meets the axis in *two* points. On the left somebody took one of them and on the right the other. From then on both drawings were continued faithfully. One became a pentagon, and the other a star.

On the left stands $\sqrt5$, and on the right $-\sqrt5$. The first number is $\frac{\sqrt5 - 1}2$ and the second $\frac{-\sqrt5 - 1}2$. *What does an equation know about the difference?*

:::try rules
Let $F$ be a field, and let $\sqrt d$ be a new number as before. The *twin* of $z = p + q\sqrt d$ is $\bar z = p - q\sqrt d$. Show that the twin of a sum is the sum of the twins, and the same for products. Why is it important that $\sqrt d$ does not lie in $F$?
+++ Ours
For sums it is clear. For products,
$$(p + q\sqrt d)(s + t\sqrt d) = (ps + qtd) + (pt + qs)\sqrt d ,$$
and with $-\sqrt d$ in the place of $\sqrt d$ all goes in the same way, because only $(\sqrt d)^2 = d$ was used, and also $(-\sqrt d)^2 = d$.

If $\sqrt d$ were in $F$, a number could be written in several ways as $p + q\sqrt d$, and nobody could say what its twin is. As $\sqrt d$ is not in $F$, there is only one way: from $p + q\sqrt d = p' + q'\sqrt d$ with $q \neq q'$ one could calculate $\sqrt d$ in $F$.
:::

So if one makes a calculation with numbers of $F(\sqrt d)$, one can make the same calculation with the twins, and the result is the twin of the result. The numbers of $F$ are their own twins. This has a consequence that we shall use again and again.

:::law Equations cannot tell twins apart
If a number $z$ of $F(\sqrt d)$ solves an equation with coefficients in $F$, then its twin $\bar z$ solves the same equation.
:::

:::read R:dev.fld.embeddings.count.consistent-choices | In how many ways does a field embed?
A mischievous printer changes the signs of roots in a book. In how many ways can it be done so that every true equation stays true?
:::

## A cube root has no place for a twin

Take the equation $x^3 = 2$. No fraction solves it. So if $\sqrt[3]2$ stood on a staircase, there would be a step on which it appears for the first time. There it would have a twin, different from itself, and the twin would be a second solution. But there is only one real number whose cube is $2$. So $\sqrt[3]2$ is not reachable.

That is the whole proof. For angles we need a little more, because there a cubic equation may have three real solutions.

:::try third
Let $x^3 + ax^2 + bx + c = 0$ have fractions as coefficients, and suppose that no fraction solves it. Show that no solution is reachable.
+++ A hint
Suppose that some solution is reachable. Among all solutions and all staircases choose the case with the fewest steps.
+++ Another hint
Now you have a solution $z$ and its twin $\bar z$. What do you know about the sum of all three solutions?
+++ Ours
Suppose that there are solutions on staircases, and let $z$ be one on a staircase $F_0, \dots, F_r$ with the smallest possible number $r$. No fraction is a solution, so $r \ge 1$. Write $z = p + q\sqrt d$ with $p, q$ and $d$ in $F_{r-1}$. Here $q \neq 0$, since otherwise $z$ would be found one step lower.

So the twin $\bar z = p - q\sqrt d$ is a second solution. Divide the polynomial by $(x - z)(x - \bar z)$. There remains a factor $x - w$ with a third solution $w$, and $-a = z + \bar z + w = 2p + w$. So $w = -a - 2p$ lies in $F_{r-1}$. This is a solution on a staircase with fewer steps, and that is a contradiction.
:::

:::law Cubic equations
If a cubic equation with fractions as coefficients has no fraction as a solution, then none of its solutions is reachable with ruler and compass.
:::

It is easy to see whether there is a fraction. Suppose that the equation begins with $x^3$ and has whole coefficients. If $\frac mn$ in lowest terms is a solution, multiply by $n^3$. Then $m^3$ is a multiple of $n$, so $n = 1$. The solution is a whole number $m$, and it divides the last coefficient $c$, because $m(m^2 + am + b) = -c$. So there are only finitely many numbers to try.

:::try sixty
Can one divide an angle of $60°$ into three equal parts? Use $\cos 3\varphi = 4\cos^3\varphi - 3\cos\varphi$.
+++ A hint
Write $t = 2\cos 20°$.
+++ Ours
An angle can be drawn exactly if its cosine is reachable. With $\varphi = 20°$ and $t = 2\cos 20°$ the formula, multiplied by $2$, says $2\cos 60° = t^3 - 3t$, so
$$t^3 - 3t - 1 = 0 .$$
A fraction that solves this is $1$ or $-1$. But $1 - 3 - 1 = -3$ and $-1 + 3 - 1 = 1$. So $t$ is not reachable, and the angle of $20°$ cannot be drawn. The angle of $60°$ can be drawn. So no construction divides *every* angle into three equal parts.
:::

:::try heptagon
Let $c_k = 2\cos\left(k \cdot \frac{360°}7\right)$. Find a cubic equation for $c_1$, and decide whether a regular polygon with seven corners can be drawn.
+++ A hint
The seven corners balance in the centre. So $c_1 + c_2 + c_3 = -1$.
+++ Another hint
$c_2 = c_1^2 - 2$ and $c_3 = c_1^3 - 3c_1$.
+++ Ours
The first coordinates of the seven corners add up to $0$, because a seventh of a turn moves the balance point of the corners to itself. The corners $1$ and $6$ have the same first coordinate, and so on. This gives $1 + c_1 + c_2 + c_3 = 0$. With the formulas for the double and the triple angle
$$t^3 + t^2 - 2t - 1 = 0 \qquad \text{for } t = c_1 .$$
Only $1$ and $-1$ have to be tried: $1 + 1 - 2 - 1 = -1$ and $-1 + 1 + 2 - 1 = 1$. So there is no fraction, and the polygon cannot be drawn.
:::

:::try degrees
Which angles of a whole number of degrees can be drawn?
+++ A hint
With the pentagon one has $72°$, and with a triangle $60°$. If one could draw $n°$ and $m°$, what else?
+++ Ours
$72° - 60° = 12°$ can be drawn. By halving one gets $6°$ and $3°$, and so all multiples of $3°$.

No others. Suppose that $n°$ can be drawn, and $n$ is not a multiple of $3$. Then $n$ leaves the remainder $1$ or $2$ on division by $3$. By taking away a multiple of $3°$ one gets $1°$ or $2°$, and by putting copies together $20°$. We know that this is impossible.
:::

The doubling of the cube and the division of the angle are puzzles from antiquity. The first proofs that they cannot be solved with ruler and compass are those of Pierre Wantzel, from 1837.

:::found
- Whoever takes the other crossing gets another drawing that fits the same instructions: the pentagon becomes a star
- No equation with coefficients from below can tell twins apart
- A cubic equation without a fraction as solution is out of reach. So the cube cannot be doubled, $60°$ cannot be divided by three, and there is no heptagon
:::

# Four in an alley
@ How many twins are there, and how do they belong together?

Two ladders lean across an alley. One is $3$ metres long and the other $2$ metres, and each stands at the foot of one wall and leans against the other. They cross exactly $1$ metre above the ground. How wide is the alley?

:::piece alley
:::

*Move the wall until the ladders cross at the height $1$.* It is somewhere near $1.23$ metres. Can the width be drawn exactly?

Let the longer ladder reach the height $A$ and the shorter one the height $B$. Then $A^2 - B^2 = 9 - 4 = 5$, whatever the width is. The height $h$ of the crossing satisfies $\frac1h = \frac1A + \frac1B$. (At the crossing the two parts of the width are in the ratio of $\frac hA$ and $\frac hB$ to the whole, and together they are the whole.) With $h = 1$ one gets $B = \frac A{A - 1}$, and after multiplying out
$$A^4 - 2A^3 - 5A^2 + 10A - 5 = 0 .$$
If the width $w$ is reachable, so is $A = \sqrt{9 - w^2}$. So we ask for $A$. A fraction that solves the equation would be whole and divide $5$, and none of $\pm1, \pm5$ does it.

The degree is four. The argument with the third solution does not work any more. What does a number of a staircase with two or more steps look like, seen from the bottom?

## From the top to the bottom

:::try multiply
Take $z = \sqrt{1 + \sqrt2}$, on the staircase $\mathbb Q$, $F_1 = \mathbb Q(\sqrt2)$, $F_2 = F_1(z)$. Begin with the polynomial $X - z$ and multiply it by its twin. The result has coefficients in $F_1$. Do the same again.
+++ Ours
The twin of $X - z$ is $X + z$, and the product is $X^2 - z^2 = X^2 - 1 - \sqrt2$. Its twin, with $-\sqrt2$, is $X^2 - 1 + \sqrt2$. The product of these two is
$$(X^2 - 1)^2 - 2 = X^4 - 2X^2 - 1 .$$
Now the coefficients are fractions, and $z$ is a zero. There are three further zeros: $-z$ and $\pm\sqrt{1 - \sqrt2}$. The last two are not real.
:::

This always works. Let $z$ be on a staircase with $r$ steps. Begin with $X - z$. If $P$ is a polynomial with coefficients in $F(\sqrt d)$, and $\bar P$ has the twins of the coefficients, then $P\bar P$ is its own twin, so it has coefficients in $F$. In this way one goes down step by step. On the ground one has a polynomial with fractions as coefficients and the zero $z$. In each step the degree was doubled. So its degree is $2^r$.

It may have $z$ as a zero several times, and more steps than necessary may have been climbed. Let $f$ be the polynomial of *smallest* degree with fractions as coefficients that begins with $X^n$ and has the zero $z$. We call it the *equation* of $z$, and $n$ the *degree* of $z$. If $g$ is any other polynomial with fractions as coefficients and the zero $z$, then $f$ divides $g$. For the remainder on division of $g$ by $f$ has the zero $z$ too, and a smaller degree, so it is $0$. All this works over any field $F$ in the place of $\mathbb Q$.

:::try power
Prove that the polynomial on the ground is a power of $f$. For this show for each floor: every factor of the polynomial of this floor that cannot be split further over the field of this floor has the zero $z$.
+++ A hint
At the top it is true. Suppose that it is true for $P$ over $F(\sqrt d)$, and let $g$ be a factor of $P\bar P$ that cannot be split over $F$. Over $F(\sqrt d)$ it shares a factor with $P$ or with $\bar P$.
+++ Another hint
In the second case take twins of everything. What is the twin of $g$?
+++ Ours
At the top the polynomial is $X - z$. Suppose that the claim is true for $P$ over $F(\sqrt d)$. Let $g$ be a factor of $P\bar P$ over $F$ that cannot be split over $F$. Over $F(\sqrt d)$ the polynomials $g$ and $P\bar P$ have a common factor $m$ that cannot be split there, and $m$ divides $P$ or $\bar P$.

If $m$ divides $P$, then $m$ has the zero $z$, and so has $g$. If $m$ divides $\bar P$, then the twin $\bar m$ divides $P$. It cannot be split either, so $\bar m$ has the zero $z$. As $m$ divides $g$, the twin $\bar m$ divides $\bar g = g$. So $g$ has the zero $z$ again.

On the ground, every factor that cannot be split has the zero $z$. So it is a multiple of $f$, and therefore it is $f$, up to a constant factor. The whole polynomial is a power of $f$.
:::

:::law The degree is a power of two
If $z$ is reachable with ruler and compass, then the degree of $z$ is a power of $2$.
:::

*Proof.* If $f$ has the degree $n$ and the polynomial on the ground is $f^k$, then $kn = 2^r$. So $n$ divides a power of $2$. $\square$

We had this for degree three already. Now also $\sqrt[5]2$ and every number whose equation has degree $6$ or $12$ are out of reach. And the ladders? Their equation has the degree $4$ or less, and that is no objection.

## Three ways to make pairs

If $A$ is reachable, there is a first step on the staircase where it appears. Let $F$ be the field just before. Then $A$ and its twin are the solutions of a quadratic equation over $F$, and the polynomial of the ladders splits over $F$ into two factors:
$$(X^2 + pX + q)(X^2 + rX + s) .$$
So the four solutions, real or not, have fallen into two pairs. *Four things can be put into two pairs in three ways.* There is a hidden three in the four.

:::piece pairs
:::

*Choose an equation, and go through the three ways.* For each way the piece multiplies the two numbers of each pair and adds the two products. Let us call this sum $\theta$. In the factors above it is $\theta = q + s$.

:::try theta
Show for the ladders, with $f = X^4 - 2X^3 - 5X^2 + 10X - 5$, that $\theta = q + s$ solves
$$\theta^3 + 5\theta^2 + 20 = 0 ,$$
and decide whether the width of the alley can be drawn.
+++ A hint
Compare the coefficients: $p + r = -2$, $q + s + pr = -5$, $ps + qr = 10$, $qs = -5$. So $pr = -5 - \theta$.
+++ Another hint
Multiply $ps + qr$ by $pq + rs$. The second number you get from $(p + r)(q + s)$.
+++ Ours
We have $(p + r)(q + s) = (ps + qr) + (pq + rs)$, so $pq + rs = -2\theta - 10$. On the other hand
$$(ps + qr)(pq + rs) = qs(p^2 + r^2) + pr(q^2 + s^2) .$$
Here $p^2 + r^2 = 4 - 2pr = 14 + 2\theta$ and $q^2 + s^2 = \theta^2 + 10$. So
$$10(-2\theta - 10) = -5(14 + 2\theta) - (5 + \theta)(\theta^2 + 10) .$$
Multiplied out this is $\theta^3 + 5\theta^2 + 20 = 0$.

If $A$ is reachable, then $q$ and $s$ lie in a field $F$ of a staircase, and $\theta$ too. So $\theta$ is reachable. But it solves a *cubic* equation. By our law there must be a fraction that solves it. This would be a whole number that divides $20$. No number $\ge 0$ is a solution. For $-1, -2, -4, -5, -10, -20$ the left side is $24, 32, 36, 20, -480, -5980$. So there is none.

$A$ is not reachable, and the alley cannot be drawn. (That it could be drawn with a detour through strange fields has also been excluded, since $F$ was any field of any staircase.)
:::

So a power of $2$ is *not* enough. The degree of $A$ is $4$, for a polynomial with fractions that splits off a factor of degree one has a fraction as a zero, and two factors of degree two would give a $\theta$ that is a fraction. What decides is not how many twins a number has but whether they can be *halved*, and halved again, down to one.

:::try complex
And if some $\theta$ is a fraction? Show that then all real solutions of an equation of degree four with fractions as coefficients are reachable, even if other solutions are not real. Call a complex number reachable if both its coordinates are.
+++ A hint
How does one draw the square root of a complex number?
+++ Another hint
Let $\theta = x_1x_2 + x_3x_4$ be a fraction. You know the product of the numbers $x_1x_2$ and $x_3x_4$, and also their sum.
+++ Ours
The square root of a complex number has half its angle and the square root of its length. Both can be drawn. Sums, products and quotients are calculated from the coordinates. So the reachable complex numbers are a field too, with *all* square roots, and in it all quadratic equations can be solved.

Let the equation be $X^4 + aX^3 + bX^2 + cX + d = 0$ with the solutions $x_1, x_2, x_3, x_4$, and let $\theta = x_1x_2 + x_3x_4$ be a fraction. Then $x_1x_2$ and $x_3x_4$ have the sum $\theta$ and the product $d$, so they solve a quadratic equation and are reachable. The numbers $x_1 + x_2$ and $x_3 + x_4$ have the sum $-a$ and the product $b - \theta$, so they are reachable too. Now $x_1$ and $x_2$ have a reachable sum and a reachable product, and so have $x_3$ and $x_4$. So all four are reachable.
:::

In the piece, the first two equations look like sisters. One has a $\theta$ among the fractions and the other has not.

:::answer 2
We have found two obstacles. A number may have the wrong number of twins, and the right number of twins may refuse to be halved. **What can be drawn with a ruler and a compass?** What would you look for if somebody gave you an equation of degree $16$?
:::

:::found
- Multiply by the twin, floor by floor, and from any reachable number one gets down to an equation with fractions
- The degree of a reachable number is a power of $2$, but this is not enough
- Four solutions make pairs in three ways, and these three satisfy a cubic equation. So the alley is out of reach
:::

# Seventeen stars
@ Which polygons can be drawn?

The twin of a pentagon is a star. What are the twins of a polygon with $17$ corners?

Put the corners on the circle of radius $1$ round $0$ in the plane of the complex numbers, and let $\zeta$ be the first corner after $1$. Then the corners are $1, \zeta, \zeta^2, \dots, \zeta^{16}$, and $\zeta^{17} = 1$. We number them from $0$ to $16$. To multiply two corners one adds their numbers and takes the remainder on division by $17$. All corners except $1$ solve
$$X^{16} + X^{15} + \dots + X + 1 = 0 ,$$
since this polynomial, multiplied by $X - 1$, is $X^{17} - 1$.

If one takes the corner $\zeta^k$ in the place of $\zeta$ and joins each corner with the one that is $k$ places further, one gets a star instead of the polygon. The numbers $k$ and $17 - k$ give the same figure. So there are eight figures: the polygon and seven stars. The equation above does not tell them apart. Is there one that does, at least partly?

:::law The equation of a corner
Let $p$ be a prime number. No polynomial with fractions as coefficients and a degree less than $p - 1$, except $0$, has the zero $\zeta = \cos\frac{360°}p + i\sin\frac{360°}p$.
:::

:::try eisenstein
Prove it. Use a theorem of Gauss: if a polynomial with whole coefficients that begins with $X^n$ is a product of two polynomials that begin with $X^k$ and $X^m$ and have fractions as coefficients, then these fractions are whole numbers.
+++ A hint
Put $X = Y + 1$ into $\frac{X^p - 1}{X - 1}$. What do you know about the coefficients?
+++ Another hint
Suppose that the result is a product $gh$. Calculate with remainders modulo $p$.
+++ Ours
Let $f = X^{p-1} + \dots + X + 1$. With $X = Y + 1$ it becomes
$$\frac{(Y + 1)^p - 1}Y = Y^{p-1} + \binom p1 Y^{p-2} + \dots + \binom p{p-1} .$$
All these binomial coefficients are multiples of $p$, and the last one is $p$ itself.

If a polynomial of smaller degree than $p - 1$ had the zero $\zeta$, the equation of $\zeta$ would have a smaller degree, and it would divide $f$. So $f = gh$ with two factors of positive degree, and by the theorem of Gauss they have whole coefficients, also when they are written in $Y$. Modulo $p$ the product is $Y^{p-1}$. So modulo $p$ both factors are powers of $Y$, for the lowest terms and the highest terms of $g$ and $h$ multiply to the lowest and highest term of the product. Hence the last coefficients of $g$ and $h$ are multiples of $p$, and the last coefficient of $gh$ is a multiple of $p^2$. But it is $p$.
:::

:::read R:dev.ring.factoring.one-edge.a-tilted-line | When does one tilted line show that a polynomial cannot be split?
Where the trick with $Y + 1$ comes from, seen in a picture.
:::

So the $16$ corners are full twins of each other. Reaching the polygon means halving the $16$, and then $8$, and $4$, and $2$. But which eight corners belong together? On the circle one is tempted to take neighbours.

:::piece halves
:::

*Choose a number of corners and a number to multiply by.* The piece begins at the corner $1$ and multiplies again and again. Corners that are reached from each other get the same colour. Under the picture you see the sum of the first coordinates of each colour.

:::try halve
With $17$ corners, which multiplier gives two groups of eight? Let $A$ and $B$ be the sums of the corners in the two groups. Find $A + B$ and $A \cdot B$ without a calculator, and calculate $A$.
+++ A hint
$A \cdot B$ consists of $64$ products of corners, and each product is a corner. Can the corner $1$ be among them, that is, the number $0$?
+++ Another hint
Multiplication of all numbers by $3$ exchanges the two groups. What does it do to the list of $64$ numbers?
+++ Ours
Multiplying by $2$ leads from $1$ through $2, 4, 8, 16, 15, 13, 9$ back to $1$. The other group is $3, 6, 12, 7, 14, 11, 5, 10$, that is $3$ times the first. (Also $8$, $9$ and $15$ give two groups of eight, and they are the same groups.)

All $17$ corners add up to $0$, so $A + B = -1$.

In $A \cdot B$ one has all sums $i + j$ with $i$ in the first group and $j$ in the second. None of them is $0$ modulo $17$, since $-i = 16i$ lies in the first group with $i$. Multiply all numbers by $3$. Then $i$ goes into the second group, and $j$ into the first, because $9$ is in the first group. So the list of the $64$ sums goes to itself. Hence $k$ occurs in it as often as $3k$, as $9k$, and so on. The powers of $3$ run through all $16$ numbers. So each number from $1$ to $16$ occurs $4$ times, and $A \cdot B = 4 \cdot (-1) = -4$. Therefore $A$ and $B$ are the solutions of
$$x^2 + x - 4 = 0 , \qquad \frac{-1 \pm \sqrt{17}}2 .$$
In the polygon $A = 1.5615\dots$ is the larger one, as the piece shows.
:::

The rest goes in the same way. Multiplication by $4$ splits the first group into $\{1, 4, 16, 13\}$ and $\{2, 8, 15, 9\}$. The $16$ sums of a number of the first and one of the second are the numbers from $1$ to $16$, each once. So for the sums $C$ and $C'$ of these corners we get $C + C' = A$ and $C \cdot C' = -1$. Let $D$ be the sum of the four corners $3, 12, 14, 5$, which are three times the first four. If one multiplies out $C \cdot D$ and counts as before, one finds $CD = C - D - 1$, so
$$D = \frac{C - 1}{C + 1} .$$
And at last $\{1, 16\}$ and $\{4, 13\}$. Their sums have the sum $C$, and the product consists of the corners $5, 14, 3, 12$, so it is $D$. The first of them is $\zeta + \zeta^{16} = 2\cos\frac{360°}{17}$. Three circles are enough:
$$\begin{aligned} x^2 + x - 4 &= 0 & &\text{gives } A,\\ x^2 - Ax - 1 &= 0 & &\text{gives } C,\\ x^2 - Cx + D &= 0 & &\text{gives } 2\cos\tfrac{360°}{17} . \end{aligned}$$

:::piece choices
:::

*Each circle meets the axis twice, and each time you may choose.* Three choices make eight ways. Nobody can say from the equations which one is the right one, and all of them are right: they are the polygon and its seven stars.

Gauss found this when he was a student. The first entry in his scientific diary, of 30 March 1796, is about it.

## Which other polygons?

:::try fermat
Let $p$ be an odd prime number. Show: if the regular polygon with $p$ corners can be drawn, then $p - 1$ is a power of $2$. And show that then $p - 1 = 2^m$ where $m$ is itself a power of $2$.
+++ A hint
Let $t = \zeta + \frac1\zeta = 2\cos\frac{360°}p$. If $g(t) = 0$ for a polynomial $g$ of degree $e$, find a polynomial of degree $2e$ with the zero $\zeta$.
+++ Another hint
For the second part, $x + 1$ divides $x^u + 1$ if $u$ is odd.
+++ Ours
If $g(t) = 0$ and $g$ has the degree $e$, then $X^e\,g\!\left(X + \frac1X\right)$ is a polynomial of degree $2e$ with the zero $\zeta$. So $2e \ge p - 1$. On the other hand, divide $\zeta^{p-1} + \dots + 1 = 0$ by $\zeta^{(p-1)/2}$. Then the terms $\zeta^j + \zeta^{-j}$ stand together, and each of them is a polynomial in $t$ of degree $j$. This gives an equation for $t$ of degree $\frac{p-1}2$. So this is exactly the degree of $t$. If $t$ is reachable, it is a power of $2$, and so is $p - 1$.

Let $p = 2^m + 1$ and $m = uv$ with an odd number $u > 1$. Put $x = 2^v$. Then $x + 1$ divides $x^u + 1 = p$, and it is neither $1$ nor $p$. So $p$ would not be a prime number.
:::

The other direction is the halving that we have done for $17$. Let $p - 1 = 2^m$. There is a number $g$ whose powers run through all numbers $1, \dots, p - 1$ modulo $p$. Take the powers of $g$, then the powers of $g^2$, then those of $g^4$, and so on. Each group falls into two halves, and multiplication by a suitable number $h$ exchanges the halves and keeps all groups of the floor above. In the product of the two sums, a number $k$ occurs as often as $hk$. So the product is made of $1$ and of the sums of the floor above, with whole numbers. The two sums solve a quadratic equation with reachable coefficients. The groups contain $-k$ with $k$, down to $\{1, -1\}$, so all the sums are real. The last one is $2\cos\frac{360°}p$.

:::read R:dev.grp.foundations.primitive-root-mod-p.units-of-a-prime | Why are the units modulo a prime cyclic?
Why there is such a number $g$ for every prime. For $17$ the number $3$ does it.
:::

:::try fifteen
You can draw the triangle and the pentagon. Draw the polygon with $15$ corners. Then explain why the one with $9$ corners is impossible, although $9 = 3 \cdot 3$.
+++ Ours
$\frac25 - \frac13 = \frac1{15}$. So go two fifths of a turn forward and one third back. In general, if $a$ and $b$ have no common factor, there are whole numbers with $ua + vb = 1$, so $\frac1{ab} = \frac ub + \frac va$, and the polygon with $ab$ corners can be drawn if the two others can.

For $9 = 3 \cdot 3$ this fails. And a ninth of a turn is $40°$, twice $20°$. It is no multiple of $3°$, so it cannot be drawn.
:::

:::law Which polygons can be drawn (Gauss, Wantzel)
The regular polygon with $n \ge 3$ corners can be drawn with ruler and compass exactly if $n$ is a power of $2$ multiplied by *different* prime numbers of the form $2^m + 1$ (possibly by none).
:::

Angles can be halved, so powers of $2$ do no harm. And whoever can draw $n$ corners can draw the polygon for every divisor of $n$ that is at least $3$, by leaving out corners. What is still missing is that no odd prime $p$ may occur twice. If it did, one could draw the polygon with $p^2$ corners. Its first corner is a zero of $1 + X^p + X^{2p} + \dots + X^{(p-1)p}$. The trick with $Y + 1$ works for this polynomial too. So the degree of $2\cos\frac{360°}{p^2}$ is $\frac{p(p-1)}2$, and this contains the odd factor $p$.

The prime numbers of this form that are known are $3, 5, 17, 257$ and $65537$.

:::found
- The twins of a polygon with a prime number of corners are its stars
- The corners that belong together are not neighbours. They are reached from each other by multiplying
- Three quadratic equations for the polygon with $17$ corners, and the full list of the polygons that can be drawn
:::

# One crease
@ What if two things happen at once?

The heptagon is out of reach, and yet there are people who fold one out of a sheet of paper. Lay a sheet of squared paper on the table. Fold it so that a marked point $P$ comes to lie on a given line, and *at the same time* another marked point $Q$ on another line.

:::piece fold
:::

*Move the place $P'$ on the lower line where $P$ is to land.* The crease follows. The point $Q$ is carried along and lands in $Q'$. Find all places of $P'$ for which $Q'$ lies on the upright line.

A fold along a line that one *has* is nothing new, since one can draw mirror images with ruler and compass. Here the crease is not known. One slides the paper until both points lie where they should, and then one presses.

:::try slope
Let $P = (a, 1)$ be folded to a point of the line $y = -1$, and $Q = (c, b)$ to a point of the line $x = -c$, with $c \neq 0$. Show that the slope $t$ of the crease satisfies
$$t^3 + at^2 + bt + c = 0 .$$
+++ A hint
The crease halves the segment from $P$ to $P'$ at a right angle. If the slope is $t$, where is $P'$? Where does the crease meet the level axis?
+++ Another hint
The middle of $Q$ and $Q'$ lies on the upright axis.
+++ Ours
The crease is not upright, for then $P'$ would have the same height as $P$. If it has the slope $t$, then $P'$ lies in the perpendicular direction. As $P'$ is $2$ lower than $P$, it is $P' = (a + 2t, -1)$. The middle of $PP'$ is $(a + t, 0)$, and so the crease is the line $y = t(x - a - t)$.

$Q$ and $Q'$ have the first coordinates $c$ and $-c$. So the middle of $QQ'$ lies on the upright axis. It also lies on the crease, so it is $(0, m)$ with $m = -t(a + t)$. The segment from there to $Q$ has the slope $\frac{b - m}c$, and it is perpendicular to the crease: $t \cdot \frac{b - m}c = -1$. So $tb + t^2(a + t) + c = 0$, and that is the equation.

All steps can be reversed. If $t$ is a real solution, it is not $0$ since $c \neq 0$, and the line $y = t(x - a - t)$ is a crease that does both.
:::

In the piece $P = (1, 1)$ and $Q = (-1, -2)$, so the equation is $t^3 + t^2 - 2t - 1 = 0$. We know it: it belongs to the heptagon. One of the three creases has the slope $2\cos\frac{360°}7$. *The other two have the slopes that belong to the two stars with seven corners.* These are not twins any more but triplets, and here they lie in one sheet of paper.

:::law A fold solves cubic equations (Beloch)
With ruler, compass and this fold one can find all real solutions of every cubic equation whose coefficients are reached.
:::

For $c = 0$ no fold is needed, since then $0$ is a solution and the others solve a quadratic equation. Margherita Beloch discovered in 1936 what a fold can do. So the cube can be doubled by folding, with $t^3 - 2 = 0$. And every angle $\alpha$ can be divided into three equal parts, because $t = 2\cos\frac\alpha3$ solves $t^3 - 3t - 2\cos\alpha = 0$.

:::try marked
Archimedes is said to have divided an angle with a ruler on which there are two marks, at the distance $1$. Let $B$ lie on the circle of radius $1$ round $O$, and let $OB$ make the angle $\alpha < 90°$ with the line $OA$, where $A$ lies on the circle too. Lay the ruler through $B$ and slide it until one mark, $C$, is on the circle and the other, $D$, on the line $OA$ beyond $O$, with $C$ between $D$ and $B$. Find the angle at $D$.
+++ A hint
There are two triangles with two equal sides.
+++ Ours
Let $\delta$ be the angle at $D$. As $DC = CO = 1$, the angle $COD$ is $\delta$ too. The angle $OCB$ is an outer angle of the triangle $DCO$, so it is $2\delta$. As $OC = OB$, the angle $OBC$ is also $2\delta$. Now $\alpha$ is an outer angle of the triangle $DOB$, so $\alpha = \delta + 2\delta$. The angle at $D$ is a third of $\alpha$.

"Slide it until" is the forbidden move. As with the fold, two conditions are fulfilled at once.
:::

## Nothing beyond three

Now the ruler has become powerful. Can one fold everything?

:::try nomore
Let $P$ and $Q$ be points and $g$ and $h$ lines, all with coordinates and coefficients in a field $F$, and let $P$ not lie on $g$. Show that the place $P'$ on $g$ is found from an equation of degree at most three over $F$, if there are only finitely many creases.
+++ A hint
Let $P'$ move along $g$ with a parameter $s$. The arrow $n = P' - P$ depends on $s$ with degree one. How does the mirror image of $Q$ depend on $s$?
+++ Another hint
The crease consists of the points $X$ with $n \cdot X = k$, where $k = \frac12\left(|P'|^2 - |P|^2\right)$.
+++ Ours
Write the points of $g$ as $P' = G + sH$ with $G$ and $H$ over $F$. The crease consists of the points with the same distance from $P$ and from $P'$, and this means $n \cdot X = k$ with $n = P' - P$ and $k = \frac12(|P'|^2 - |P|^2)$. So $n$ has the degree one in $s$, and $k$ has at most the degree two. The arrow $n$ is never $0$. The mirror image of $Q$ is
$$Q' = Q - \frac{2(n \cdot Q - k)}{n \cdot n}\, n .$$
Let $h$ be the line $u \cdot X = v$. Then $Q'$ lies on $h$ exactly if
$$(u \cdot Q - v)(n \cdot n) - 2(n \cdot Q - k)(n \cdot u) = 0 .$$
The first part has at most the degree two, and the second at most $2 + 1 = 3$. If this were $0$ for all $s$, every $P'$ would give a crease. So it is an equation of degree one, two or three.
:::

If $Q$ does not lie on $h$, one can begin with $Q$ in the same way. And if $P$ lies on $g$ and $Q$ on $h$, the creases are found with ruler and compass: each crease passes through $P$ or is perpendicular to $g$, and it passes through $Q$ or is perpendicular to $h$.

So a crease costs a step of degree one, two or three. On a step of degree three each number has *triplets*. If $t$ solves a cubic equation over $F$ that has no solution in $F$, one can write every number of the new field in exactly one way as $p + qt + rt^2$, and one may replace $t$ by each of the two other solutions $t'$ and $t''$, real or not. All calculations stay true, for the same reason as before. If one now goes down from the top and multiplies on each floor by the twin or by the two other triplets, the degree is doubled or multiplied by three. The proof that one finds a power of the equation of $z$ at the bottom is word for word the same. *So the degree of a number that can be folded contains no prime factors except $2$ and $3$.*

:::try eleven
Which regular polygons with a prime number of corners below $20$ can be folded, with ruler and compass allowed too?
+++ A hint
How do three groups of corners in the place of two help for $7$, $13$ and $19$?
+++ Ours
The degree of $2\cos\frac{360°}p$ is $\frac{p-1}2$. For $p = 11$ it is $5$. So the polygon with $11$ corners cannot be folded.

$3$, $5$ and $17$ need no fold. For $7$, $13$ and $19$ the number $p - 1$ is $6$, $12$ and $18$. Take a number $g$ whose powers run through $1, \dots, p - 1$. A group of corners that are reached from each other by multiplying can now be divided into two or into three parts of the same kind. With three parts, multiplication by a suitable number moves the parts round in a circle. So the sum of the three sums, the sum of their products in pairs, and the product of all three are made of $1$ and the sums of the floor above. The three sums solve a cubic equation with coefficients that have been reached. They are real as long as the parts contain $-k$ with $k$. One goes down to $\{1, -1\}$ with $3$, with $2$ and $3$, or with $3$ and $3$. So these polygons can be folded.
:::

:::law Which polygons can be folded
Let $p > 3$ be a prime number. The regular polygon with $p$ corners can be drawn with ruler, compass and folds exactly if $p - 1$ has no prime factors except $2$ and $3$.
:::

:::found
- A fold that brings two points onto two lines solves a cubic equation, and nothing more difficult
- Its three creases are triplets: a heptagon and two stars
- With folds the prime $3$ is allowed beside $2$. So $7$, $9$, $13$ and $19$ corners are possible, and $11$ are not
:::

# The coin and the stick
@ Is a compass needed at all?

One tool more has given us the prime number $3$. What does one tool less take away?

With the ruler alone one cannot even halve. Now somebody lays a coin on the paper, draws its edge once, and marks its centre. After that only the ruler is used.

:::try coin
Halve any segment. It is enough to find a parallel to it.
+++ A hint
Two diameters of the coin give a rectangle. So you have parallels, and where there are parallels, there are middles.
+++ Another hint
Find three parallel lines at equal distances that cross your segment. What do they do to every other line?
+++ Ours
Draw two diameters. Their four ends are the corners of a rectangle. So we have pairs of parallel sides, and with the figure from the beginning we find the middle of each side. The two lines through the centre and the middles of the sides are perpendicular to each other. They meet the edge of the coin in four points. Take the radius as the unit and these lines as axes. Then the points are $(\pm1, 0)$ and $(0, \pm1)$.

The figure from the beginning can be read backwards. If the middle $M$ of $AB$ is marked, one finds the parallel to $AB$ through any point $P$: choose $S$ on the line $AP$ beyond $P$, let $SM$ and $BP$ cross in $Q$, and let $AQ$ meet $SB$ in $R$. Then $PR$ is parallel to $AB$. Now $(0, 0)$ is the middle of $(-1, 0)$ and $(1, 0)$, and also of $(0, -1)$ and $(0, 1)$. So we can draw level and upright lines through every mark.

The upright lines through $(-1, 0)$, $(0, 0)$ and $(1, 0)$ cut every line that is not upright into two equal parts. For upright lines take the level ones. So on every line there is a segment with its middle, and we can draw parallels to it. A parallel to our segment gives its middle.
:::

With parallels to every line, the ruler can add, subtract, multiply and divide, as in the figures with the compass. (The line through $(1, 0)$ and $(0, 1)$ and its parallels carry a number from one axis to the other.) What is missing is the square root. The coin was drawn only once, and its size is $1$.

:::try cointroot
Let $a > 0$ be reached. Find $\sqrt a$ from the coin, without another circle.
+++ A hint
The upright line at $x$ meets the edge of the coin at the height $\sqrt{1 - x^2}$. For which $x$ is $1 - x^2$ equal to $a$ times a square?
+++ Another hint
$(a + 1)^2 - (a - 1)^2 = 4a$.
+++ Ours
Take $x = \frac{a - 1}{a + 1}$. This lies between $-1$ and $1$, and
$$1 - x^2 = \frac{(a+1)^2 - (a-1)^2}{(a+1)^2} = \frac{4a}{(a+1)^2} .$$
So the height is $\frac{2\sqrt a}{a + 1}$. Multiply by $\frac{a+1}2$.
:::

The axes that the coin gives may not be the ones one would like. But the coordinates of every mark in these axes can be read off with parallels, and the rest is calculation.

:::law One coin is enough (Poncelet, Steiner)
If one circle and its centre are drawn, the ruler alone reaches every point that ruler and compass reach.
:::

Poncelet suggested this in 1822, and Steiner proved it in 1833. The compass has to be used only once in a lifetime. So a compass that has rusted and always makes circles of the same size is as good as a new one.

## A stick

Now the coin is taken away again. Instead you have squared paper, on which all points with fractions as coordinates are marked, the ruler, and a stick of length $1$. You may lay the stick on a line that you have drawn, with one end at a mark, and mark the other end.

The end of the stick runs round a circle. So the stick is a compass, is it not?

:::try stick
Find $\sqrt2$ with the stick. Then show what the stick adds to calculating: if $a$ and $b$ are reached, not both $0$, then $\sqrt{a^2 + b^2}$ can be reached.
+++ A hint
Lay the stick on the line from $(0, 0)$ to $(a, b)$.
+++ Ours
The stick, laid from $(0, 0)$ towards $(a, b)$, ends in the point $\left(\frac a\ell, \frac b\ell\right)$ with $\ell = \sqrt{a^2 + b^2}$. If $a \neq 0$, divide $a$ by the first coordinate, and this is $\ell$. Otherwise use $b$. For $a = b = 1$ it is $\sqrt2$. Parallels are no problem on squared paper, so the ruler can calculate as before.
:::

Conversely, the stick gives nothing else. Laid from a mark $(x, y)$ towards $(x + a, y + b)$ it marks $\left(x \pm \frac a\ell,\ y \pm \frac b\ell\right)$. So one climbs a staircase on which every step is a root of the form $\sqrt{a^2 + b^2}$.

One gets far with it. $\sqrt3 = \sqrt{1^2 + \sqrt2^2}$ and $\sqrt5 = \sqrt{1^2 + 2^2}$ can be reached, and even the pentagon, since $4\sin 72° = \sqrt{10 + 2\sqrt5} = \sqrt{(1 + \sqrt5)^2 + 2^2}$. Is there anything that a compass can do and a stick cannot?

:::piece stick
:::

*Choose an upright line, and look at both pictures.* On the left it stands at $u + v\sqrt2$, and on the right at the twin $u - v\sqrt2$. Look for a line that meets the circle in one picture and misses it in the other.

:::try totally
Take $u = -1$, $v = 1$. On the left, the compass finds the crossing at the height $0.910\dots$ at once. Show that the stick never finds it.
+++ A hint
What does each move of the stick look like in the other picture? Can it fail there?
+++ Another hint
Let $z$ be a number on a staircase of the stick. Begin with $X - z$ and multiply by twins, down to the ground. What can you say about the zeros?
+++ Ours
In the other picture $\sqrt{a^2 + b^2}$ becomes $\pm\sqrt{\bar a^2 + \bar b^2}$. This is again a root of a sum of squares, so it exists among the real numbers, whichever twins one has taken before. The stick *never* gets into trouble in any of the twin pictures.

So every choice of signs, floor by floor from below, gives a real picture of the whole staircase in which all equations remain true. The polynomial on the ground is the product of the factors $X - z'$, where $z'$ runs through the values of $z$ in all these pictures. All its zeros are real. The equation of $z$ divides it. So for every number that the stick reaches, *all* solutions of its equation are real.

The height is $y = \sqrt{1 - (\sqrt2 - 1)^2} = \sqrt{2\sqrt2 - 2}$. It satisfies $(y^2 + 2)^2 = 8$, that is $y^4 + 4y^2 - 4 = 0$. The four solutions of this equation are $\pm y$ and $\pm i\sqrt{2\sqrt2 + 2}$. If the stick reached $y$, the equation of $y$ would have only real solutions, among these four. So it would be $X - y$ or $X^2 - y^2$. But neither $y$ nor $y^2 = 2\sqrt2 - 2$ is a fraction. That is a contradiction.
:::

:::law What a stick cannot do
If ruler and stick reach a number, then all solutions of its equation are real. There are numbers that ruler and compass reach, and ruler and stick do not.
:::

So the end of the stick runs round a circle, but one meets this circle only along lines through its centre. Such a line meets the circle in *every* picture. The coin stays where it is, and one meets it with any line one likes. In some twin pictures such a line goes past it.

:::found
- A ruler with one coin and its centre can do everything that ruler and compass can do
- A ruler with a stick can do less
- What the stick reaches must be visible in all twin pictures at once
:::

# Your turn
@ Which world does this tool not leave?

## As near as you like

Type $1$ into a calculator. Then repeat: times $2$, square root, square root.

:::try near
After five rounds it shows $1.2596\dots$, and $\sqrt[3]2$ is $1.2599\dots$ Each round can be done with ruler and compass. Where do the numbers go, and how fast? "The walk never ends, so $\sqrt[3]2$ cannot be drawn." Is this a proof?
+++ A hint
Write the numbers as powers of $2$. What happens to the exponent?
+++ Ours
If the display shows $2^e$, then after a round it shows $2^{(1 + e)/4}$. The exponents are $0, \frac14, \frac5{16}, \frac{21}{64}, \dots$, that is $\frac13\left(1 - 4^{-n}\right)$. They tend to $\frac13$, and in each round the error is divided by $4$. After twenty rounds the edge of a cube, one metre long, would be wrong by less than a thousand-millionth of a millimetre.

It is no proof. With the same words one could show that $\frac13$ cannot be drawn, because the walk $0, \frac14, \frac5{16}, \dots$ does not end, and $\frac13$ is easy to draw. That *one* way never arrives says nothing about the others. The twin speaks about all ways.
:::

So "cannot be drawn" does not mean that one cannot come close. It never means that. Every real number has fractions as near to it as one likes.

There are also numbers that have no equation at all. [The number $\pi$ is one of them](A:nt.transc.values), as Ferdinand von Lindemann proved in 1882. If one could draw a square with the area of a circle of radius $1$, its side $\sqrt\pi$ would be reachable, and so would $\pi$. But every reachable number solves an equation with fractions as coefficients. So the circle cannot be squared.

## Four problems

:::try crate
**A crate in the alley.** A crate, a cube with edges of $1$ metre, stands on the ground against a wall. A ladder of $3$ metres stands on the ground, touches the edge of the crate and leans against the wall. How high does it reach? With the ladders in the alley this was hopeless. Here?
+++ A hint
Let the ladder meet the ground at the distance $x$ from the wall, and the wall at the height $y$. Two equations hold. Both remain the same if $x$ and $y$ are exchanged.
+++ Another hint
Find an equation for $x + y$.
+++ Ours
The point $(1, 1)$ lies on the line from $(x, 0)$ to $(0, y)$, so $\frac1x + \frac1y = 1$, that is $x + y = xy$. And $x^2 + y^2 = 9$. With $\sigma = x + y$ one gets $\sigma^2 - 2\sigma = 9$, so $\sigma = 1 + \sqrt{10}$, since $x$ and $y$ are positive. Now $x$ and $y$ have the sum $\sigma$ and the product $\sigma$, so they solve $T^2 - \sigma T + \sigma = 0$. This is solvable, because $\sigma^2 - 4\sigma = 9 - 2\sigma = 7 - 2\sqrt{10} > 0$. The two solutions are $2.49\dots$ and $1.67\dots$, and the ladder can stand in both ways.

So two circles draw it. The equation for $x$ alone, $x^4 - 2x^3 - 7x^2 + 18x - 9 = 0$, looks no better than that of the alley. But here the exchange of $x$ and $y$ shows which solutions belong together, and the four fall into pairs by themselves.
:::

:::try seventh
**A seventh that is given.** A seventh of a full turn cannot be drawn. Suppose that somebody gives you this angle, drawn on the paper. Can you divide it into three equal parts with ruler and compass?
+++ A hint
You have never been told that *no* angle can be divided by three. What do you get from the angle and an equilateral triangle?
+++ Ours
You need $\frac1{21}$ of a turn. You have $\frac17$ and $\frac13$. And
$$\frac1{21} = \frac13 - \frac27 .$$
So go one third of a turn forward and twice the given angle back.
:::

:::try whole
**Nearly whole.** Calculate $(1 + \sqrt2)^{10}$ on a calculator. It is $6725.9998\dots$ And $(1 + \sqrt2)^{20}$ is even nearer to a whole number. Why? For which whole numbers $a$ and $b > 0$, where $b$ is not a square, do the powers of $a + \sqrt b$ come nearer and nearer to whole numbers in this way?
+++ A hint
Who is not in the picture?
+++ Ours
The twin of $(1 + \sqrt2)^n$ is $(1 - \sqrt2)^n$. The sum of the two is its own twin, and it is made of whole numbers by adding and multiplying. So it is a whole number: $(1 + \sqrt2)^n = p + q\sqrt2$ gives the sum $2p$. But $1 - \sqrt2 = -0.414\dots$, so the powers of the twin tend to $0$. What is missing to the whole number is exactly the twin. For $n = 20$ it is about $0.00000002$.

For $a + \sqrt b$ the argument works if the twin $a - \sqrt b$ lies between $-1$ and $1$. If its size is larger than $1$, it moves away from $0$ instead, and the sum of both tells us nothing. The size is never exactly $1$, since $\sqrt b$ is not whole.
:::

:::try thirteen
**Thirteen.** Draw a regular polygon with $13$ corners, with one fold and one circle.
+++ A hint
The corners $1, 5, 12, 8$ are reached from each other by multiplying by $5$. There are three such groups. Find the cubic equation for their sums.
+++ Another hint
Let $U$, $V$, $W$ be the sums of $\{1, 5, 8, 12\}$, $\{2, 3, 10, 11\}$ and $\{4, 6, 7, 9\}$. Multiply out $UV$ and count which corners occur.
+++ Ours
We have $U + V + W = -1$. The $16$ sums of a number of the first group and one of the second are $3, 4, 11, 12$, then $7, 8, 2, 3$, then $10, 11, 5, 6$, and $1, 2, 9, 10$. So $UV = U + 2V + W = V - 1$. Multiplication by $2$ carries the first group into the second, the second into the third, and the third into the first. So $VW = W - 1$ and $WU = U - 1$. Hence $UV + VW + WU = -4$, and
$$UVW = (V - 1)W = VW - W = -1 .$$
So the three sums solve $t^3 + t^2 - 4t + 1 = 0$. One can say it with paper: the fold with $P = (1, 1)$ and $Q = (1, -4)$ and the lines $y = -1$ and $x = -1$ has all three as slopes of its creases.

Now $2\cos\frac{360°}{13}$ is the sum of the corners $1$ and $12$. The corners $5$ and $8$ have the sum $2\cos\left(5 \cdot \frac{360°}{13}\right)$. Together they have the sum $U$, and the product consists of the corners $6, 9, 4, 7$. So it is $W$, and since $WU = U - 1$, no second crease is needed: $W = \frac{U - 1}U$. The circle for $x^2 - Ux + W = 0$ finishes the work. Here $U = 0.273\dots$ and $W = -2.651\dots$
:::

:::answer 3
**What can be drawn with a ruler and a compass?** Look at what you wrote at the beginning. What was the impossible thing that you named, and how would you convince somebody now?
:::

:::ours
What can be drawn is what one reaches from $1$ by adding, subtracting, multiplying, dividing and taking square roots of positive numbers. One recognises it from outside. Whoever takes a root chooses one of two, and somebody who chooses the other gets a second drawing that satisfies the same equations. So a number that can be drawn comes with its twins, and the twins can be separated by halving, again and again, down to the number itself. Triplets cannot be halved. Four may refuse as well, if the three ways to put them into pairs are triplets. The $16$ corners of the polygon with $17$ can, if one knows which of them belong together.

Every tool has a world that it cannot leave. A ruler alone cannot tell a drawing from a photograph. A stick cannot reach anything that would be missing in a twin picture. A fold separates triplets, but not five.
:::

## Still open

- Are there further prime numbers of the form $2^m + 1$? After $65537$ the next $28$ numbers $2^{2^k} + 1$ have been tested, for $k$ from $5$ to $32$, and none of them is a prime number. So nobody knows whether the list of polygons with an odd number of corners is complete with those that $3, 5, 17, 257, 65537$ give.
- Are there infinitely many prime numbers $p$ for which $p - 1$ has only the factors $2$ and $3$? This is expected, and not proved. So we do not know whether infinitely many polygons with a prime number of corners can be folded.
- A ruler with two marks that may be slid between circles as well as lines can do more than a fold. In 2014 Elliot Benjamin and C. Snyder proved that it reaches the polygon with $11$ corners. The one with $23$ corners is known to be impossible. For $25$, $31$, $41$ and $61$ corners the question was still open.
