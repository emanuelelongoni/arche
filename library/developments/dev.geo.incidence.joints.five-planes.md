---
id: dev.geo.incidence.joints.five-planes
title: In how many points can lines in space meet in three directions?
status: draft
commission: the reading "joints" of the inquiry "incidence" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.incidence.joints.five-planes/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: [dev.geo.incidence.meet.thousand-and-nine]
---

Build something from straight rods. A *joint* is a point in which three of the rods meet whose directions do not lie in one plane. The $12$ edges of a cube have $8$ joints.

Can one do better with fewer rods? Take five planes, such that any three of them have exactly one common point and no point lies on four. Any two of the planes meet in a line. This gives $10$ lines. Any three of the planes meet in a point, and this gives $10$ points. *In each of them three of the lines meet, and they do not lie in one plane.* So $10$ lines have $10$ joints.

:::write guess line | Write your guess
How many joints could a hundred lines have? A hundred? A thousand? As many as there are triples of lines?
:::

::live geo-incidence/own-planes

## Many lines

Go on with more planes in this position. With $k \ge 3$ planes there are $\frac{k(k-1)}2$ lines and $\frac{k(k-1)(k-2)}6$ joints, one for each triple.

:::pause
Another construction: take all points whose three coordinates are whole numbers from $1$ to $m$, and through them all lines parallel to one of the three axes. How many lines and how many joints are there? In both constructions compare the number $J$ of joints with the number $L$ of lines, for large numbers.
+++
In the grid there are $3m^2$ lines and $m^3$ joints. So $J = \left(\frac L3\right)^{3/2} \approx 0.19\,L^{3/2}$.

With $k$ planes $L$ is about $\frac{k^2}2$ and $J$ about $\frac{k^3}6$. So $J$ is about $\frac{\sqrt2}3\,L^{3/2} \approx 0.47\,L^{3/2}$.
:::

:::atom geo.incidence.eg-planes-joints | Planes make many joints
For $k \ge 3$ there are $k$ planes in $\mathbb{R}^3$, any three of which have exactly one common point and no four of which have one. The $L = \frac{k(k-1)}2$ lines in which two of them meet have exactly $\frac{k(k-1)(k-2)}6$ joints.
:::

Both times the exponent is $\frac32$. Is this the end, or can cleverer rods do more?

## A shadow is not enough

For points and lines in the plane there is a strong bound, [the theorem of Szemerédi and Trotter](/read/dev.geo.incidence.meet.thousand-and-nine): $n$ points and $n$ lines meet at most $4n^{4/3} + 5n$ times. So project the rods on a wall. Lines become lines, and joints become points on at least three of them. (Choose the direction of the light such that nothing falls together.)

:::pause
In the plane, $L$ lines can have many points in which three of them meet. Take the lines $x = i$ and $y = j$ with $1 \le i, j \le m$, and [all lines $x + y = s$][^shadow] with $2 \le s \le 2m$. How many lines are there, and in how many points do three of them meet? What does this mean for the plan?
+++
There are $m + m + (2m - 1) = 4m - 1$ lines, and in each of the $m^2$ points $(i, j)$ three of them meet. As $m^2 = \frac{(L + 1)^2}{16}$, more than $\frac{L^2}{16}$ such points are possible in the plane, far more than $L^{3/2}$ for large $L$. A bound for the plane cannot give more than about $L^2$.
:::

[^shadow]: ![shadow]
  The case $m = 4$: fifteen lines, and sixteen points on three of them.

*The shadow has forgotten that the three directions do not lie in one plane.* And nothing else was given. So we must find a tool that sees three independent directions. A drawing does not.

::drills joints

## A polynomial that sees directions

What follows is an example of the *polynomial method*.

Which object notices if one moves in three independent directions? A polynomial $f$ in three variables, by its derivatives. Its derivative in the direction $v$ is $v_1f_x + v_2f_y + v_3f_z$. If this is zero at a point for three independent directions, all three partial derivatives are zero there.

And which functions feel straight lines? Polynomials do. On a line a polynomial $f$ of degree $d$ is a polynomial in one variable, of degree at most $d$. *If it has more than $d$ zeros on the line, it is the zero polynomial there,* and so it is zero on the whole line.

So we want a polynomial that is zero in all joints, with a degree as small as possible.

:::pause
A polynomial in $x, y, z$ of degree at most $d$ has $\binom{d+3}3$ coefficients. Let $J \ge 1$ points be given. Find a $d$ for which you can be sure that there is a polynomial of degree at most $d$, other than zero, that vanishes in all of them?
+++
"$f$ is zero in this point" is a linear equation for the coefficients. There are $J$ equations. If there are more coefficients than equations, there is a solution other than zero. So it is enough that $\binom{d+3}3 > J$.

As $\binom{d+3}3 = \frac{(d+3)(d+2)(d+1)}6 > \frac{(d+1)^3}6$, one may take the whole number $d$ with $d \le (6J)^{1/3} < d + 1$.
:::

*So $J$ points always lie in the zeros of a polynomial of degree at most $(6J)^{1/3}$, about $1.8\,J^{1/3}$.* For a million joints a degree of $181$ is enough. This is small. Let us see what happens if each line has more joints than the degree.

:::pause
Let there be $J \ge 1$ joints. (If there are none, nothing is to be shown.) Let $f \ne 0$ be a polynomial of the smallest possible degree that is zero in all joints. Suppose that *each* line contains more joints than the degree of $f$. What follows on the lines? What follows for the derivatives in the joints? And why is this impossible?
+++
On each line $f$ has more zeros than its degree. So on each line $f$ is the zero polynomial of the one variable that runs along it.

Now stand in a joint. Along each of the three lines $f$ is the zero polynomial, so its derivative in these three directions is zero. They are independent. So the partial derivatives $f_x$, $f_y$ and $f_z$ are zero in every joint.

But each of them is a polynomial of a smaller degree than $f$. As $f$ has the smallest possible degree, all three must be the zero polynomial. Then $f$ is a constant. It is not zero as a polynomial, and it is zero in a joint. This cannot be.
:::

So *some* line contains at most $d$ of the joints, and $d \le (6J)^{1/3} < 2J^{1/3}$.

:::pause
Now count. Take away this line, and lose at most $2J^{1/3}$ joints. What do you do next? What is the result?
+++
As long as there are joints, do the same with the lines that are left. They have $J' \le J$ joints, so again one line has at most $2J'^{1/3} \le 2J^{1/3}$ of them. Take it away. After at most $L$ steps there are no joints any more. Each step lost at most $2J^{1/3}$. So $J \le L \cdot 2J^{1/3}$, or $J^{2/3} \le 2L$, or

$$J \le (2L)^{3/2} .$$
:::

:::atom comb.incidence.joints | The joints theorem
Let $\mathcal{L}$ be a set of $L$ lines in $F^3$ over a field $F$. A *joint* is a point that lies on three lines of $\mathcal{L}$ whose directions are linearly independent. The number of joints is at most $(2L)^{3/2}$.
:::

A hundred lines have at most $2828$ joints, and this is much less than the $161\,700$ triples. For the real space [Larry Guth and Nets Katz proved in 2008][^guth], after many weaker results, that there are at most a fixed multiple of $L^{3/2}$ joints. That one can use polynomials in this way was a surprise. The proof above is a later and shorter version, and it gives the factor in the theorem.

[^guth]: L. Guth and N. H. Katz, [*Algebraic methods in discrete analogs of the Kakeya problem*](https://arxiv.org/abs/0812.1043), Advances in Mathematics 225 (2010).

:::pause
The theorem holds for every field. There are fields in which $1 + 1 + \dots + 1 = 0$ for some number of summands. Let $p$ be the smallest such number; it is a prime. Then one step of the proof needs more care. Which one?
+++
"All partial derivatives are zero, so $f$ is a constant." There $x^p$ has the derivative $p\,x^{p-1} = 0$. If all three derivatives of $f$ are zero, all exponents in $f$ are multiples of $p$. Enlarge the field such that all coefficients are $p$-th powers. Then $f = g^p$ for a polynomial $g$. It vanishes in all joints, too, and has a smaller degree. (The larger field does not help $f$: whether there is such a polynomial of a given degree is decided by linear equations with coefficients in the old field.) So this is impossible again.
:::

*The bound has the right exponent, by the planes and by the grid.* And even the planes are the best possible for large numbers: Hung-Hsun Yu and Yufei Zhao proved that [the factor $\frac{\sqrt2}3$ cannot be improved][^yu]. This is quoted.

[^yu]: H.-H. H. Yu and Y. Zhao, [*Joints tightened*](https://arxiv.org/abs/1911.08605), American Journal of Mathematics.

::drills polynomials

## Distances become lines

What has this to do with [equal distances in the plane](/read/dev.geo.incidence.distance.root-sixty-five)? Take four points with $|p - r| = |q - s|$. Then there is a motion of the plane that carries $p$ to $q$ and $r$ to $s$. It is a turn about some point, or a shift.

A turn is given by its centre and its angle. These are three numbers. *So the turns are the points of a space.* As the third coordinate one does not take the angle $\theta$ itself but $t = \cot\frac\theta2$.

:::pause
Let $p$ and $q$ be different points. Which turns carry $p$ to $q$? Where are their centres?
+++
The centre has the same distance from $p$ and from $q$, so it lies on the middle line of the two points. Each point of this line is the centre of exactly one such turn. The half turn has its centre in the middle between $p$ and $q$. If the centre moves away to one side, the angle goes to $0$, and to the other side it goes to $360^\circ$. The triangle of the centre, $p$ and the middle point shows that the distance of the centre from the middle is $\frac{|q - p|}2 \left|\cot\frac\theta2\right|$. The sign of the cotangent says on which side the centre lies. *So with $t = \cot\frac\theta2$ as height, these turns form a straight line in space.*

If $p = q$, all turns about $p$ do it, and they form a vertical line.
:::

:::atom geo.incidence.turns-are-lines | Turns that carry one point to another are a line
Describe a turn of the plane $\mathbb{C}$ about $c$ by the angle $\theta$ to the left, $0 < \theta < 360^\circ$, by the point $\left(c, \cot\frac\theta2\right)$ of $\mathbb{C} \times \mathbb{R}$.

(a) For $p, q \in \mathbb{C}$ the turns that carry $p$ to $q$ correspond to the points of the line $\ell_{p,q} = \left\lbrace \left(\tfrac{p+q}2 + \tfrac{i(q-p)}2\,t, \; t\right) : t \in \mathbb{R} \right\rbrace$.

(b) Let $(p, q) \ne (r, s)$. The lines $\ell_{p,q}$ and $\ell_{r,s}$ are different. They have a common point or are parallel if and only if $|p - r| = |q - s|$.
:::

So $n$ points in the plane give $n^2$ lines in space, and equal distances are lines that meet or are parallel. If the points had few different distances, [many of these lines would have to meet][^many]. Guth and Katz showed in 2010, again with polynomials, that lines of this kind [cannot meet so often][^distances]. It follows that $n \ge 2$ points always have at least $\frac{c\,n}{\log n}$ different distances, with a fixed $c > 0$. We quote this. Their theorem on meeting lines is another one than the theorem on joints, but it belongs to the same circle of ideas.

[^many]: Let there be $D$ different distances other than $0$, and let the distance $d$ occur for $m_d$ ordered pairs of points. Then $\sum m_d = n(n - 1)$, and so $\sum m_d^2 \ge \frac{n^2(n - 1)^2}D$. So many ordered pairs of different lines $\ell_{p,q}$, $\ell_{r,s}$ meet or are parallel. They are parallel only if $q - p = s - r$. So each line is parallel to at most $n - 1$ others, and at most $n^2(n - 1)$ of these pairs are parallel. All others meet.

[^distances]: L. Guth and N. H. Katz, [*On the Erdős distinct distances problem in the plane*](https://arxiv.org/abs/1011.4105), Annals of Mathematics 181 (2015).

:::write whole-proof proof | The joints theorem, from memory
Prove without looking back that $L$ lines in $\mathbb{R}^3$ have at most $(2L)^{3/2}$ joints.
+++ hint
Find a polynomial of small degree that is zero in all joints. Take one of the smallest degree.
+++ hint
Show that some line contains few joints. Then remove it.
+++
Let there be $J \ge 1$ joints.

*Some line contains at most $2J^{1/3}$ joints.* Let $d$ be the whole number with $d \le (6J)^{1/3} < d + 1$. The polynomials in three variables of degree at most $d$ have $\binom{d+3}3 > \frac{(d+1)^3}6 > J$ coefficients. To vanish in the $J$ joints means $J$ linear equations for them. So there is such a polynomial other than zero. Among all polynomials other than zero that vanish in all joints let $f$ have the smallest degree. This degree is at most $d$.

Suppose that each line contains more than $d$ joints. On each line $f$ is a polynomial in one variable of degree at most $d$ with more than $d$ zeros, so it is the zero polynomial there. In a joint the derivative of $f$ is therefore zero in three independent directions, and so $f_x = f_y = f_z = 0$ in all joints. These polynomials have smaller degrees than $f$, so they are zero. Then $f$ is a constant other than zero, but it vanishes in a joint, a contradiction. So some line contains at most $d < 2J^{1/3}$ joints, since $6 < 8$.

*Remove lines.* Remove such a line. The others have $J' \le J$ joints, and at most $2J^{1/3}$ were lost. As long as joints are left, one of the remaining lines has at most $2J'^{1/3} \le 2J^{1/3}$ of the remaining joints, and one removes it. After at most $L$ steps no joint is left. So $J \le 2LJ^{1/3}$, and $J \le (2L)^{3/2}$.
:::

:::recall guess
Fourteen planes, any three with exactly one common point and no four with one, have only $91$ lines, and these already make $364$ joints. For $L$ lines there are never more than a fixed multiple of $L^{3/2}$. This was your guess for a hundred lines:
:::

For finitely many points of the real plane, not all on one line, one asks for less: that some line contains [exactly two of the points](/read/dev.geo.incidence.two.cut-out-piece). To see it, look at all lines through two of the points, and take such a line and one of the points outside it with the smallest distance. This line contains exactly two of the points.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A tool must be able to see what is given. The shadow had lost the third direction, and derivatives see it.
- "Zero in this point" is a linear equation for the coefficients, with $0$ on the right. If there are more coefficients than such equations, there is a polynomial other than zero. For $J$ points in space the degree $(6J)^{1/3}$ is enough.
- Take the polynomial of the *smallest* degree. Whatever produces another one of a smaller degree, not zero and with the same zeros, is a contradiction.
- One poor member of a family is enough, if one can remove it and begin again.
:::

## Problems

::problem x.comb.incidence.grid-joints

:::write cover-by-zeros proof | The corners of a cube
(a) Show that $J \ge 1$ points of $\mathbb{R}^3$ always lie in the zeros of a polynomial $f \ne 0$ of degree at most $(6J)^{1/3}$.

(b) What does this give for the eight corners of a cube? What is the smallest degree really?

(c) Show that for the $m^3$ points of a cubic grid the smallest degree is exactly $m$.
+++ hint
For (c) use that on each line of the grid $f$ has $m$ zeros. Go on by induction on the number of variables.
+++
(a) Let $d$ be the whole number with $d \le (6J)^{1/3} < d + 1$. A polynomial of degree at most $d$ has $\binom{d+3}3 > \frac{(d+1)^3}6 > J$ coefficients, and it has to satisfy $J$ linear equations. So there is one other than zero.

(b) $(48)^{1/3}$ lies between $3$ and $4$, so the degree $3$ is enough by (a). In truth $2$ is the smallest degree. The corners $(\pm1, \pm1, \pm1)$ lie in the zeros of $x^2 - 1$. A polynomial of degree $1$ has a plane as its zeros, and the corners do not lie in one plane. A constant other than zero has no zeros.

(c) Let the points be all $(x, y, z)$ with coordinates in a set $M$ of $m$ numbers. The polynomial $\prod_{a \in M}(x - a)$ has the degree $m$ and vanishes in all of them.

Now let $f$ have a degree smaller than $m$ and vanish in all of them. Write $f$ as a polynomial in $z$, whose coefficients are polynomials in $x$ and $y$. For fixed $x, y \in M$ it has $m$ zeros $z \in M$ and a degree smaller than $m$. So all its coefficients are zero for all $x, y \in M$. Each of them is a polynomial in $x$ and $y$ of a degree smaller than $m$. Write it as a polynomial in $y$, and conclude in the same way that its coefficients vanish for all $x \in M$. These are polynomials in one variable of a degree smaller than $m$ with $m$ zeros, so they are zero. So $f = 0$. *The bound in (a) is of the right order: for $m^3$ points it allows about $1.8\,m$.*
:::

:::write more-dimensions proof | More dimensions
Let $n \ge 2$. A joint of a set of lines in $\mathbb{R}^n$ is a point that lies on $n$ of the lines with linearly independent directions. Show that $L$ lines have at most $(nL)^{n/(n-1)}$ joints. What does this say for $n = 2$, and what is the largest possible number there?

You may use that polynomials in $n$ variables of degree at most $d$ have $\binom{d+n}n$ coefficients, and that $n! \le n^n$.
+++ hint
Go through the proof for $n = 3$ and put $n$ where there was a $3$.
+++
Let there be $J \ge 1$ joints, and let $d$ be the whole number with $d \le (n!\,J)^{1/n} < d + 1$. As $\binom{d+n}n \ge \frac{(d+1)^n}{n!} > J$, there is a polynomial $f \ne 0$ of degree at most $d$ that vanishes in all joints. Take one of the smallest degree. If each line had more than $d$ joints, $f$ would be zero on each line. In each joint its derivative would be zero in $n$ independent directions, so all partial derivatives would vanish in all joints. They have smaller degrees, so they would be zero, and $f$ would be a constant other than zero that vanishes in a joint. So some line has at most $d \le (n!)^{1/n}J^{1/n} \le n\,J^{1/n}$ joints.

Remove it, and repeat this with the lines that are left. After at most $L$ steps there is no joint, so $J \le L \cdot n\,J^{1/n}$. So $J^{(n-1)/n} \le nL$, which is the claim.

For $n = 2$ this says $J \le 4L^2$. In truth two lines meet at most once, so $J \le \frac{L(L-1)}2$, and this occurs if no two lines are parallel and no three pass through one point. The exponent is right, and the factor is not.
:::
