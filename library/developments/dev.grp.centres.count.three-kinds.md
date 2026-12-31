---
id: dev.grp.centres.count.three-kinds
title: How many kinds of centres can a pattern have?
status: draft
commission: the reading "where-are-the-centres" of the inquiry "rotations" in docs/proposals/levels
mathematics: dev.grp.centres.count.three-kinds/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take squared paper that goes on without end. You may push it and turn it, but not turn it over. About which points can one turn it, not by $0°$, so that it falls on itself?

About a crossing one can turn it by a quarter. About the middle of a square, too. And about the middle of a side one can turn it by a half. There are no others. Can one carry a crossing to the middle of a square by a push or a turn that keeps the paper? No, since crossings go to crossings. So there are [three kinds of centres][^cell].

[^cell]: ![cell]
  Squared paper with its three kinds of centres. The dark points are crossings, the light ones middles of squares, the small ones middles of sides.

Now calculate. For a kind of centre with $m$ turns, the one by $0°$ included, write down $1 - \frac1m$. Add them up:
$$\frac34 + \frac34 + \frac12 = 2 .$$

:::write guess line
Do the same for a honeycomb. Is the sum an accident again?
:::

## Up to shifts

We know [this sum from the sphere](/read/dev.grp.linear.pole-counting-equation.two-more). There it was $2 - \frac2N$ for a group of $N$ rotations. We counted pairs of a rotation and a pole. Each rotation other than the identity had two poles.

Let $\Gamma$ be the group of a pattern, [a crystallographic group](/read/dev.grp.centres.two-centres.paper-on-the-table) of the plane. Suppose that it contains shifts and turns only, and at least one turn other than the identity. There are infinitely many turns now, so one cannot simply count. But the shifts form a lattice $L$, and one can ask everything *up to shifts*. Let $n$ be the number of different linear parts. They are turns about $0$, and they are the multiples of $\frac{360°}n$. For squared paper $n = 4$.

:::pause no
In the plane a turn other than the identity has one centre, not two. So perhaps each linear part other than $1$ gives one centre up to shifts. Is this right? Test it with the half turns of squared paper.
+++
No. The half turns are $(x, y) \mapsto (a - x, b - y)$ with whole numbers $a, b$. The centre is $\bigl(\frac a2, \frac b2\bigr)$. Up to shifts there are four of them: the crossing, the middle of the square, and the middles of an upright and of a level side.
:::

*For one linear part there are many turns, and their centres need not differ by shifts.* How many classes are there? Let $A \ne 1$ be a linear part and $x \mapsto Ax + a$ one element of $\Gamma$ with it. All others with this part are $x \mapsto Ax + a + b$ with $b$ in $L$. The centre solves $x = Ax + a + b$, so it is
$$(1 - A)^{-1}(a + b) .$$

:::pause
When do the centres for $b$ and $b'$ differ by a vector of $L$?
+++
Exactly if $(1 - A)^{-1}(b - b')$ lies in $L$, that is, if $b - b'$ lies in $(1 - A)L$.
:::

So the number of classes is [the index](/read/dev.grp.cosets.lagrange.equal-cosets) of $(1 - A)L$ in $L$. The map $1 - A$ carries a cell of the lattice to another cell, often a larger and slanted one, and [the index says][^slant] how many times the area of the first it has. By the size of [the areas](/read/dev.lin.det.maps.same-factor) this is $\det(1 - A)$.

[^slant]: ![slant]
  For a quarter turn of squared paper. The slanted cell belongs to $(1 - A)L$. It has twice the area, and $L$ has two classes, the dark points and the light ones. We quote [the general statement](/atom/grp.abelian.index-is-determinant), that the index of the image of a whole-number matrix with a determinant other than $0$ is this determinant without the sign.

:::write how-many proof | Four, three, two, one
Let $A$ be the turn by the angle $t$. Calculate $\det(1 - A)$. What do you get for a half, a third, a quarter and a sixth of a full turn?
+++
$$\begin{aligned} \det\begin{pmatrix} 1 - \cos t & \sin t \\ -\sin t & 1 - \cos t \end{pmatrix} &= (1 - \cos t)^2 + \sin^2 t \\ &= 2 - 2\cos t . \end{aligned}$$
This is $4$ for $180°$, $3$ for $120°$, $2$ for $90°$ and $1$ for $60°$.
:::

:::pause
A pattern can be turned by a sixth about some point. How many kinds of centres for sixths are there?
+++
Up to shifts there is only one centre for the turn by $60°$. So all centres for sixths differ by shifts, and there is one kind.
:::

::drills classes

## The same count

Now count pairs, as on the sphere. A pair consists of a linear part $A \ne 1$ and a class of centres for $A$ up to shifts. For squared paper there are three such linear parts, the turns by $90°$, $180°$ and $270°$. They have $2 + 4 + 2 = 8$ classes, and this is $2 \cdot 4$. For $n = 2$ there are $4 = 2 \cdot 2$ pairs.

:::write twice-n proof | Always $2n$
Show that the numbers $2 - 2\cos t$ for all linear parts $A \ne 1$ of $\Gamma$ have the sum $2n$.
+++ hint
The identity contributes $2 - 2\cos 0° = 0$, so you may include it. What is the sum of all cosines?
+++ hint
Let $S$ be the sum of all $n$ turns, as a map. What does another turn do with $S$?
+++
Include the identity. The sum over all $n$ linear parts is $2n - 2\sum\cos t$. Now let $S$ be the sum of all $n$ turns, and let $B \ne 1$ be one of them. Then $BS = S$, because $B$ only permutes the terms. For each vector $x$ the vector $Sx$ is left alone by $B$. But $B$ leaves only $0$ alone. So $S = 0$. The sum of the traces of the turns, $\sum 2\cos t$, is the trace of $S$ and so $0$. This leaves $2n$.
:::

The pairs can also be counted from the side of the centres. Let there be $k$ kinds, and let $m_i$ be the number of turns about a centre of the kind number $i$, with the identity.

:::write by-centres proof | By centres
A centre of the kind number $i$ belongs to $m_i - 1$ linear parts other than $1$. Show that the kind number $i$ has $\frac n{m_i}$ classes up to shifts. Then finish the count.
+++ hint
$\Gamma$ permutes the classes of centres up to shifts. The shifts do nothing. So the finite group $P$ of the $n$ linear parts acts.
+++ hint
Which elements of $P$ leave the class of $p$ in its place?
+++
Let $\gamma$ be in $\Gamma$, with the linear part $A$. If $\delta$ is a turn in $\Gamma$ about $p$, then $\gamma\delta\gamma^{-1}$ is a turn in $\Gamma$ about $\gamma(p)$ by the same angle, and $\gamma^{-1}$ leads back. So $\gamma$ carries centres to centres with the same number of turns. And $\gamma(p + b) = \gamma(p) + Ab$, where $A$ carries $L$ to itself. So $\gamma$ carries classes to classes. In this way $\Gamma$ permutes the classes. Shifts leave every class in its place, so only the linear part of $\gamma$ matters, and the group $P$ of the linear parts acts. Two centres are of one kind exactly if their classes lie in one orbit of $P$.

Let $A$ in $P$ leave the class of $p$ in its place. Then some $\gamma$ with the linear part $A$ carries $p$ to $p + b$ with $b$ in $L$. After the shift by $-b$ we have an element with the linear part $A$ that leaves $p$ alone. So the stabiliser of the class of $p$ consists of the linear parts of the turns about $p$, and there are $m_i$ of them. The orbit has $\frac n{m_i}$ classes.

So there are $\sum_i \frac n{m_i}(m_i - 1)$ pairs, and we know that there are $2n$. Divide by $n$:
$$\sum_i\Bigl(1 - \frac1{m_i}\Bigr) = 2 .$$
:::

:::atom grp.centres.count | Counting the centres of a pattern
Let $\Gamma$ be a crystallographic group of the plane that consists of shifts and turns, with at least one turn other than the identity. Then its centres fall into finitely many kinds. If the centres of the kinds have the orders $m_1 \ge m_2 \ge \dots \ge m_k$, then
$$\Bigl(1 - \frac1{m_1}\Bigr) + \dots + \Bigl(1 - \frac1{m_k}\Bigr) = 2 ,$$
and $(m_1, \dots, m_k)$ is $(2, 2, 2, 2)$, $(3, 3, 3)$, $(4, 4, 2)$ or $(6, 3, 2)$.
:::

::live grp-centres/kinds

::drills count

## Four lists

:::write four-lists proof | Solve it
Find all solutions of the equation in whole numbers $m_i \ge 2$.
+++ hint
Each bracket is at least $\frac12$ and less than $1$. What are the possible $k$?
+++ hint
For $k = 3$ and the smallest order $2$ show that $(m_1 - 2)(m_2 - 2) = 4$.
+++
Two brackets make less than $2$, and five make at least $\frac52$. So $k$ is $3$ or $4$. For $k = 4$ every bracket must be $\frac12$. This gives $2, 2, 2, 2$.

For $k = 3$ the equation says $\frac1{m_1} + \frac1{m_2} + \frac1{m_3} = 1$. The smallest number $m_3$ is at most $3$, since otherwise the sum would be at most $\frac34$. If $m_3 = 3$, all are $3$. If $m_3 = 2$, then $\frac1{m_1} + \frac1{m_2} = \frac12$. Multiply by $2m_1m_2$: $2m_1 + 2m_2 = m_1m_2$, and this is the same as $(m_1 - 2)(m_2 - 2) = 4$. So the brackets are $2, 2$ or $4, 1$, and $(m_1, m_2)$ is $(4, 4)$ or $(6, 3)$.
:::

So again the turns other than the identity can only have the orders $2$, $3$, $4$ and $6$. This is a second road to [the orders of a lattice](/read/dev.grp.reflections.crystal.five-arrows). It gives more, since it says how many kinds of centres there are.

| | sphere | plane |
|---|---|---|
| what is counted | rotations $\ne e$ | linear parts $\ne 1$ |
| pairs | $2(N - 1)$ | $2n$ |
| sum of the $1 - \frac1m$ | $2 - \frac2N$ | $2$ |

*The whole difference is one missing pair of poles.* On the sphere the identity had to be left out, and it would have had too many poles. In the plane one leaves out the linear part $1$, too. But in the sum it costs nothing: a shift other than the identity has no centre, and $\det(1 - 1) = 0$. If $N$ grows, the equation of the sphere comes closer and closer to the one of the plane, as a large ball looks flat to somebody who stands on it.

::drills lists

:::recall guess
For the honeycomb the middles of the cells have $6$ turns, the corners have $3$, and the middles of the sides have $2$. The sum is $\frac56 + \frac23 + \frac12 = 2$.
:::

## What to take with you

- With infinitely many motions one counts up to shifts. For each linear part $A \ne 1$ the centres of *all* turns in the group with this linear part form $\det(1 - A)$ classes.
- These numbers are $4$, $3$, $2$, $1$ for a half, a third, a quarter and a sixth. Over all linear parts they add up to $2n$, because the turns have the sum $0$.
- The equation has only four solutions. A crystallographic group of the plane that consists of shifts and turns, with at least one turn other than the identity, has three or four kinds of centres.
- Sphere and plane have the same equation, up to $\frac2N$.

## Problems

:::write pillow proof | A pattern as a pillow
Take a piece of a pattern that contains at least one point from each orbit, and glue together the points of the piece that a motion of the pattern carries to each other. For squared paper with sides of length $1$, a crossing at $0$, and its shifts and turns, one can take the square $0 \le x, y \le \frac12$. For a shift brings each point into $-\frac12 \le x, y \le \frac12$, and a turn about $0$ from there into this square. The quarter turn about $0$ carries $(t, 0)$ to $(0, t)$, and the one about the middle $\bigl(\frac12, \frac12\bigr)$ of a square of the paper carries $\bigl(t, \frac12\bigr)$ to $\bigl(\frac12, t\bigr)$. Nothing else is glued. For up to shifts by whole numbers a quarter turn carries $(x, y)$ to $(-y, x)$ or $(y, -x)$, and a half turn carries it to $(-x, -y)$. If $0 \le t \le \frac12$, a shift by a whole number brings $-t$ back between $0$ and $\frac12$ only for $t = 0$ and $t = \frac12$, and then to $t$ itself. So a half turn brings only corners of the square back into it, each to itself, and a quarter turn brings back only points of the edge, to themselves or to the points named above. Now cut the piece along the diagonal from $0$ to the middle. The result is this: cut out two equal triangles with the angles $45°$, $45°$, $90°$, lay them on top of each other, and glue all three sides. This gives a flat pillow with three corners.

(a) How large are the angles round the three corners of the pillow, on both sides together? Compare with the orders $4$, $4$, $2$ of the centres.

(b) On every closed surface that is glued from triangles and that looks like a sphere after it has been blown up, [the gaps at all corners add up to $720°$](/read/dev.geo.motions.solids.three-pentagons). The gap at a corner is $360°$ minus the angles there. Check this for the pillow.

(c) Somebody cuts out a piece of a pattern with centres of the orders $m_1, \dots, m_k$ and gets a closed surface like a sphere, with the angle $\frac{360°}{m_i}$ round the corner number $i$ and with no other gaps. Derive the equation of the centres once more.

(d) Two equal rectangles, glued along all four sides, are an ordinary pillowcase. Which of the four lists belongs to it? And which triangles does one have to take for $3, 3, 3$ and for $6, 3, 2$?
+++
(a) $90°$, $90°$ and $180°$. These are $\frac{360°}4$, $\frac{360°}4$ and $\frac{360°}2$. A centre with $m$ turns has only an $m$-th part of the full angle left, since the rest has been glued to it.

(b) The gaps are $270°$, $270°$ and $180°$, together $720°$.

(c) The gap at the corner number $i$ is $360°\bigl(1 - \frac1{m_i}\bigr)$. The gaps add up to $720°$. Divide by $360°$: the numbers $1 - \frac1{m_i}$ add up to $2$.

(d) The pillowcase has four corners with twice $90°$, so $180°$ each. It belongs to $2, 2, 2, 2$. For $3, 3, 3$ the angles must be $120°$ on both sides together, so $60°$ on each, a triangle with equal sides. For $6, 3, 2$ one needs $30°$, $60°$ and $90°$.
:::

::problem x.grp.centres.two-thirds
