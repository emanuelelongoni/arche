---
id: dev.top.cohomology.duality.mills-and-streams
title: Why does a closed manifold look the same from both ends of its dimensions?
status: draft
commission: the reading "why-closed-manifold-look-same" of the inquiry "cohomology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.cohomology.duality.mills-and-streams/checks/
mathematics: dev.top.cohomology.duality.mills-and-streams/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

The tyre has $7$ towns, $21$ roads and $14$ fields. Build a mill in each field, and let a stream run from mill to mill [across each road][^dual]. The streams divide the land anew, and around each town there is now one region, bounded by six streams. Call it a lake. So there are $14$ mills, $21$ streams and $7$ lakes.

[^dual]: ![dual]
  Fields become mills, roads become streams, towns become lakes.

It is the same tyre, drawn from the other end. Where the one map has a point, the other has a surface. The roads are still $21$, but each has been replaced by the stream that crosses it.

The homology of the tyre has the sizes $1, 2, 1$. Read backwards this is $1, 2, 1$ again. For a sphere it is $1, 0, 1$, and all other closed surfaces that we know show the same, if one can tell left from right on them.

:::write guess line
What does the second map have to do with these numbers? Try to say what a closed river on the tyre could measure.
:::

## A river takes toll

A *river* follows the streams from mill to mill until it comes back to its source. It may use a stream several times. We assume that all fields of the surface have the same sense of going round, so that on each road one knows its left and its right side.

Let the river take toll. On a road from $u$ to $v$ one pays $1$ each time the river crosses it from right to left, and gets $1$ back each time it crosses from left to right. This is a table on the roads. If one travels backwards, left and right are exchanged, and the sign changes, as it must.

:::pause
Travel once around a field, with the field on your left. What do you pay in all?
+++
Nothing. If the river crosses from right to left, it flows into the field, and if it crosses from left to right, it flows out. It never ends in a field. So it flows in as often as out.
:::

So the tolls of a river [never disagree around a field][^cocycle]. It is a cocycle of degree one. And it works in the other direction too. Take any table of whole numbers without disagreement. Across each road let as many streams run as its number says, in the direction that its sign says. In each field as many arrive as leave, so one can join them inside. What comes out is a closed river, or several. *For whole numbers, a table without disagreement is the same as a system of closed rivers.*

[^cocycle]: *Recall.* A table has a number for each road. If the sum around each field is $0$, it is a cocycle. Tables that are differences of numbers at the towns, of clocks, are coboundaries. [What can one measure on a round trip?](/read/dev.top.cohomology.universal.a-day-ahead)

Take the table that counts the steps to the right on the tyre, with the numbers $1, 0, 1$ on the roads from $i$ to $i + 1$, $i + 2$, $i + 3$. Its river flows upwards on [the unrolled map][^up], passes all fourteen fields, and returns after seven parallelograms. Whoever makes $a$ steps to the right crosses it $a$ times.

[^up]: ![up]
  A part of this river. It crosses the roads with the number 1, and runs beside the others.

## Clocks and lakes

Two tables count as the same measurement if they differ by clocks. What does this mean for the rivers?

Let the clock of one town $v$ show $1$, and all others $0$. The differences are $1$ on each road that leads to $v$, and $0$ on the roads that do not touch $v$. So the river flows once around $v$, along the shore of its lake. Every choice of clocks is a sum of such ones. *So the clocks are the rivers that are borders of lakes.* A table has a class, and a river has one, and they match.

[^push]: ![push]
  Near a town the trip is replaced by a way along the shore of the lake.

[^link]: This is where one uses that the surface has no rim and no point where two sheets meet. The fields around each town form a ring, so the shore of the lake is a single closed line.

Does one get every class of round trips in this way? A round trip runs along the roads and through the towns, a river keeps away from the towns. But one can [push a trip off a town][^push]. Where it passes through a town, let it go around along the shore instead. Between the old and the new way lies only a part of the lake, so the class does not change. For this the shore must be [in one piece][^link].

So here is what we have. The tables on the roads modulo clocks are the cohomology $H^1$. The rivers modulo borders of lakes are the homology $H_1$, computed on the second map. *The two are the same thing.* A road and the stream that crosses it carry the same number.

That $H_1$ and $H^1$ have the same dimension over a field was known before. [One is the dual of the other][^dualspace]. But for that one had to choose a basis. Now there is an isomorphism that comes from the surface itself. And whenever a space is identified with its own dual, there is a product hidden behind it.

[^dualspace]: *Recall.* Over a field a class of cocycles is the same as a linear function on the classes of cycles.

## Two rivers cross

Let $a$ and $b$ be two tables without disagreement, and let $A$ be the river of $a$. What does $b$ measure on $A$? One must first move the river onto the roads, for only there does $b$ have numbers. Order the corners of each field, $v_0, v_1, v_2$. Then push each mill to the last corner of its field, and the bridge on each road to the later one of its two ends.

[^bridge]: ![bridge]
  The mill goes to the last corner. Only the stream across the front road becomes a road, the back one.

Look at the three half streams [in one field][^bridge]. The bridges on the roads $v_0 v_2$ and $v_1 v_2$ go to $v_2$, where the mill goes too, so nothing remains of these half streams. The bridge on $v_0 v_1$ goes to $v_1$. So the half stream from there to the mill becomes the road from $v_1$ to $v_2$. It is travelled as often as the river crosses $v_0 v_1$, which is $a[v_0, v_1]$ times. So this field contributes
$$a[v_0, v_1] \cdot b[v_1, v_2].$$
We know this expression. It is [the product][^cup] $a \cup b$ on the field. *What* $b$ *measures on the river of* $a$ *is the total of* $a \cup b$ *over the surface.*

[^cup]: *Recall.* The product takes the first table along the front road and the second along the back road. The total counts a field with a minus if its order goes against the sense of the surface. [What can be multiplied?](/read/dev.top.cohomology.cup.width-and-height)

Now remember what $b$ measures. It has a river $B$ too, and $b$ is its toll. So the total of $a \cup b$ says how often the two rivers cross, each crossing with its sign. This explains the area with a sign, and also why a ring on the tyre has the square zero. One can push it aside, and then it does not cross itself.

::live top-cohomology/own-river

::drills cross

## Nothing is lost

:::atom top.cohomology.duality | Duality on a closed surface
Let $K$ be a connected finite simplicial complex of dimension two in which the fields around each town form one ring, and let $R$ be a field. Let the fields have signs for which their borders cancel. For $x$ and $y$ in $H^1(K; R)$ let $\langle x, y \rangle$ be the total of $x \cup y$. Then for each $x \ne 0$ there is a $y$ with $\langle x, y \rangle \ne 0$.

If $1 + 1 \ne 0$ in $R$, then the dimension of $H^1(K; R)$ is even.
:::

*Proof.* Let $a$ be a table with the class $x \ne 0$. We have seen that every round trip can be pushed off the towns. So the map that sends a table to its river gives all of $H_1$. Both spaces have the same finite dimension, so nothing but zero goes to zero. Hence the river of $a$ is not a border. But over a field a cycle that is no border is noticed by some table. So there is a $b$ that measures on this river a number other than $0$, and this number is $\langle x, y \rangle$ for the class $y$ of $b$. $\blacksquare$

In other words, *if a river is not the border of lakes, some round trip crosses it, and not zero times in all.*

The condition on the towns is needed. The sphere with two rings has the sizes $1, 2, 1$ as well, but there all products are zero. At the point where the rings are attached the surroundings do not form a ring.

## An even number

Why is the dimension even? The form changes its sign if the two classes are exchanged, so $\langle x, x \rangle = 0$. And it forgets no vector. Take $x \ne 0$ and a $y$ with $\langle x, y \rangle = 1$. Then $x$ and $y$ are independent. Every vector can be changed by a combination of $x$ and $y$ so that its products with $x$ and $y$ are zero. So the space consists of the plane of $x$ and $y$ and a rest, and on this rest the form has the same two properties. *The dimensions go away in pairs*, a way along and a way around.

Now count towns, roads and fields. [The alternating sum][^euler] is
$$V - E + F = 1 - \dim H_1 + 1,$$
since the surface is in one piece, and since only the multiples of the whole surface are cycles of dimension two. So for every closed surface on which one can tell left from right, this number is even and at most $2$.

[^euler]: *Recall.* The alternating sum of the numbers of simplices is the alternating sum of the dimensions of the homology groups. This holds for any [finite complex over a field](/atom/mod.exact.euler).

:::pause
The projective plane with six towns has $15$ roads and $10$ fields. What follows?
+++
$6 - 15 + 10 = 1$, and this is odd. So it is impossible to give all its fields a sense of going round for which the borders cancel. One does not have to try the $2^{10}$ possibilities.
:::

On the projective plane a river loses the names of its two banks. If it flows once along the middle of the Möbius band, left has become right. But one can still ask *whether* the river crosses a road, an even or an odd number of times. With numbers modulo $2$ there is no left and no right, and everything in the proof remains true. There the dimension is $1$. The only class that is not zero must then have a product with itself that is not zero. *That is why the square on the projective plane was not zero.*

::drills even

## In every dimension

In a space of dimension three, cut into tetrahedra, there are four kinds of pieces. Put a mill in each tetrahedron. Then a triangle is crossed by a stream, an edge is surrounded [by a small wall][^wall], and a corner lies in a room. A piece of dimension $p$ has a partner of dimension $3 - p$.

[^wall]: ![wall]
  An edge, seen from its end. The mills in the tetrahedra around it are the corners of a wall.

:::atom top.cohomology.duality-all-dimensions | Poincaré duality
Let $K$ be a finite simplicial complex in which each point has a neighbourhood homeomorphic to $\mathbb{R}^n$, with $n \ge 1$, and $R$ a field. Suppose that the simplices of dimension $n$ have signs for which their borders cancel. Then for each $x \ne 0$ in $H^p(K; R)$ there is a $y$ in $H^{n - p}(K; R)$ for which the total of $x \cup y$ is not $0$. In particular
$$\dim H_p(K; R) = \dim H_{n - p}(K; R).$$
If $n$ is odd, the alternating sum of the numbers of simplices is $0$, also without signs.
:::

The proof has the same plan. The partners of the simplices again form a complex that computes the homology, because [near each point the space looks like a ball][^local]. And reading a table on the simplices as numbers on their partners turns $\delta$ into the border.

[^local]: That is measured by homology near a point. [Do the holes belong to the space or to its triangles?](/read/dev.top.singular.simplicial.no-corners)

The last sentence follows from the one before it. Take numbers modulo $2$, where one needs no signs. For odd $n$ the dimensions of $H_p$ and $H_{n - p}$ are equal, and they occur in the alternating sum with opposite signs. So everything cancels. *In dimension three there is no number like* $V - E + F$ *that could tell two closed spaces apart.* It is always zero.

:::recall guess
Each river is a table of tolls, and each table without disagreement is a river. So the measurements on the roads are the ways of the second map. The sizes $1, 2, 1$ read backwards are the sizes for the second map, and they must be the same.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On a closed surface with a sense of going round, a table without disagreement is a system of closed rivers, and clocks are borders of lakes.
- The total of a product of two classes of degree one says how often two rivers cross, with signs.
- No class is lost: a river that is no border is crossed by some round trip a number of times that is not zero.
- So the dimension of $H_1$ is even over the rational numbers, and $V - E + F$ is even and at most $2$.
- In dimension $n$ each piece of dimension $p$ has a partner of dimension $n - p$. For odd $n$ the alternating sum is zero.
:::

:::write whole-proof proof | One, an even number, and one
Let a connected closed surface be made of finitely many triangles, with a sense of going round for which the borders cancel. Prove that $V - E + F$ is even and at most $2$. You may use the theorem on duality for the rational numbers, but not its last sentence.
+++ hint
Show first that $\dim H_2 = 1$.
+++ hint
For the dimension of $H^1$ use only that the form is alternating and that it forgets no vector.
+++
*The ends.* The surface is connected, so $\dim H_0 = 1$. In a combination of fields without a border two neighbouring fields have the same coefficient, since at their common road only these two meet and their borders cancel there. The fields around a town form a ring, and the surface is connected, so one can go from each field to each other one through neighbours. Hence all coefficients are equal. There is nothing of dimension three, so $\dim H_2 = 1$.

*The middle.* Let $V_1 = H^1(K; \mathbb{Q})$. The form $\langle x, y \rangle$ is bilinear, $\langle y, x \rangle = - \langle x, y \rangle$, so $\langle x, x \rangle = 0$, and for each $x \ne 0$ there is a $y$ with $\langle x, y \rangle \ne 0$. We show by induction on the dimension that a space with such a form has an even dimension. For dimension $0$ this is true. Otherwise choose $x \ne 0$ and $y$ with $\langle x, y \rangle = 1$. As $\langle x, x \rangle = 0$, $y$ is no multiple of $x$. Let $W$ be the space of all $w$ with $\langle x, w \rangle = \langle y, w \rangle = 0$. For each $v$ the vector
$$w = v - \langle x, v \rangle \, y + \langle y, v \rangle \, x$$
lies in $W$. And a combination $\alpha x + \beta y$ in $W$ has $\beta = \langle x, \alpha x + \beta y \rangle = 0$ and also $\alpha = 0$. So $V_1$ is the direct sum of the plane of $x, y$ and $W$. If $w \ne 0$ is in $W$, some $v$ has $\langle w, v \rangle \ne 0$. Write $v$ as a sum of a vector of the plane and one of $W$. The first does not contribute. So the form on $W$ forgets no vector, and $\dim W$ is even by induction.

*The sum.* $H_1$ has the same dimension as $H^1$. So $V - E + F = 1 - \dim H_1 + 1 = 2 - \dim H_1$ is even and at most $2$.
:::

## Problems

:::write seven proof | Why seven towns?
Let a closed surface be made of $V$ towns, $E$ roads and $F$ fields with three sides, in such a way that two towns are joined by at most one road, and let $\chi = V - E + F$.

1. Show that $E = 3 (V - \chi)$.
2. Conclude that a tyre needs at least seven towns, and a projective plane at least six.
3. What is the picture if a surface has as few towns as that inequality allows, with equality?
+++ hint
Count the pairs of a field and a road on its border in two ways.
+++
1. Each field has three roads, and each road lies on two fields. So $3 F = 2 E$. Then $\chi = V - E + \frac 23 E = V - \frac 13 E$.
2. There are at most $\frac{V(V-1)}{2}$ roads. For the tyre $\chi = 0$, so $3V \le \frac{V (V - 1)}{2}$, and since $V > 0$ this means $V \ge 7$. For the projective plane $\chi = 1$, so $3 (V - 1) \le \frac{V(V - 1)}{2}$, and since $V > 1$ this means $V \ge 6$.
3. Then each two towns are neighbours. So it is with the tyre with seven towns and with the projective plane with six.
:::

:::write six proof | Dimension six
Let $K$ be as in the theorem on Poincaré duality, with signs for which the borders cancel, and let $n = 6$. Show that the alternating sum of the numbers of simplices is even.
+++ hint
$H^3$ is the only one that has no other partner than itself. What is $y \cup x$ for classes of degree three?
+++
Let $b_p = \dim H_p(K; \mathbb{Q}) = \dim H^p(K; \mathbb{Q})$. By duality $b_p = b_{6 - p}$. So the alternating sum is $2 b_0 - 2 b_1 + 2 b_2 - b_3$.

For $x, y$ in $H^3$ we have $y \cup x = (-1)^{9} \, x \cup y = - x \cup y$. So the total of $x \cup y$ is a form on $H^3$ that changes its sign if the arguments are exchanged. By duality it forgets no vector. Such a form exists only in even dimensions. So $b_3$ is even, and with it the whole sum.
:::
