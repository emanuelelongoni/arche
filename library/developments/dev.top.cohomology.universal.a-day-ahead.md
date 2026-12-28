---
id: dev.top.cohomology.universal.a-day-ahead
title: What can one measure on a round trip?
status: draft
commission: the reading "what-one-measures-on-round-trip" of the inquiry "cohomology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.cohomology.universal.a-day-ahead/checks/
mathematics: dev.top.cohomology.universal.a-day-ahead/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Phileas Fogg travels around the world, always to the east. Wherever he arrives, he sets his watch by the sun. In Bombay he puts it forward by about $5$ hours, in Yokohama by $4$ more, in San Francisco by $7$, and back in London by the last $8$. His friends in the club would confirm each of these changes. But $5 + 4 + 7 + 8 = 24$. His diary has one day more than theirs, he is [a day ahead][^verne], and this wins him his bet.

[^verne]: So it goes in *Around the World in Eighty Days* by Jules Verne. The hours are rounded.

Each single step was right, and the sum is wrong. So where is the mistake?

:::write guess line
Where did Fogg make a mistake, if he made one? Could the same happen on every planet?
:::

## Differences without a source

Write down what Fogg did as a *table*. It has a number for each road, the amount by which one puts the watch forward on it. Whoever travels backwards puts the watch back by the same amount, so $f[v, u] = - f[u, v]$.

Now suppose that there were a clock in each town, and that the number on a road said how much later it is at its end:
$$f[u, v] = g(v) - g(u).$$
Then [on a round trip everything cancels][^clocks]. The clock of each town is added once, on arrival, and subtracted once, on departure. The sum is $0$, whatever the clocks show.

[^clocks]: ![clocks]
  The clocks stand in the towns, their differences on the roads.

So Fogg's table does not come from clocks, if a clock shows a number. One can see it in another way too. Start in London with $0$. Then Bombay must show $5$, Yokohama $9$, San Francisco $16$, and London $24$. But London shows $0$. *Each number of the table is a difference, and there is nothing of which they are the differences.*

:::pause
Is there always a mistake somewhere if a table has the sum $0$ on some round trips and another sum on others? And if the sum is $0$ on every round trip, how does one find the clocks?
+++
There need not be a mistake. The table simply does not come from clocks.

If the sum is $0$ on every round trip, let a town $u_0$ show $0$, and let every other town show the sum along some way from $u_0$ to it. Two ways to the same town give the same sum, since the one way there and the other way back are a round trip. Then the difference between two neighbours is the number on their road. If the net is in several pieces, do this in each piece.
:::

So a table comes from clocks *if and only if* it gives $0$ on every round trip. But there are very many round trips. Can one not check it nearer to home?

## Around a single field

Fogg's four towns lie on a circle, and nobody asked what lies between the roads. Let us take a net with fields, with three sides each. If the sum around the field $[u, v, w]$ is $0$, then
$$f[u, v] + f[v, w] = f[u, w],$$
and it does not matter for the watch on which side of the field one travels. We say that the table does not *disagree* around this field.

Clocks never disagree around a field. What about the converse? Assume that a table does not disagree around any field. Then one may push a trip over a field, and its sum stays the same. So *the sum on a round trip depends only on* [its class][^class].

[^class]: *Recall.* Two round trips are in the same class if their difference is a combination of borders of fields. The classes form the group $H_1$. [Which round trips go around a hole?](/read/dev.top.simplicial.torus.seven-towns)

Now give the earth [two more towns][^north], one at each pole, and join each of them with the four ports. This makes eight fields. Every round trip on this earth is a combination of borders. So whatever numbers we write on the new roads, if they never disagree around a field, then the sum along the equator is $0$.

[^north]: ![north]
  The northern half from above. Along the rim the watch goes forward by 24 hours.

:::pause
Fogg's numbers on the equator have the sum $24$. Try to choose the four numbers on the roads to the north pole so that no field disagrees. What goes wrong?
+++
Let $n_i$ be the number on the road from the port $i$ to the pole, and $f_i$ the number from port $i$ to the next one. The field between them asks for $f_i + n_{i+1} = n_i$. Add these equations up over the four fields. Each $n_i$ stands once on the left and once on the right, so $f_1 + f_2 + f_3 + f_4 = 0$. But the sum is $24$.
:::

*So on a round earth the hours must disagree around at least one northern field, and around at least one southern field.* They do. At a pole the sun does not say what time it is, since all the hours of the day meet there. If the planet is a sphere, the trouble cannot be removed. It can only be moved to another place.

::drills clocks

## A planet without trouble

On the tyre with seven towns it is different. There we have kept [a diary][^diary], and it had two columns. A step from town $i$ to $i + 1$ was one unit to the right, a step to $i + 2$ one unit up to the left, and a step to $i + 3$ both together. Each column is a table:

| Road | $f$ | $g$ |
|---|---|---|
| $i \to i + 1$ | $1$ | $0$ |
| $i \to i + 2$ | $0$ | $1$ |
| $i \to i + 3$ | $1$ | $1$ |

[^diary]: ![net]
  The tyre, unrolled, with the numbers of $f$.

Around the field $\lbrace i, i+1, i+3 \rbrace$ both columns agree, since $1 + 0 = 1$ and $0 + 1 = 1$, and around $\lbrace i, i + 2, i + 3 \rbrace$ too. But on the trip $1 \to 2 \to 3 \to 1$ the first one has the sum $2$ and the second one $-1$. So neither of them comes from clocks. *On the tyre one can put the watch forward and be right around every field, and come home with another time.*

If one changes a table by the differences of some clocks, it looks quite different, and yet no round trip notices.

::live top-cohomology/own-table

So we should not count such a change. Two tables without disagreement are the same measurement if they differ by clocks. This is the same agreement as for round trips, seen from the other side, and it has the same form. A table can be applied to every sum of roads, so it is a linear function on the chains of dimension one, and disagreement is measured by [first taking the border][^delta]:
$$(\delta f)(c) = f(\partial c).$$

[^delta]: *Recall.* The chains $C_n$ are the sums of simplices of dimension $n$. The border of $[u, v, w]$ is $[u, v] + [v, w] - [u, w]$, and a border has no border. [Why has a boundary no boundary?](/read/dev.top.simplicial.boundary.no-rim)

For clocks $g$ this gives $(\delta g)[u, v] = g(v) - g(u)$, and for a table $f$ on the roads $(\delta f)[u, v, w]$ is the sum around the field. Nothing in this needs the dimension one. Take the numbers from a field or any commutative ring $R$.

:::atom top.cohomology.cochains | Tables in every dimension
A *cochain* of degree $n$ is a linear map $f : C_n(K) \to R$, and $\delta f = f \circ \partial$. If $\delta f = 0$, it is a *cocycle*. If $f = \delta g$, it is a *coboundary*. Because $\partial \partial = 0$, also $\delta \delta = 0$, so each coboundary is a cocycle. The cocycles modulo the coboundaries are the *cohomology* $H^n(K; R)$.
:::

A cocycle has a value on each class of cycles, and a coboundary has the value $0$ on all of them. Do the values tell everything?

## Every choice of values

Let the numbers come from a field, say the rational ones. We know that on the tyre the classes of round trips have two independent ones among them. Can one prescribe what a table should measure on them? And if two tables measure the same on every round trip, do they differ only by clocks?

:::atom top.cohomology.universal | Over a field, cohomology is the dual of homology
Let $K$ be a finite simplicial complex and $R$ a field. If the class of a cocycle $f$ sends the class of a cycle $z$ to $f(z)$, then $H^n(K; R)$ becomes [the dual space][^dual] of $H_n(K; R)$.
:::

[^dual]: *Recall.* The dual space of $V$ consists of the linear functions $V \to R$. If $V$ has a finite dimension, it has the same one. [Which measurements read off the coordinates?](/read/dev.lin.dual.basis.three-heights)

For $n = 1$ the second question has been answered already. If a table gives $0$ on each round trip, one finds the clocks by walking. In a higher dimension one cannot walk, but there is a way to say the same without a path. Let $f$ be zero on all cycles of dimension $n$. Then $f(c)$ depends only on the border of $c$, because two chains with the same border differ by a cycle. So $f(c) = g(\partial c)$ for a linear function $g$, which is so far defined only on borders. Over a field a linear function on a subspace [can be extended][^extend] to the whole space. The extended $g$ is a cochain of degree $n - 1$, and $f = \delta g$.

[^extend]: Choose a basis of the subspace and complete it to a basis of the space. On the new vectors the function may have any values.

The first question is answered by the same remark. The values on the classes are a linear function on the cycles that is zero on the borders. It is defined on a subspace of the chains. Extend it to all chains. The extension is still zero on the borders, so it is a cocycle, and on the cycles it has the prescribed values. $\blacksquare$

So over a field cohomology has no new numbers in store. On the tyre each measurement is $x f + y g$ up to clocks, with exactly one pair $(x, y)$, and it gives $x a + y b$ on a trip with the sum of steps $(a, b)$. On a sphere each measurement comes from clocks. *One may ask why anybody should want the dual of a space that is already known.* One reason is Fogg. A cycle that is no border is hard to recognise, since one would have to try all chains. But a single table without disagreement, with a sum that is not zero, proves it at once.

::drills values

## Only whole numbers

At one place the proof used that one can divide. A linear function on a subgroup cannot always be extended if its values must be whole numbers. On the group $2\mathbb{Z}$ let $2 \mapsto 1$. On $\mathbb{Z}$ this would ask for $1 \mapsto \frac 12$.

This matters where a trip must be made twice before it is a border. We know such a surface, [the projective plane][^plane] with six towns. It has a round trip $w$ that is no border, but $2w$ is one. Let $f$ be a table of whole numbers that never disagrees around a field. Then
$$2 f(w) = f(2 w) = 0, \quad \text{so} \quad f(w) = 0.$$
Whole numbers do not see this trip. All these tables come from clocks, and $H^1$ is $0$, although $H_1 \cong \mathbb{Z}/2$ is not.

[^plane]: *Recall.* Five of its fields form a disc around the town $c$, the other five a Möbius band, whose middle is $w$. [Can one count the holes of a whole from two halves?](/read/dev.top.simplicial.mayer-vietoris.two-tubes)

Is the trip lost? Look one dimension higher, at tables that give a number to each field, with a sign for the sense in which one goes around it. Such a table is always a cocycle, since there is nothing of dimension three. Which of them are of the form $\delta f$?

:::pause
Let $f$ be a table on the roads. Change the number on one road by $1$. What happens to $\delta f$, and what happens to the total of $\delta f$ over all ten fields, if you only ask whether it is even or odd?
+++
The road lies on two fields. So two of the numbers of $\delta f$ change, each by $1$ or $-1$. The total changes by $-2$, $0$ or $2$, and it stays even or odd as it was. If one begins with $f = 0$, the total is $0$. So *the total of* $\delta f$ *is always even*.

Hence the table with $1$ on one field and $0$ on the others is not a $\delta f$.
:::

There is the lost trip again. Twice this table is a $\delta f$, so it has the same order two as $w$, but it lives on the fields. The smallest example shows [why][^ladder]. Let there be one generator in dimension two and one in dimension one, and let the border of the first be twice the second. The holes sit below, for the generator in dimension one is a cycle and only its double is a border. Now read the same multiplication by $2$ upwards. The function that is $1$ on the lower generator goes to the function that is $2$ on the upper one. What is left over sits above.

[^ladder]: ![ladder]
  Downwards the border, upwards $\delta$. Both multiply by 2, but the rest is left at the other end.

:::atom top.cohomology.universal | Whole numbers: the finite part moves up
Let $H_n(K; \mathbb{Z}) \cong \mathbb{Z}^{b_n} \oplus T_n$ with finite groups $T_n$, and $T_{-1} = 0$. Then $H^n(K; \mathbb{Z}) \cong \mathbb{Z}^{b_n} \oplus T_{n-1}$.
:::

In fact there are no other examples than the small ones. By [elimination with whole numbers][^smith] one can choose bases of the chain groups for which the complex falls into pieces, each with a single generator, or with two and a multiplication by some $d \ge 1$ between them. In each piece one reads the result off.

[^smith]: This is Smith's normal form of the matrix of $\partial$. [The proof in full](/atom/top.cohomology.universal.proof)

::drills whole

## A hand on a dial

What does a table of whole numbers without disagreement measure, if not hours? Think of a dial at each place of a space, with one hand. If one moves about, the hand turns continuously. Travel along a road and count the turns. The result need not be a whole number, because the hand points in different directions at the two ends. So let each town choose a number for its direction, and subtract the difference of these numbers. What remains is a whole number for each road. Around a field these numbers have the sum $0$, for one can fill the field, and [a loop that can be contracted does not turn][^turns]. Another choice of the numbers at the towns changes the table by clocks.

[^turns]: The direction of the hand on the whole triangle can be described by a continuous real function. On the way around, this function comes back to its value.

:::atom top.cohomology.circle | The measurements in whole numbers are the dials
Let $K$ be a finite simplicial complex. This construction gives a bijection between the continuous maps from $K$ to the circle, up to homotopy, and the group $H^1(K; \mathbb{Z})$.
:::

*Why does each table come from a dial?* Let the hand point up at every town. Along each road let it turn evenly, as many times as the table says. Around a field it makes $0$ turns in all, and this is what one needs [to continue it over the field][^fill]. In a tetrahedron and in higher simplices the same formula works.

[^fill]: At the point $x$ of a simplex with the corner $v$ let the hand have made $\sum_w x(w) \, a[v, w]$ turns, where the $x(w)$ are the barycentric coordinates and $a$ is the table. Another corner $v'$ changes this by the whole number $a[v, v']$.

*Why do two dials with the same class differ only by a deformation?* Take the difference of the two directions. Its table comes from clocks. So one can choose the numbers at the towns so that the table is zero. Then the number of turns is a continuous real function on the whole space, and a real function $h$ can be shrunk to zero, through $s h$ with $s$ from $1$ to $0$.

On the tyre there is therefore, up to deformation, exactly one dial for each pair of whole numbers, one for the turns along each of two basic trips. On the sphere and on the projective plane every dial can be deformed until all its hands are parallel.

And Fogg? The time of the sun is a dial. At each place on earth the hand of the sun's clock points somewhere, and if one moves a little, it turns a little, [except at the two poles][^hands]. Along the equator it turns once. If there were a sensible time at the poles too, there would be a dial on the whole sphere, and it could be deformed until all hands are parallel. But then it would not turn along the equator, since a number of turns that changes continuously does not change at all.

[^hands]: ![hands]
  The hands of the sun's clocks around the north pole, all at the same moment.

:::recall guess
There is no mistake. Each change of the watch was right, but the changes are not the differences of numbers at the towns. On a planet like a tyre this can happen without any trouble. On a sphere it needs a place without a time.
:::

So one must cut. Today the cut runs through the Pacific, and whoever crosses the date line going east counts the same day twice. Fogg crossed the ocean without doing so.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A table on the roads comes from numbers at the towns if and only if it gives $0$ on every round trip.
- If it only gives $0$ around each field, its sum on a round trip depends on the class of the trip. Whether it comes from clocks is then a question about the holes.
- Over a field one can prescribe the values on the classes of cycles as one likes, and they determine the table up to a coboundary.
- With whole numbers a class of finite order cannot be measured. It comes back one dimension higher.
- Tables of whole numbers on the roads, up to clocks, are maps to the circle, up to deformation.
:::

:::write whole-proof proof | Every choice of values
Let $K$ be a finite simplicial complex and $R$ a field. Prove that $H^n(K; R)$ is the dual space of $H_n(K; R)$, by the map that sends the class of $f$ to the function $[z] \mapsto f(z)$.
+++ hint
First show that the value does not depend on the choice of $f$ and $z$ in their classes.
+++ hint
Then you need two extensions of a linear function, one from the cycles and one from the borders.
+++
Let $Z_n$ be the cycles and $B_n$ the borders in $C_n$.

*It is well defined.* Let $\delta f = 0$. Then $f(\partial c) = (\delta f)(c) = 0$, so $f$ vanishes on $B_n$, and $f(z)$ depends only on the class of $z$. If $f = \delta g$, then $f(z) = g(\partial z) = 0$ for each cycle $z$. So the function depends only on the class of $f$. It is linear in $z$ and in $f$.

*Every linear function occurs.* A linear function on $H_n = Z_n / B_n$ is a linear function on $Z_n$ that vanishes on $B_n$. Since $R$ is a field, it can be extended to a linear function $f$ on $C_n$. It vanishes on $B_n$, so $\delta f = f \circ \partial = 0$. It has the prescribed values.

*Only the class zero gives zero.* Let $f$ vanish on $Z_n$. If $\partial c = \partial c'$, then $c - c'$ is in $Z_n$, so $f(c) = f(c')$. Hence $g(\partial c) = f(c)$ defines a function on $B_{n-1}$, and it is linear. Extend it to $C_{n-1}$. Then $f = g \circ \partial = \delta g$. For $n = 0$ all chains are cycles, so $f = 0$.
:::

## Problems

:::write whole-tables proof | Two tables of whole numbers
On the tyre with seven towns the classes of the trips with the sums of steps $(2, -1)$ and $(1, 3)$ are a basis of $H_1 \cong \mathbb{Z}^2$.

1. Find rational numbers $x$ and $y$ for which the table $x f + y g$ has the value $1$ on the first class and $0$ on the second.
2. Its entries are fractions. Change it by clocks, so that all entries become whole numbers.
3. Does each table of whole numbers without disagreement differ by clocks with whole numbers from some $x f + y g$ with whole $x$ and $y$?
+++ hint
What does your table say for a step by $1$? If the clock of town $i$ shows $c \, i / 7$ for $i = 0, \dots, 6$, how do the entries change modulo $1$?
+++
1. The conditions are $2x - y = 1$ and $x + 3y = 0$. So $x = \frac 37$ and $y = - \frac 17$.
2. The entries for the steps by $1$, $2$, $3$ are $\frac 37$, $- \frac 17$, $\frac 27$. Let the clock of town $i$ show $\frac{4 i}{7}$ for $i = 0, \dots, 6$. Along a step by $s$ the difference of the clocks is $\frac{4s}{7}$ up to a multiple of $4$, so up to a whole number. And $\frac 37 + \frac 47 = 1$, then $- \frac 17 + \frac 87 = 1$ and $\frac 27 + \frac{12}{7} = 2$. All entries are whole numbers now. The values on the classes have not changed.
3. No. For whole $x$ and $y$ the values on the two classes are $2x - y$ and $x + 3y$, and $3(2x - y) + (x + 3y) = 7x$ is divisible by $7$. For the table in the second part it is $3$.
:::

:::write network proof | A net without fields
Let a net have $v$ towns and $e$ roads, no fields, and let it be connected. Take numbers from a field.

1. How large is the space of all tables? How large is the space of the tables that come from clocks?
2. So how many numbers must one know to know a table up to clocks? Find roads on which one can read them off.
+++ hint
When do two choices of clocks give the same table?
+++ hint
Take enough roads to reach every town, but so few that they contain no round trip.
+++
1. All tables are a space of dimension $e$, for each number on a road is free. The clocks are a space of dimension $v$. Two choices of clocks give the same table if and only if their difference is the same number at all towns, because the net is connected. So the tables that come from clocks have the dimension $v - 1$.
2. There are $e - v + 1$ numbers. Choose a tree that contains all towns. It has $v - 1$ roads. By walking along the tree one finds clocks that explain the numbers on it. Subtract them. Now the table is zero on the tree. On the $e - v + 1$ other roads the numbers are free. If two such tables differ by clocks, these clocks are equal along the tree, so they all are equal, and the tables are the same.
:::
