---
id: dev.top.simplicial.torus.seven-towns
title: Which round trips go around a hole?
status: draft
commission: the reading "which-loops-go-round-a-hole" of the inquiry "homology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.simplicial.torus.seven-towns/checks/
mathematics: dev.top.simplicial.torus.seven-towns/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

There is a small planet in the shape of a tyre. It has seven towns, numbered from $0$ to $6$. Each town is joined to each other town by a road of its own, and no two roads cross. That makes $21$ roads. Between the roads lie $14$ fields, each with three sides.

On a flat map [this fails already for five towns][^flat]. On the tyre there is room.

[^flat]: Four towns in the plane can be joined, each with each, without a crossing. Five cannot. This is [a theorem on graphs](/atom/comb.graphs.k5).

A round trip through three towns is given by the three towns. So there are $\binom{7}{3} = 35$ of them, if we do not care about the direction. On $14$ of them one travels around a single field. On the other $21$ one does not. Is there a hole inside? Do some of them go around the same hole?

:::write guess line
How many really different ones are there among the $21$? Say what "different" should mean.
:::

## The rule of the roads

First we need the map. The rule is short. From town $i$ there are roads to $i + 1$, $i + 2$ and $i + 3$, and these numbers are read modulo $7$, so that after $6$ comes $0$. The fields are the triangles
$$\lbrace i, i + 1, i + 3 \rbrace \quad \text{and} \quad \lbrace i, i + 2, i + 3 \rbrace$$
for each $i$ modulo $7$.

:::pause
Is each pair of towns joined by exactly one road? How many fields lie at each road?
+++
The difference of two towns modulo $7$ is $\pm 1$, $\pm 2$ or $\pm 3$, and these are six different numbers. So each pair is of the form $i$, $i + s$ with exactly one $s$ from $1, 2, 3$ and exactly one $i$.

Two fields lie at each road. At the road from $i$ to $i + 3$ these are the two fields in the rule. At the road from $i$ to $i + 1$ they are $\lbrace i, i+1, i+3 \rbrace$ and $\lbrace i - 2, i, i + 1 \rbrace$. At the road from $i$ to $i + 2$ they are $\lbrace i, i + 2, i + 3 \rbrace$ and $\lbrace i - 1, i, i + 2 \rbrace$.
:::

Why is this a tyre? [Unroll it][^plane]. Take the plane, divided into triangles, and write a number at each corner. A step to the right adds $1$, and a step up to the left adds $2$, all modulo $7$. Then a step up to the right adds $3$. Each triangle in the plane has the corners $i$, $i+1$, $i+3$ or $i$, $i+2$, $i+3$.

Now cut out a strip of $14$ triangles, seven of each kind. It contains each field once. Its left side and its right side are the same road from $0$ to $2$. Glue them, and you have a tube. The lower rim passes the towns $0, 1, \dots, 6$, and the upper rim passes the same towns, on the same roads. So [glue the rims too][^torus], after a turn by two towns. The result is a tyre.

[^plane]: ![plane]
  The unrolled map. The shaded strip contains each field once.

[^torus]: The set of glued points gets its open sets from the strip. [How are points glued?](/read/dev.top.built.quotient-map.the-superfluous-point)

:::note
*A real tyre with flat fields.* One can even build it from fourteen flat triangles, with seven corners in space, so that no two of them cut each other. Ákos Császár found this solid in 1949. We shall not use it.
:::

## When are two round trips the same?

Give each road the direction from $i$ to $i + 1$, $i + 2$ or $i + 3$, and write a trip as the sum of its roads, with a minus sign for a road that is travelled backwards. A round trip is then a [cycle][^cycle]. If one goes around a single field, it is the border of this field.

[^cycle]: *Recall.* The border of an edge $[a, b]$ is $[b] - [a]$, the border of a triangle $[a, b, c]$ is $[b, c] - [a, c] + [a, b]$. A sum of edges with the border $0$ is a cycle. Each border is a cycle. The group of the cycles modulo the borders is the homology $H_1$. [Why has a boundary no boundary?](/read/dev.top.simplicial.boundary.no-rim)

If I may push a trip over a field, I change it by the border of this field. We do not want to count this as a new trip. So let two trips be the same if their difference is a combination of borders of fields. *How many different ones there are is then a question about the group* $H_1$, and it can be calculated: there are $21$ edges, and $14$ borders among their combinations.

One can do it by elimination, as with any system of linear equations. Let us first do it with our eyes.

## Count your steps

Travel on the tyre, and keep a diary of your steps [on the unrolled map][^diary]. A step from $i$ to $i + 1$ is one unit to the right, so write $(1, 0)$. A step from $i$ to $i + 2$ is one unit up to the left, so write $(0, 1)$. A step from $i$ to $i + 3$ leads to the same place as these two together, so write $(1, 1)$. For a step backwards write the negative. At the end add everything up.

[^diary]: ![diary]
  The trip $1 \to 3 \to 5 \to 1$, unrolled. It ends at a town $1$, but not at the same place of the plane.

If one goes around a field, one has $(1, 0) + (0, 1) - (1, 1) = (0, 0)$. This is clear on the map: around a triangle one comes back to the same place. So the borders of the fields contribute nothing, and *two trips that count as the same have the same sum*. The sum belongs to the class.

:::pause
You travel from $1$ to $3$ to $5$ and back to $1$. What is your sum? Does your trip bound a part of the planet, made of some of the fields?
+++
From $1$ to $3$ and from $3$ to $5$ it is $(0, 1)$ each. From $5$ to $1$ it is a step by $+3$, since $5 + 3 = 8$. So the sum is $(0, 2) + (1, 1) = (1, 3)$.

It is not $(0, 0)$. So the trip is not a combination of borders. No collection of fields has it as its border.
:::

Which sums $(a, b)$ can a round trip have? A step to the right changes the number of the town by $1$, a step in the second direction by $2$. At the end the town is the same as at the beginning. So $a + 2b$ must be divisible by $7$. And each such pair occurs: go $a$ steps in the first direction and $b$ steps in the second, and you are back.

It remains to see that nothing is lost.

:::atom top.simplicial.torus | The round trips on the tyre
A sum of roads without a border is a combination of borders of fields exactly if its sum of steps is $(0, 0)$. So $H_1$ of the tyre with seven towns is isomorphic to the group of all pairs $(a, b)$ of whole numbers for which $a + 2b$ is divisible by $7$. This group has the basis $(2, -1)$, $(1, 3)$, so $H_1 \cong \mathbb{Z}^2$.
:::

*Why is nothing lost?* Every cycle is a sum of round trips, and one can travel to each of them from town $0$ and return on the same way. So one round trip from $0$ is enough. Look at it on the map. Replace each diagonal step by its two sides. This changes the trip by the border of one field. Now there are only steps to the right or left, and steps in the second direction. If two different ones follow each other, they are two sides of a [small parallelogram][^swap]. One may take the other two sides, for between them lie two fields.

[^swap]: ![swap]
  Two sides of a parallelogram may be replaced by the other two. The difference is the border of the two fields.

So the order of the steps does not matter. *Up to borders only the total counts.* If the total is $(0, 0)$, one can sort the steps until they cancel, and nothing is left. Then the trip was a combination of borders.

::drills steps

::live top-simplicial/own-trip

## Three kinds of round trips

Back to the question. A round trip through three towns that is not a field has [one of these three forms][^kinds], for some $i$:

[^kinds]: ![kinds]
  The three kinds, unrolled. The third arrow is the sum of the first two.

| Trip | Sum of steps |
|---|---|
| $i \to i+1 \to i+2 \to i$ | $(2, -1)$ |
| $i \to i+2 \to i+4 \to i$ | $(1, 3)$ |
| $i \to i+3 \to i+6 \to i$ | $(3, 2)$ |

There are seven of each kind, one for each $i$, and $7 + 7 + 7 + 14 = 35$. So up to the direction there are three different ones. But look at the sums:
$$(2, -1) + (1, 3) = (3, 2).$$
The third kind is the first and the second together. *There are two independent ones, and everything else is made of them.*

:::recall guess
Twenty-one trips are of three kinds, if we do not care about the direction, and the third is the sum of the first two. So the tyre has two independent ways around.
:::

## Cut out a field

The word "hole" is not used here as in daily life. Let us make a hole. Cut one field out of the tyre, say $\lbrace 0, 1, 3 \rbrace$, but leave its three roads.

:::pause no
Is there now a new round trip that is not a combination of borders of the remaining fields?
+++
One expects the rim of the hole, $0 \to 1 \to 3 \to 0$. But this rim is also the border of all the *other* thirteen fields together.

Give each field the sense of going round that a watch lying on the planet has. Then two neighbouring fields pass their common road in opposite directions. So the sum of the borders of all $14$ fields is $0$. Hence the border of one of them is minus the sum of the borders of the other thirteen. Nothing new has appeared.
:::

Something has disappeared. On the whole tyre the sum of all $14$ fields is a cycle of dimension two, and there is nothing of dimension three whose border it could be. After the cut the sum of the remaining fields has a rim. So $H_2$ was $\mathbb{Z}$, and now it is $0$. *The first cut opens the tyre and makes no new way around. The second cut makes one.*

::live top-simplicial/cut-fields

::drills cut

## Without a map

On the tyre we were lucky, because it could be unrolled. For an arbitrary net one calculates. Edges are the unknowns, and each triangle is an equation that says that its border counts as zero. So each triangle allows one to eliminate an edge. On our planet let $x_i$, $y_i$, $z_i$ be the roads from $i$ to $i + 1$, $i + 2$, $i + 3$. The fields say
$$z_i = x_i + y_{i + 1} \quad \text{and} \quad z_i = y_i + x_{i + 2}.$$

:::pause
Eliminate the $z_i$. What do the remaining equations say about $u_i = y_i - x_i - x_{i + 1}$?
+++
We get $y_{i + 1} - y_i = x_{i + 2} - x_i$. Hence $u_{i + 1} - u_i = (y_{i+1} - y_i) - x_{i + 2} + x_i = 0$. So all $u_i$ are the same element $u$.

So modulo borders all edges are combinations of $x_0, \dots, x_6$ and $u$, and there is no further equation. Here $u$ is minus the class of the trip $i \to i + 1 \to i + 2 \to i$. Among these combinations the cycles are those in which $x_0, \dots, x_6$ have equal coefficients. So $H_1$ is generated by $u$ and $x_0 + \dots + x_6$, the trip through all towns in their order.
:::

This way needs no idea, and a computer can do it. It gives the same group, with another basis: the sums of steps are $(-2, 1)$ and $(7, 0)$.

:::note
*Edges generate, triangles relate.* An abelian group is often given in this way, by generators and equations between them. Every finite list of equations with whole numbers can be solved by elimination, and the result is a sum of groups $\mathbb{Z}$ and $\mathbb{Z}/n$. We shall soon meet a surface for which a $\mathbb{Z}/2$ appears.
:::

## What the group does not say

If two spaces have the same homology, are they of the same shape?

:::atom top.simplicial.false-homology | False: homology determines the shape
Take [two triangles without their inside][^two], once far apart, and once with a common corner, but then with one more single point beside them. In both cases there are two pieces and two independent ways around, and nothing of higher dimension. So all homology groups are the same.

But the first space consists of two circles, and one piece of the second is a single point. So they are not homeomorphic.
:::

[^two]: ![two]
  Two spaces with the same homology groups.

A group has no memory of which way around lies in which piece. What homology gives is a test in one direction. *Different groups prove that two nets have different shapes. Equal groups prove nothing.* That the first half is true is not clear yet, for two nets can be made of quite different triangles on the same surface.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two round trips count as the same if their difference is a combination of borders. The classes form the group $H_1$.
- To show that a trip is not a border, find something that adds up along trips and is zero around each triangle.
- To show that it is one, change it step by step, one triangle at a time.
- A hole that one cuts need not give a new class. Its rim may be the border of the rest.
- For any finite net the homology can be computed by elimination.
:::

:::write whole-proof proof | Only the total counts
Prove that a round trip on the tyre with seven towns is a combination of borders of fields if and only if its sum of steps is $(0, 0)$.
+++ hint
For one direction look at one field. For the other, exchange neighbouring steps.
+++
*Only if.* The sum of steps can be extended to all combinations of roads. For a field $\lbrace i, i+1, i+3 \rbrace$ the border is $x_i + y_{i+1} - z_i$, with the sum $(1, 0) + (0, 1) - (1, 1) = (0, 0)$. For $\lbrace i, i+2, i+3 \rbrace$ it is $y_i + x_{i+2} - z_i$, again with the sum $(0, 0)$. So each combination of borders has the sum $(0, 0)$.

*If.* We calculate modulo borders. First replace each step $z_i$ by $x_i$ followed by $y_{i+1}$, and backwards in the same way. This does not change the sum of steps. Now we have only steps by $\pm 1$ and $\pm 2$. By the two kinds of fields $x_i + y_{i+1}$ and $y_i + x_{i+2}$ are the same, since both are $z_i$. These are the two ways from $i$ to $i + 3$ around a small parallelogram. So if a step by $\pm 1$ and one by $\pm 2$ follow each other, they are two neighbouring sides of such a parallelogram, and one may go along the other two sides. This exchanges the two steps. (For opposite signs one goes around the same parallelogram from another corner.)

After finitely many exchanges all steps by $\pm 1$ come first. If a step is followed by the same step backwards, leave both out. At the end there are $\lvert a \rvert$ steps in one direction and $\lvert b \rvert$ steps in the other, where $(a, b)$ is the sum. If it is $(0, 0)$, no step is left, and the trip is $0$ modulo borders.
:::

## Problems

:::write all-seven proof | A tour through all towns
1. Calculate the sums of steps of the three tours $0 \to 1 \to 2 \to \dots \to 6 \to 0$, then $0 \to 2 \to 4 \to 6 \to 1 \to 3 \to 5 \to 0$ and $0 \to 3 \to 6 \to 2 \to 5 \to 1 \to 4 \to 0$.
2. Write each of them as a combination of the two basic classes $(2, -1)$ and $(1, 3)$.
3. Can two of the three classes together generate $H_1$?
+++ hint
The first tour consists of seven steps $(1, 0)$.
+++
1. The sums are $7 \cdot (1, 0) = (7, 0)$, $7 \cdot (0, 1) = (0, 7)$ and $7 \cdot (1, 1) = (7, 7)$. For the second and the third tour note that $5 + 2$ and $4 + 3$ are $0$ modulo $7$.
2. $(7, 0) = 3 \, (2, -1) + (1, 3)$, $(0, 7) = -(2, -1) + 2 \, (1, 3)$, and $(7, 7) = 2 \, (2, -1) + 3 \, (1, 3)$.
3. No. All three lie in the group of the pairs in which both numbers are divisible by $7$. The class $(2, -1)$ does not.
:::

:::write holes proof | How many cuts, how many ways around?
Cut $k$ fields out of the tyre with seven towns, $1 \le k \le 14$, and leave all roads and towns.

1. Show that no combination of the remaining fields except $0$ has the border $0$.
2. Conclude that $H_1$ of what is left is isomorphic to $\mathbb{Z}^{k + 1}$, if you may use that $H_1$ is free. *You may calculate with rational numbers and only find the dimension.*
3. Test the result for $k = 1$ and for $k = 14$.
+++ hint
If two fields have a common road, compare their coefficients in a combination without border.
+++ hint
How many independent cycles has the network of roads alone?
+++
1. Give all fields the same sense of going round. In a combination without a border two fields with a common road have the same coefficient, since at this road only these two meet, and they pass it in opposite directions. If at a road one field has been cut out, the other one has the coefficient $0$. From each remaining field one can go over roads from field to field to one that has been cut out. The last field before it has the coefficient $0$, and so have all fields on the way.
2. The network of roads has $21 - 7 + 1 = 15$ independent cycles. By the first part the borders of the $14 - k$ remaining fields are independent. So the dimension over the rational numbers is $15 - (14 - k) = k + 1$.
3. For $k = 1$ it is $2$, as on the whole tyre. For $k = 14$ it is $15$, the number for the network alone.
:::
