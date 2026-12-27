---
id: dev.top.sheaves.nerve.impossible-triangle
title: What does the pattern of the overlaps know?
status: draft
commission: the reading "what-pattern-of-overlaps-know" of the inquiry "sheaves" in docs/proposals/levels, asked for in issue 1582
checks: dev.top.sheaves.nerve.impossible-triangle/checks/
mathematics: dev.top.sheaves.nerve.impossible-triangle/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: top.sheaves.cech, capability: apply}
  - {atom: top.choices.classes, capability: apply}
  - {atom: comb.heights.loops, capability: apply}
---

Look at [this triangle][^triangle], made of three straight wooden bars. Cover two of its corners with your hands. What is left is a perfectly good picture of a corner: two bars that meet at a right angle. Now uncover another corner and cover this one. Again you see a good picture. It is so for each of the three.

[^triangle]: ![triangle]
  Three bars. Each corner by itself is a good picture of two bars that meet.

Look at two corners at once. They fit together as well: they share a bar, and it is the same bar. But no carpenter can build this triangle. Put your finger on the place where the drawing is wrong.

:::write guess line
Where did you put your finger? Could you have put it somewhere else as well?
:::

## How far away is the wood?

A drawing does not say how far away a thing is. If somebody enlarges an object from your eye, so that each of its points moves away along the line of sight and all distances are multiplied by the same factor, then you see the same picture.

So cut the drawing into three overlapping pieces, one for each corner, and build each corner of real wood. Each model says how far away the wood is that one sees at each point of its piece. Where the pieces $i$ and $j$ overlap, both models show the same part of the same bar. But one may stand behind the other. Suppose that there the wood of model $j$ is $d_{ij}$ times as far away as the wood of model $i$. Say that we have measured
$$d_{12} = 2, \qquad d_{23} = 2, \qquad d_{31} = 2 .$$
We may enlarge each model as a whole, model $i$ by a factor $\lambda_i > 0$. The picture remains as it is. Can we choose the factors so that on each overlap the two models lie at the same distance?

:::pause
By which number is $d_{12}$ multiplied if one enlarges the models? What does this mean for the product $d_{12} \, d_{23} \, d_{31}$?
+++
The factor $d_{12}$ is multiplied by $\frac{\lambda_2}{\lambda_1}$, and the others by $\frac{\lambda_3}{\lambda_2}$ and $\frac{\lambda_1}{\lambda_3}$. The product of these three is $1$. So $d_{12} \, d_{23} \, d_{31}$ does not change. It is $8$. If the models fitted everywhere, all three factors would be $1$, and so would be their product.
:::

So the three corners cannot be put together, although each of them can be built, and any two of them fit after a suitable enlargement. The mistake has a size, namely $8$. But it has no place. *You could have put your finger on any of the bars.*

If you take logarithms to the base $2$, the factors become $1$, $1$ and $1$, and products become sums. Then you have [a tower with three flights of stairs](/read/dev.comb.heights.loops.which-sign-is-wrong), and on each flight stands *one step up*.

:::note
*Who saw this.* Lionel and Roger Penrose made this triangle known in 1958. That its impossibility is an element of a first cohomology group was explained by Roger Penrose in [*On the cohomology of impossible figures*](/atom/x.top.choices.impossible-figure), Structural Topology 17 (1991), 11–16.
:::

::drills four-pieces

## Only the pattern counts

In the calculation we did not use what the pieces look like. We used only which of them overlap. Let us see how far this goes.

Let a space $X$ be covered by finitely many open sets $U_1, \dots, U_m$. Take as sections the functions with values in an abelian group $A$ that are constant near each point. (In the example it was the positive numbers with multiplication.) If a set is [in one piece][^piece], such a function is one constant on it. So let us suppose that each $U_i$ is in one piece, and that each overlap of two or three of them is in one piece or empty.

[^piece]: That is, connected: it is not the union of two disjoint open sets that are not empty. The set where a function that is constant near each point has a given value is open, and so is the set where it has another one.

Then a [cocycle][^cocycle] is nothing but a table: an element $d(i, j)$ of $A$ for any two sets that meet. And a correction is a table of differences $h(j) - h(i)$, with one element $h(i)$ for each set.

[^cocycle]: *Recall.* A cocycle is a family of sections $f_{ij}$ over $U_i \cap U_j$ with $f_{ij} + f_{jk} = f_{ik}$ where three sets meet. The families $b_j - b_i$ are the corrections, and $\check H^1(\mathcal U, F)$ is the group of the cocycles modulo the corrections. [What do all local solutions together make?](/read/dev.top.choices.classes.paper-rings)

So draw a *pattern*. Draw a point for each set $U_i$ and an edge between $i$ and $j$ if $U_i$ and $U_j$ meet. Fill the triangle between $i$, $j$ and $k$ if all three have a common point.

:::aloud
$d(i, j)$ | d of i j
$A^{e - n + 1}$ | A to the e minus n plus one
:::

:::atom top.sheaves.nerve | The pattern decides
Let every set of the cover be non-empty and connected, and let each intersection of several of them be connected or empty. Let $A$ be the whole numbers, the real numbers or another commutative ring, with its addition. Then $\check H^1(\mathcal U, A)$ can be computed from the pattern alone. It is the group of all $d$ that give each directed edge an element of $A$, with

- $d(j, i) = -d(i, j)$ for each edge,
- $d(i, j) + d(j, k) = d(i, k)$ for each *filled* triangle,

modulo those of the form $d(i, j) = h(j) - h(i)$.
:::

:::note
*Its name.* The pattern, with a filled tetrahedron for four sets with a common point, and so on, is called the *nerve* of the cover.
:::

So the question "do the differences come from heights?", asked for a graph, has come back. New are only the filled triangles. They are places where one is forced to have the sum $0$. A triangle that is not filled is a way around on which something can go wrong.

:::pause
Three sets, any two of which meet. What is the group for the whole numbers if the triangle is filled, and what if it is not?
+++
If it is not filled, the three numbers $d(1,2)$, $d(2,3)$, $d(3,1)$ are free, and the sum of the three is $0$ exactly for the differences of heights. So the group is $\mathbb{Z}$. If it is filled, the sum has to be $0$, and so each table comes from heights: take $h(1) = 0$, $h(2) = d(1, 2)$ and $h(3) = d(1,3)$. The group is $0$.
:::

::drills patterns

## A cover for each graph

Every graph is a pattern. Let $\Gamma$ be a finite graph in which any two points are joined by at most one edge, and no edge leads from a point back to itself. Think of the edges as threads. To each point $v$ belongs its [*star*][^stars]: the point itself and all threads at $v$, but without their other ends. The stars are open and in one piece, and they cover the graph. Two of them overlap in one thread without its ends, if there is one. Three different stars have no common point. So the pattern of this cover is $\Gamma$ itself, without filled triangles.

[^stars]: ![stars]
  A graph, and the star of one of its points.

:::atom top.choices.heights | Loops without heights
Let $\Gamma$ be a connected graph with $n$ points and $e$ edges, as above, covered by its stars. Then the cocycles with values in $A$ are the differences on $\Gamma$, and the corrections are those that come from heights. The group is
$$\check H^1(\mathcal U, A) \cong A^{\,e - n + 1} .$$
:::

:::pause
Why $e - n + 1$? *Hint:* choose [a tree](/read/dev.comb.graphs.trees.hold-together) in $\Gamma$ that reaches all points. How many edges does it have?
+++
The tree has $n - 1$ edges and no way around. So for any table $d$ one can choose heights that have the right differences on the edges of the tree. Subtract the differences of these heights. The new table lies in the same class and is $0$ on the tree.

There is only one such table in each class. If two of them differ by the differences of heights $h$, then $h$ is constant along the tree, and so it is constant. Hence a class is given by the free values on the other $e - (n - 1)$ edges.
:::

So when we said that the friends around [the lamp](/read/dev.top.sheaves.exact.around-the-lamp) are like the corners of a tower, it was more than a likeness. Both are the same calculation for the same pattern, a triangle that is not filled.

In other covers some triangles are filled. A filled triangle can make the group smaller, and never larger.

::live top-sheaves/own-pattern

## What the pattern does not see

Now one is tempted to say: the group belongs to the space, and any cover will do. Take the ring, and try the simplest covers.

:::pause
What is the group for the whole numbers if one covers the ring by a single set, the ring itself? What is it for [two arcs][^twoarcs] that overlap at both ends?
+++
With a single set there is nothing to compare. The only entry of a table is $f_{11}$, and it is $0$. So the group is $0$.

For two arcs the pattern is one edge. If one trusts it, the group is $0$, since the difference on one edge always comes from heights. But the overlap falls into *two* pieces. A function that is constant near each point has two values $a$ and $b$ on it, and they need not be equal. A correction $h(2) - h(1)$ adds the same number to both. So $a - b$ remains, and the group is $\mathbb{Z}$.
:::

[^twoarcs]: ![twoarcs]
  Left: two arcs that cover a ring. Right: two intervals that cover a longer one. In both cases the pattern is one edge.

So there were two mistakes. The theorem on the pattern asks that the overlaps are in one piece, and for two arcs they are not. And one single set sees nothing because it admits only problems that already have a solution over the whole ring. The angle around the lamp is not among them.

But a cover never invents an obstruction.

:::atom top.choices.refine | A finer cover forgets nothing
Let $\mathcal V$ be a finite open cover of $X$ in which each set lies in some set of the finite open cover $\mathcal U$. Then by restriction each class for $\mathcal U$ gives a class for $\mathcal V$, and different classes give different ones. So $\check H^1(\mathcal U, F)$ is contained in $\check H^1(\mathcal V, F)$, for each sheaf $F$ of abelian groups.
:::

One can prove this with a page of calculation. Or with one thought: *a class is a problem*.

:::pause
Prove that a class for $\mathcal U$ that becomes $0$ for $\mathcal V$ was already $0$. Use that each class belongs to a [problem with solutions over the sets of the cover](/read/dev.top.choices.classes.paper-rings), and that it is $0$ exactly if there is a solution for the whole.
+++
Let $T$ be a problem with the given class for $\mathcal U$. It has solutions over the sets of $\mathcal U$, and so also over the smaller sets of $\mathcal V$. The differences of these restricted solutions are the restricted differences. So the restricted class is the class of the same problem $T$, for the cover $\mathcal V$. If it is $0$, then $T$ has a solution over all of $X$. But this has nothing to do with a cover. So the class for $\mathcal U$ is $0$ too.
:::

So a finer cover sees at least as much. For the ring one set sees nothing, and three arcs see the group $\mathbb{Z}$, as two arcs do.

## Back to the triangle

Is the triangle really impossible? We have allowed only enlargements of a whole model. That is, we have supposed that the bars are solid and straight.

:::pause
Suppose that one may also bend the bars, if each point moves only along its line of sight. Which corrections are allowed now? What follows from what you know about [averages](/read/dev.top.sheaves.partition.everybody-gives-way)?
+++
Now $\lambda_i$ may be a continuous positive function on the piece $i$, and need not be constant. For continuous corrections nothing obstructs. So the three models can be bent so that they fit together. Seen from the one point where your eye is, the result looks exactly like the drawing. From any other place one would see that a bar is bent.
:::

People have built such models. Some have a bent bar. Others are open at one corner, and the two ends stand one behind the other. This is another way out: then the pieces $1$ and $3$ need not fit, one edge of the pattern disappears, and with it the way around.

:::recall guess
Where is the drawing wrong? What would you tell somebody who puts a finger on one of the corners?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the sections are constants, and all sets and their overlaps are in one piece or empty, then the obstructions can be read off from a drawing of the overlaps: differences modulo heights.
- A filled triangle forces a sum to be $0$. A way around that is not filled leaves room for an obstruction.
- The group depends on the cover. A finer cover can see more, and it never sees less.
- Whether a problem has a solution for the whole does not depend on a cover. So think of a class as a problem whenever you want to compare covers.
- A picture that is right in each part can be wrong as a whole. Say what may be changed before you call it impossible.
:::

:::write whole-proof proof | When three pieces fit
Let three pieces of a drawing be given, any two of which overlap, but not all three at once. Let $d_{12}$, $d_{23}$, $d_{31}$ be positive numbers as in the text. Show that one can enlarge the three models so that they lie at the same distance on all overlaps, if and only if $d_{12} \, d_{23} \, d_{31} = 1$. What changes if there is a point that belongs to all three pieces?
+++ hint
Leave the first model as it is. By which factor do you have to enlarge the second one?
+++
If the models are enlarged by $\lambda_1$, $\lambda_2$ and $\lambda_3$, the factor for the pieces $i$ and $j$ becomes $d_{ij} \frac{\lambda_j}{\lambda_i}$. So we need $d_{ij} = \frac{\lambda_i}{\lambda_j}$ for the three pairs. If there are such numbers, then
$$d_{12} \, d_{23} \, d_{31} = \frac{\lambda_1}{\lambda_2} \cdot \frac{\lambda_2}{\lambda_3} \cdot \frac{\lambda_3}{\lambda_1} = 1 .$$
Conversely let the product be $1$. Take $\lambda_1 = 1$, $\lambda_2 = \frac1{d_{12}}$ and $\lambda_3 = \frac1{d_{12} \, d_{23}}$. Then the pairs $1, 2$ and $2, 3$ fit. And $\frac{\lambda_3}{\lambda_1} = \frac1{d_{12} \, d_{23}} = d_{31}$, so the pair $3, 1$ fits too.

Let a point belong to all three pieces, and let the wood that one sees there in the three models have the distances $r_1$, $r_2$, $r_3$. Then
$$d_{12} \, d_{23} \, d_{31} = \frac{r_2}{r_1} \cdot \frac{r_3}{r_2} \cdot \frac{r_1}{r_3} = 1 .$$
So then the models can always be made to fit. The triangle in the pattern is filled.
:::

## Problems

::problem x.top.sheaves.twisted

:::write filled-triangles proof | Filling a way around
Let the pattern of a cover, as in the box, be a connected graph with $n$ points and $e$ edges, and let some of its triangles be filled. Let $A = \mathbb{R}$. Show that the group $\check H^1(\mathcal U, \mathbb{R})$ is a vector space of dimension at least $e - n + 1 - t$, where $t$ is the number of filled triangles. Give an example in which the dimension is greater than this number.
+++ hint
Each filled triangle is one linear equation.
+++ hint
When does an equation follow from the others? Think of four sets.
+++
The tables $d$ on the directed edges with $d(j, i) = -d(i, j)$ form a vector space of dimension $e$. The tables of the form $h(j) - h(i)$ are the image of the space of all $h$, which has dimension $n$. The kernel consists of the constant $h$, since the graph is connected. So the image has dimension $n - 1$. All its tables satisfy the equations of the filled triangles.

The cocycles are the solutions of $t$ linear equations in a space of dimension $e$. So they form a space of dimension at least $e - t$. Modulo the image the dimension is at least $e - t - (n - 1)$.

For the example let four sets be such that any two and any three of them meet. The pattern is the surface of a tetrahedron, with $n = 4$, $e = 6$ and $t = 4$. The number $e - n + 1 - t$ is $-1$, but a dimension is at least $0$. Here the equation of the fourth triangle follows from those of the other three. Whether all four sets have a common point does not matter for this.
:::
