---
id: dev.grp.actions.burnside.counting-orbits
title: How do you count orbits of different sizes?
status: draft
commission: reading 4 in docs/vision/maps/iteration-1.md
checks: dev.grp.actions.burnside.counting-orbits/checks/
proof_structure: dev.grp.actions.burnside.counting-orbits/proof-structure.yaml
mathematics: dev.grp.actions.burnside.counting-orbits/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.double-coset, capability: read}
  - {atom: grp.actions.conjugation-action, capability: read}
---

Paint each corner of a square black or white. There are $2^4 = 16$ ways to do it. Now let the square be turned, and count two colourings as one if a turn carries the first into the second. How many are left?

:::pause
The square has four positions. Is the answer $16/4$? Decide first, and then draw the colourings.
+++
It is not. The square with four white corners looks the same after every turn, so it stands alone, and is not one of four. If you draw them all, you find six.
:::

[Six are left][^six]. The four turns form a group. It acts on the sixteen colourings, and we have counted its orbits.

[^six]: ![colourings]
  One colouring of each kind. The number below it says how many of the sixteen are of this kind.

The points of one orbit are easy to count. If a finite group $G$ acts on a set and $x$ is a point, let $G_x$ be the stabiliser of $x$, which consists of the elements that leave $x$ alone. Then the orbit of $x$ has $|G| / |G_x|$ points. This is the [orbit–stabiliser formula](/atom/grp.actions.orbit-stabiliser-finite-count). The more elements leave a point alone, the smaller is its orbit.

So the orbits have different sizes, and there is no size to divide by. How can one know their number without drawing them all?

:::write guess short | A guess
The number $16/4$ is wrong for the square. Which of the sixteen colourings spoil the division? What could one count instead?
:::

## A grid of marks

Here is an example in which everything can be seen at once. The group

$$G = \lbrace e,\ (1\,2),\ (3\,4),\ (1\,2)(3\,4) \rbrace$$

permutes the points $1, 2, 3, 4, 5$.

:::pause
Which points can be carried to one another? How many orbits are there?
+++
The orbits are $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$ and $\lbrace 5 \rbrace$. For $(1\,2)$ carries $1$ to $2$, and $(3\,4)$ carries $3$ to $4$. No element carries $1$ or $2$ to $3$, $4$ or $5$, and all elements leave $5$ alone. So there are three.
:::

Again the orbits differ in size. Now make [a grid][^empty]. It has a row for each element of $G$ and a column for each point. Put a mark where the element leaves the point alone, that is, in the row of $g$ and the column of $x$ whenever $g \cdot x = x$.

[^empty]: ![empty]
  The element $e$ leaves every point alone. Its row is filled in, and the other three are left to you.

The marks in the row of $g$ show the points that $g$ leaves alone, or *fixes*. We write $\mathrm{Fix}(g)$ for the set of [these points](/atom/grp.actions.fixed-points). The marks in the column of $x$ show the stabiliser $G_x$.

:::aloud
$\mathrm{Fix}(g)$ | fix of g, the points that g fixes
$\sum_{g \in G}$ | the sum over all g in G
:::

::drills the-grid

The rows give $5 + 3 + 3 + 1 = 12$ marks, and the columns give $2 + 2 + 2 + 2 + 4 = 12$. They have to agree. The same marks were counted twice.

:::atom grp.actions.fixing-pairs-count | The same marks, counted twice
Let a finite group $G$ act on a finite set $X$. The number of marks, that is, of pairs $(g, x)$ with $g \cdot x = x$, is

$$\sum_{g \in G} |\mathrm{Fix}(g)| = \sum_{x \in X} |G_x| .$$
:::

## What one orbit contributes

Take the columns once more, and put those of one orbit together. The columns of $1$ and $2$ have $2 + 2$ marks. Those of $3$ and $4$ have $2 + 2$. The column of $5$ has $4$. Each orbit has four marks, and $G$ has four elements.

:::pause no
Is this an accident?
+++
It holds for every orbit. If the orbit has $m$ points, each of them has a stabiliser of $|G|/m$ elements. So there are $m$ columns with $|G|/m$ marks in each, and these are $|G|$ marks together.
:::

A large orbit has many columns with few marks, a small one has few columns with many. An orbit of $m$ points has $m$ columns with $|G|/m$ marks each, and [these are always $|G|$ marks][^marks].

[^marks]: ![marks]
  The twelve marks. Each shaded strip is one orbit, and has four of them.

:::atom grp.actions.sum-of-stabilisers-on-an-orbit | Every orbit has equally many marks
Let a finite group $G$ act on a set, and let $O$ be an orbit. Then

$$\sum_{y \in O} |G_y| = |G| .$$
:::

::drills one-orbit

So the number that we are looking for was in the grid all the time. If there are $N$ orbits, there are $N \cdot |G|$ marks. And the marks can be counted by rows as well, where no orbit is mentioned.

:::atom grp.actions.orbit-counting | Counting orbits by an average
Let a finite group $G$ act on a finite set, with $N$ orbits. Then

$$N = \frac{1}{|G|} \sum_{g \in G} |\mathrm{Fix}(g)| .$$

The number of orbits is the average number of points that an element of $G$ leaves alone.
:::

In the example, $12/4 = 3$.

::live grp-actions/own-marks

One can also say it with weights. Give each point $x$ the weight $\frac1m$, where $m$ is the number of points in its orbit. Then every orbit has the weight $1$, and all points together have the weight $N$. Now $\frac1m$ is $|G_x|/|G|$. So the sum of the numbers $|G_x|$ is the natural thing to look at. The grid adds one more idea: the same sum can be found by rows, and for this one need not know any orbit. To count one set of pairs in two ways is called *double counting*.

In the end we did divide. What was it that fell into equal parts?

:::pause
A mark $(g, x)$ belongs to an element $g$, to a point $x$, and to the orbit of $x$. By which of the three must one sort the twelve marks to get equal heaps?
+++
By the orbit. The heaps for the elements are the rows, with $5, 3, 3, 1$ marks. Those for the points are the columns, with $2, 2, 2, 2, 4$ marks. Those for the orbits have $4$ marks each.
:::

Send each mark to the orbit of its point. This map takes every value $|G|$ times, so the number of its values is [the number of marks divided by $|G|$](/atom/grp.order.uniform-fibres). The points could not be divided evenly among the orbits. The marks can.

## Back to the square

Does the average give six?

::drills square

We knew this from the drawing. Let us take a case in which drawing is tedious.

:::pause
Each corner may now be black, white or red. That makes $3^4 = 81$ colourings. How many are left when the square may be turned?
+++
There are $24$. A quarter turn leaves a colouring alone exactly if all four corners have one colour, which gives $3$. The half turn asks only that opposite corners agree, which gives $3 \cdot 3 = 9$. So the average is $(81 + 3 + 9 + 3)/4 = 96/4 = 24$.
:::

We did not have to find a single orbit. We asked of each element how many points it leaves alone, and this is a question about one permutation at a time. There is even a small check on the work: if the sum cannot be divided by $|G|$, some row has been miscounted.

## When may one divide at once?

Dividing the number of points by the number of elements was wrong for the square. When is it right?

The number of orbits is the average of the numbers $|\mathrm{Fix}(g)|$. The element $e$ leaves every point alone, so one of these numbers is $|X|$. If no other element leaves any point alone, all the others are $0$, and there are $|X| / |G|$ orbits. If some other element does leave a point alone, their sum is larger, and there are more orbits than $|X| / |G|$. It does not help if $|X| / |G|$ is a whole number. For the square it is $4$, and there are six orbits.

:::recall guess
Which colourings did you blame? Look again at what you wrote.
:::

There is a case in between. Suppose that all stabilisers have the same number $s$ of elements. Then every column has $s$ marks, and

$$N = \frac{|X| \cdot s}{|G|} .$$

All orbits have the same size $|G|/s$ here, and one divides by that size.

::drills divide

::live grp-actions/own-marks show=divide

## Double cosets

Let $H$ and $K$ be subgroups of a finite group $G$. The [double coset](/atom/grp.cosets.double-coset) of $g$ is the set $HgK$ of all products $hgk$ with $h$ in $H$ and $k$ in $K$. The double cosets divide $G$ into parts, and these may have different sizes. How many are there?

We can answer this if the parts correspond to orbits.

:::atom grp.actions.orbits-on-cosets-are-double-cosets | Double cosets as orbits
Let $H$ act on the left cosets of $K$ by $h \cdot gK = hgK$. The cosets in the orbit of $gK$ together make up $HgK$. So there are as many double cosets as there are orbits.
:::

For two left cosets of $K$ are equal or have no element in common. So different orbits give different double cosets.

Now we need to know which cosets an element of $H$ leaves alone.

:::pause
When does $h$ leave the coset $gK$ alone? So what is the stabiliser of $gK$ in $H$?
+++
The equation $hgK = gK$ says that $g^{-1}hg$ lies in $K$, or in other words that $h$ lies in $gKg^{-1}$. So the stabiliser is $H \cap gKg^{-1}$.
:::

:::atom grp.actions.double-cosets-by-orbit-counting | Counting double cosets
For $h$ in $H$ let $f(h)$ be the number of left cosets $gK$ that $h$ leaves alone, that is, those with $g^{-1}hg \in K$. Then the number of double cosets is

$$\frac{1}{|H|} \sum_{h \in H} f(h) .$$
:::

So take the elements $h$ of $H$ one at a time, and for each go through the cosets $gK$ and see whether $g^{-1}hg$ is in $K$.

::drills double-cosets

:::note
![double]
The second case. The element $(1\,2)$ of $H$ exchanges two of the three left cosets of $K$ and leaves the third alone. Each frame is a double coset, with the number of its elements below.
:::

Look at the three cases. In the first case no element of $H$ except $e$ leaves a coset alone. There is one double coset, and so $HK$ is the whole of $S_3$.

In the second case, with products read from right to left, $e$ leaves all three cosets alone, and $(1\,2)$ leaves only the coset $\lbrace (2\,3), (1\,2\,3) \rbrace$ alone. This coset is an orbit by itself, and so it is a double coset with two elements. The other two cosets form an orbit together, and make a double coset with four. In general the orbit of $gK$ has $|H| / |H \cap gKg^{-1}|$ cosets, with $|K|$ elements each. In the third case every element leaves both cosets alone, and each of them is a double coset.

## Which elements commute?

A group also acts on itself, by $g \cdot x = gxg^{-1}$. The orbits are the conjugacy classes. And $g$ leaves $x$ alone exactly when $gx = xg$. So a mark in this grid says that two elements commute.

:::pause
In $S_3$, with how many elements does $e$ commute? With how many does $(1\,2)$ commute, and with how many $(1\,2\,3)$? What is the number of classes?
+++
The element $e$ commutes with all $6$, the transposition $(1\,2)$ with $2$, namely $e$ and itself, and $(1\,2\,3)$ with $3$, its powers. There are three transpositions and two three-cycles. So the average is $(6 + 3 \cdot 2 + 2 \cdot 3)/6 = 3$. The classes are the identity, the transpositions and the three-cycles.
:::

:::atom grp.actions.commuting-pairs | Counting commuting pairs
Let $G$ be a finite group with $k$ conjugacy classes. Then there are $k \cdot |G|$ pairs $(x, y)$ of elements of $G$ with $xy = yx$.
:::

In $S_3$ there are $3 \cdot 6 = 18$ such pairs. There are $36$ pairs in all, so [half of them commute][^commute].

[^commute]: ![commuting]
  The grid of $S_3$, with a strip for each conjugacy class. Each strip has six marks. The columns stand in the same order as the rows. The grid does not change when rows and columns are exchanged.

## What did we use?

That rows and columns give the same sum is true of any grid. A group was needed in two places. Since the moves can be undone and put one after the other, the points fall into orbits that do not overlap. And in an orbit of $m$ points each column has $|G|/m$ marks.

What happens without this? Take three points $p, q, r$ and three maps: the identity, the map $c_q$ that sends every point to $q$, and the map $c_r$ that sends every point to $r$. The last two cannot be undone, so the three maps are not a group. The identity leaves three points alone, and each of the others leaves one. That makes five marks for three maps, and $5/3$ is not the number of anything.

What goes wrong first? [From $p$ one can reach all three points][^maps], and from $q$ only $q$ and $r$. These two sets are different, and yet they overlap. The points do not fall into orbits, and there are no orbits to be counted.

[^maps]: ![maps]
  What the two constant maps do, for points that they move. From $q$ and $r$ one reaches the shaded part, from $p$ all three points.

::drills without-finite

## What to take with you

- To count the orbits of a finite group on a finite set, ask of each element how many points it leaves alone, and take the average.
- If pairs can be sorted by the first member or by the second, do both.
- Before you divide, ask what falls into equal parts. If the points do not, something built on them may.

:::write whole-proof proof | The average, with nothing in front of you
Let a finite group $G$ act on a finite set $X$, with $N$ orbits. Prove that $N$ is the average, over all $g$ in $G$, of the number of points that $g$ leaves alone. You may use that the orbit of $x$ has $|G|/|G_x|$ points.
+++ hint
Count the pairs $(g, x)$ with $g \cdot x = x$ in two ways.
+++
Let $F$ be the set of the pairs $(g, x)$ with $g \cdot x = x$. Sorted by $g$, it has $\sum_{g} |\mathrm{Fix}(g)|$ elements. Sorted by $x$, it has $\sum_{x} |G_x|$ elements.

Take the second sum, and put the points of one orbit together. If the orbit has $m$ points, then each of its points $x$ has an orbit with $m$ points, namely this one. So $|G_x| = |G|/m$, and the $m$ points contribute $m \cdot |G|/m = |G|$. There are $N$ orbits, so $|F| = N \cdot |G|$.

Compare with the first count and divide by $|G|$.
:::

## Problems

One of the problems contains a mistake that you are to find. In another the number of orbits is known, and the fixed points are wanted. An action is called [*transitive*](/atom/grp.actions.transitive-action) if it has only one orbit, and a *witness* is an example that shows a claim to be false.

::problem x.grp.actions.orbit-counting.01

::problem x.grp.actions.orbit-counting.05

::problem x.grp.actions.orbit-counting.09

::problem x.grp.actions.orbit-counting.02

::problem x.grp.actions.orbit-counting.06

::problem x.grp.actions.orbit-counting.14
