---
id: dev.grp.actions.burnside.counting-orbits
title: How do you count orbits of different sizes?
status: draft
commission: reading 4 in docs/vision/maps/iteration-1.md
checks: dev.grp.actions.burnside.counting-orbits/checks/
proof_structure: dev.grp.actions.burnside.counting-orbits/proof-structure.yaml
mathematics: dev.grp.actions.burnside.counting-orbits/mathematics.yaml
assumes:
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.double-coset, capability: read}
  - {atom: grp.actions.conjugation-action, capability: read}
---

Paint each corner of a square black or white. There are $2^4 = 16$ ways to do it. Now let the square be turned, and count two colourings as one if a turn carries the first into the second. How many are left?

:::pause
The square has four positions. Is the answer $16/4$? Decide first, and then draw them.
+++
It is not. The square with four white corners looks the same after every turn, so it stands alone, and is not one of four. If you draw them all, you find six.
:::

[Six are left][^six]. The four turns form a group. It acts on the sixteen colourings, and we have counted its orbits.

[^six]: ![colourings]
  One colouring of each kind. The number below it says how many of the sixteen are of this kind.

The points of one orbit are easy to count. If a finite group $G$ acts on a set and $x$ is a point, let $G_x$ be the stabiliser of $x$, which consists of the elements that leave $x$ alone. Then the orbit of $x$ has $|G| / |G_x|$ points. This is the [orbit–stabiliser formula](/atom/grp.actions.orbit-stabiliser-finite-count). The more elements leave a point alone, the smaller is its orbit.

So the orbits have different sizes, and there is no size to divide by. How can one know their number without drawing them all?

## A grid of marks

Here is an example in which everything can be seen at once. The group

$$G = \lbrace e,\ (1\,2),\ (3\,4),\ (1\,2)(3\,4) \rbrace$$

permutes the points $1, 2, 3, 4, 5$.

::check check-01

Again the orbits differ in size. Now make [a grid][^empty]. It has a row for each element of $G$ and a column for each point. Put a mark where the element leaves the point alone, that is, in the row of $g$ and the column of $x$ whenever $g \cdot x = x$.

[^empty]: ![empty]
  The element $e$ leaves every point alone. Its row is filled in, and the other three are left to you.

The marks in the row of $g$ show the points that $g$ leaves alone, or *fixes*. We write $\mathrm{Fix}(g)$ for the set of [these points](/atom/grp.actions.fixed-points). The marks in the column of $x$ show the stabiliser $G_x$.

::check check-02

The rows give $5 + 3 + 3 + 1 = 12$ marks, and the columns give $2 + 2 + 2 + 2 + 4 = 12$. They have to agree. The same marks were counted twice.

:::atom grp.actions.fixing-pairs-count | The same marks, counted twice
Let a finite group $G$ act on a finite set $X$. The number of marks, that is, of pairs $(g, x)$ with $g \cdot x = x$, is

$$\sum_{g \in G} |\mathrm{Fix}(g)| = \sum_{x \in X} |G_x| .$$
:::

## What one orbit contributes

Take the columns once more, and put those of one orbit together. The columns of $1$ and $2$ have $2 + 2$ marks. Those of $3$ and $4$ have $2 + 2$. The column of $5$ has $4$. Each orbit has four marks, and $G$ has four elements. Is this an accident?

::check check-03

It holds for every orbit. If the orbit has $m$ points, each of them has a stabiliser of $|G|/m$ elements. So there are $m$ columns with $|G|/m$ marks in each. A large orbit has many columns with few marks, a small one has few columns with many, and [the product is always $|G|$][^marks].

[^marks]: ![marks]
  The twelve marks. Each shaded strip is one orbit, and has four of them.

:::atom grp.actions.sum-of-stabilisers-on-an-orbit | Every orbit has equally many marks
Let a finite group $G$ act on a set, and let $O$ be an orbit. Then

$$\sum_{y \in O} |G_y| = |G| .$$
:::

So the number that we are looking for was in the grid all the time. If there are $N$ orbits, there are $N \cdot |G|$ marks. And the marks can be counted by rows as well, where no orbit is mentioned.

:::atom grp.actions.orbit-counting | Counting orbits by an average
Let a finite group $G$ act on a finite set, with $N$ orbits. Then

$$N = \frac{1}{|G|} \sum_{g \in G} |\mathrm{Fix}(g)| .$$

The number of orbits is the average number of points that an element of $G$ leaves alone.
:::

In the example, $12/4 = 3$.

In the end we did divide. What was it that fell into equal parts?

::check check-06

Send each mark to the orbit of its point. This map takes every value $|G|$ times, so the number of its values is [the number of marks divided by $|G|$](/atom/grp.order.uniform-fibres). The points could not be divided evenly among the orbits. The marks can.

## Back to the square

Does the average give six?

::check check-04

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

There is a case in between. Suppose that all stabilisers have the same number $s$ of elements. Then every column has $s$ marks, and

$$N = \frac{|X| \cdot s}{|G|} .$$

All orbits have the same size $|G|/s$ here, and one divides by that size.

## Double cosets

Let $H$ and $K$ be subgroups of a finite group $G$. The [double coset](/atom/grp.cosets.double-coset) of $g$ is the set $HgK$ of all products $hgk$ with $h$ in $H$ and $k$ in $K$. The double cosets divide $G$ into parts, and these may have different sizes. How many are there?

We can answer this if the parts are orbits of something.

:::atom grp.actions.orbits-on-cosets-are-double-cosets | Double cosets as orbits
Let $H$ act on the left cosets of $K$ by $h \cdot gK = hgK$. The cosets in the orbit of $gK$ together make up $HgK$. So there are as many double cosets as there are orbits.
:::

Now we need to know which cosets an element of $H$ leaves alone.

::check check-07

:::atom grp.actions.double-cosets-by-orbit-counting | Counting double cosets
For $h$ in $H$ let $f(h)$ be the number of left cosets $gK$ that $h$ leaves alone, that is, those with $g^{-1}hg \in K$. Then the number of double cosets is

$$\frac{1}{|H|} \sum_{h \in H} f(h) .$$
:::

So take the elements $h$ of $H$ one at a time, and for each go through the cosets $gK$ and see whether $g^{-1}hg$ is in $K$.

::check check-08

In the first case no element of $H$ except $e$ leaves a coset alone. There is one double coset, and so $HK$ is the whole of $S_3$.

In the second case $e$ leaves all three cosets alone, and $(1\,2)$ leaves only the coset $\lbrace (2\,3), (1\,2\,3) \rbrace$ alone. This coset is an orbit by itself, and so it is a double coset with two elements. The other two cosets form an orbit together, and make a double coset with four. In general the orbit of $gK$ has $|H| / |H \cap gKg^{-1}|$ cosets, with $|K|$ elements each.

## Which elements commute?

A group also acts on itself, by $g \cdot x = gxg^{-1}$. The orbits are the conjugacy classes. And $g$ leaves $x$ alone exactly when $gx = xg$. So a mark in this grid says that two elements commute.

::check check-09

:::atom grp.actions.commuting-pairs | Counting commuting pairs
Let $G$ be a finite group with $k$ conjugacy classes. Then there are $k \cdot |G|$ pairs $(x, y)$ of elements of $G$ with $xy = yx$.
:::

In $S_3$ there are $3 \cdot 6 = 18$ such pairs. [Half of all pairs commute][^commute].

[^commute]: ![commuting]
  The grid of $S_3$, with a strip for each conjugacy class. The columns stand in the same order as the rows. The grid does not change when rows and columns are exchanged.

## What did we use?

That rows and columns give the same sum is true of any grid. A group was needed at two points. Since every move can be undone, the points fall into orbits that do not overlap. And in an orbit of $m$ points each column has $|G|/m$ marks.

What happens without this? Take three points $p, q, r$ and three maps: the identity, the map $c_q$ that sends every point to $q$, and the map $c_r$ that sends every point to $r$. The last two cannot be undone, so the three maps are not a group. The identity leaves three points alone, and each of the others leaves one. That makes five marks for three maps, and $5/3$ is not the number of anything.

What goes wrong first? From $p$ one can reach all three points, and from $q$ only $q$ and $r$. These two sets are different, and yet they overlap. The points do not fall into orbits, and there is nothing to be counted.

## What to take with you

- To count the orbits, ask of each element how many points it leaves alone, and take the average.
- If pairs can be sorted by the first member or by the second, do both.
- Before you divide, ask what falls into equal parts. If the points do not, something built on them may.

## Problems

First put the argument together once yourself. One of the problems contains a mistake that you are to find. In another the number of orbits is known, and the fixed points are wanted. An action is called [*transitive*](/atom/grp.actions.transitive-action) if it has only one orbit, and a *witness* is an example that shows a claim to be false.

::check check-05

::problem x.grp.actions.orbit-counting.01

::problem x.grp.actions.orbit-counting.05

::problem x.grp.actions.orbit-counting.09

::problem x.grp.actions.orbit-counting.02

::problem x.grp.actions.orbit-counting.06

::problem x.grp.actions.orbit-counting.14
