---
id: dev.grp.linear.points-and-hyperplanes.seven-committees
title: Can a group tell points from lines?
status: draft
commission: the reading "what-plane-with-seven-points" of the inquiry "larger-specimens" in docs/proposals/levels
mathematics: dev.grp.linear.points-and-hyperplanes.seven-committees/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Seven people form seven committees, with three members each:
$$123, \quad 145, \quad 167, \quad 246, \quad 257, \quad 347, \quad 356 .$$
Check it: any two people sit together in exactly one committee. And any two committees have exactly one member in common.

Now exchange the words *person* and *committee*. Any two committees share exactly one person, any two people share exactly one committee. *The description says the same as before.*

A *renaming* is a permutation of the seven people such that every committee becomes a committee. The renamings form a group.

:::write guess line
Suppose that you get only the table of this group, and are told how each element moves two sets of seven things. All things and all elements of the group have new names, and nobody tells you the old ones. Could you find out which seven are the people?
:::

[^plane]: ![plane]
  The seven people as points, the seven committees as lines. One line is drawn as a circle.

## A hidden addition

Let us first find the group. Two people $x \ne y$ determine a third, the other member of their committee. Write it as $x + y$. For instance $1 + 2 = 3$ and $2 + 4 = 6$.

This is an addition that we know. Write the numbers $1$ to $7$ with the digits $0$ and $1$, for instance $6 = 110$ and $3 = 011$, and add digit by digit without carrying. Then $110 + 011 = 101$, and indeed $6$, $3$ and $5$ form a committee.

So the people are the vectors other than $0$ of the space $\mathbb F_2^3$, whose coordinates are $0$ and $1$ with $1 + 1 = 0$. [The committees are the lines][^plane] $\lbrace x, y, x + y \rbrace$. We say *points* and *lines* from now on. This plane with seven points is called the *Fano plane*.

:::write additive proof | A renaming is a matrix
Let $\sigma$ be a renaming. Put $\sigma(0) = 0$. Show that $\sigma(x + y) = \sigma(x) + \sigma(y)$ for all $x, y \in \mathbb F_2^3$.
+++ hint
First take $x \ne y$, both not $0$. Which three points are on a line, and where do they go?
+++
If $x$ and $y$ are different and not $0$, then $x, y, x + y$ form a line. So $\sigma(x), \sigma(y), \sigma(x + y)$ form a line. The third point on the line through $\sigma(x)$ and $\sigma(y)$ is $\sigma(x) + \sigma(y)$. So this is $\sigma(x + y)$.

If $x = 0$ or $y = 0$, the claim is clear. If $x = y$, then both sides are $0$.
:::

A map that respects sums is linear here, because the only factors are $0$ and $1$. So every renaming is given by an invertible matrix. And every invertible matrix gives a renaming.

:::atom grp.linear.fano-plane | The renamings of the seven points
The permutations of the seven points that carry lines to lines are the invertible $3 \times 3$ matrices over $\mathbb F_2$. There are $168$.
:::

Why $168$? Choose where $1$, $2$ and $4$ go. For $1$ there are seven places, for $2$ six, and for $4$ only four, since it may not land on the line through the first two. After that everything is fixed. This makes $7 \cdot 6 \cdot 4 = 168$.

The same group appears [in quite another place](/read/dev.grp.zoo.psl2-f7-fano-model.two-models). There it is made of the $2 \times 2$ matrices modulo $7$ with determinant $1$, where $A$ and $-A$ count as one, and it moves eight points.

::live grp-solids/committees

::drills renaming

## Counting does not help

A matrix $g$ also moves the seven lines. So the group acts on two sets of seven things, the points and the lines. We look for a difference.

First idea: count what stays in its place. If some $g$ kept five points and three lines, we could tell the two sets apart. Try some renamings above. *The two numbers always agree.*

This is no accident. A line consists of the points $x$ with $f_1x_1 + f_2x_2 + f_3x_3 = 0$, where the row $f = (f_1, f_2, f_3)$ is not $0$. There are seven such rows, so there are as many rows as lines, and each line has its own.

:::write fixed proof | As many lines as points
Let $g$ be one of the $168$ matrices.

(a) Show that $g$ carries the line with the row $f$ to the line with the row $fg^{-1}$.

(b) Show that $g$ keeps as many lines as points.
+++ hint
For (b): a point stays if $(g - 1)x = 0$, and a line stays if $f(g - 1) = 0$. What have the two numbers of solutions to do with each other?
+++
(a) If $fx = 0$, then $(fg^{-1})(gx) = fx = 0$. So $gx$ lies on the line with the row $fg^{-1}$.

(b) By (a) the line with the row $f$ stays exactly if $fg^{-1} = f$, that is $f = fg$ or $f(g - 1) = 0$. The point $x$ stays exactly if $(g - 1)x = 0$. Let $r$ be the rank of $g - 1$. [Rows and columns have the same rank](/read/dev.lin.rank.rows.thousand-rows), so both equations have a space of solutions of dimension $3 - r$. Without $0$ each has $2^{3 - r} - 1$ solutions.
:::

One can go one step further. By [the counting of orbits](/read/dev.grp.actions.burnside.counting-orbits), the number of orbits of a finite group on a finite set is the average, over the elements of the group, of the number of things that stay. *So every subgroup of the $168$ has as many orbits on the lines as on the points.*

This looks like a proof that the two sets cannot be told apart.

::drills counting

## Look at one point

Take all renamings that keep *one point* $p$ in its place. There are $\frac{168}7 = 24$. How do they move the other points, and how the lines?

On the points there are two orbits: $p$ itself, and the six others. For let $x$ and $y$ be two of the others. Then $p, x$ and $p, y$ can each be completed to a basis, and so some matrix keeps $p$ and carries $x$ to $y$. On the lines there are also two orbits, as there must be. But look at their sizes. Three lines go through $p$, and four do not. No renaming that keeps $p$ carries one sort to the other. So the orbits have $3$ and $4$ lines.

:::pause
Why is this the difference that we are looking for?
+++
The $24$ renamings keep a point, and they keep no line. If the two actions were the same up to names, then a group that keeps one of the people would also keep one of the committees.
:::

:::pause no
Two actions on seven things, and each element of the group keeps as many things in the one as in the other. Is it always possible to match the two sets such that the group moves both in the same way?
+++
No. If $\beta$ were such a matching from points to lines, with $\beta(gx) = g\beta(x)$, then every $g$ that keeps $p$ would keep the line $\beta(p)$. But the $24$ renamings that keep $p$ keep no line at all. There is no matching that serves for all $g$ at once.

For a single $g$ one can always find a matching, since it has cycles of the same lengths on both sets. Why? Let $c_d$ be the number of its cycles of length $d$ on one of the sets. The power $g^k$ keeps all things of a cycle if its length divides $k$, and otherwise none. So $g^k$ keeps $\sum_{d \mid k} d\,c_d$ things. These numbers are the same for both sets. The number for $k = 1$ gives $c_1$, and then one finds $c_2, c_3, \dots$ one after the other. So the $c_d$ are the same as well. Match cycles of the same length, and go round in both.
:::

:::atom grp.linear.points-and-hyperplanes | Points and lines are different things
Each invertible matrix over a finite field keeps as many points of the projective space as hyperplanes. But in dimension three and more, counted for the vectors, there is no bijection from points to hyperplanes that is compatible with all invertible matrices. For our plane, the hyperplanes are the lines.
:::

Here a *point* of the projective space is a subspace of dimension one, a line through $0$ in the space of the vectors. A *hyperplane* is a subspace with one dimension less than the whole. Over $\mathbb F_2$ a subspace of dimension one contains only one vector other than $0$, and so our seven points are vectors.

The same can be said about subgroups. [Two actions on orbits are the same exactly if the stabilisers are conjugate](/read/dev.grp.actions.coset-spaces.conjugate-subgroups). The stabilisers of the points are seven subgroups with $24$ elements, conjugate to each other. The stabilisers of the lines are another seven, also conjugate to each other. The two families have nothing in common.

:::atom grp.linear.eg-two-classes-of-s4-in-gl3-f2 | Twice seven subgroups
The stabilisers of points and the stabilisers of lines in $GL_3(\mathbb F_2)$ are $14$ different subgroups, all isomorphic to $S_4$. No element of the group conjugates a stabiliser of a point to a stabiliser of a line.
:::

Each of them is isomorphic to [the group of the turns of a cube](/read/dev.grp.zoo.s4-cube.painted-faces). The four things on which the stabiliser of a line acts are the four points off this line.

::drills difference

## Who are the people?

So there are two different sets of seven things. Which one is the set of people?

*Nobody can say*, if only the table of the group and the two actions are given. (If somebody tells us which element is which permutation of the people, it is easy.) Write each line as a point, namely as the column of its row $f$. When $g$ moves the points, it changes the row to $fg^{-1}$, so it changes the column to $(g^{-1})^{T}f^T$. So on lines $g$ acts like the matrix
$$g^* = (g^{-1})^{T}$$
on points. The map $g \mapsto g^*$ is a symmetry of the group, since $(gh)^* = g^*h^*$, and doing it twice gives $g$ again.

:::write twin proof | The exchange
Show: if one replaces every $g$ by $g^*$, then the group moves the points as it moved the lines before, and the lines as it moved the points before. Why can $g \mapsto g^*$ not be a conjugation by an element of the group?
+++ hint
Where does $g \mapsto g^*$ send the stabiliser of a point?
+++
The first half was just calculated: $g$ moves the row $f$ of a line as $g^*$ moves the point $f^T$. Since $(g^*)^* = g$, also $g^*$ moves lines as $g$ moves points.

So $g \mapsto g^*$ sends the stabiliser of a line to the stabiliser of a point. The conjugation by $h$ sends the stabiliser of a line $\ell$ to the stabiliser of the line $h\ell$. This may be the same one, but it is never the stabiliser of a point.
:::

*So the group knows that there are two sets, and it does not know which is which.* It is the same with a left and a right glove. Everyone sees that they are different. But the words "left" and "right" have to be agreed upon.

:::recall guess
From the group one sees that there are two different sets of seven things, because the renamings that keep one thing of the first set keep none of the second. Which set is that of the people cannot be found out, since the elements of the group have new names too, and a symmetry of the group exchanges the two actions.
:::

## What to take with you

- The renamings of the plane with seven points are the $168$ invertible matrices over $\mathbb F_2$, because three points on a line are $x$, $y$ and $x + y$.
- Each of them keeps as many lines as points, for a matrix and its transpose have the same rank.
- Still the two actions are different. A stabiliser of a point keeps no line.
- To compare two actions, compare the stabilisers. Numbers of fixed things do not suffice.
- The transposed inverse exchanges points and lines.

## Problems

:::write orbits proof | Subgroups and what they keep
Let $H$ be a subgroup of the $168$ renamings.

(a) Suppose that $H$ keeps a point and has two orbits on the points. How many orbits has it on the lines? Can it keep a line?

(b) Show that $H$ keeps a point and a line if the number of its elements is a power of two.

(c) Find a renaming $g$ of order seven. Show that the seven powers of $g$ carry each point to each other point, and each line to each other line. Is there a matching of points and lines that is compatible with these seven powers?
+++ hint
For (a): the other orbit consists of six points. How many of them lie on a given line?
+++ hint
For (c): what does a group with seven elements do on seven things, if something moves?
+++
(a) It also has two orbits on the lines. If it kept a line $\ell$, then the points on $\ell$ would go to points on $\ell$. These are three points, and so they would be a union of orbits. But the orbits have $1$ and $6$ points. So it keeps no line.

(b) The sizes of the orbits on the points divide the number of elements of $H$, so they are powers of two. Seven is odd, so there is an orbit with one point. The same holds for the lines.

(c) For example $1 \to 2 \to 4 \to 3 \to 6 \to 7 \to 5 \to 1$. Here $g$ is linear with $g(1) = 2$, $g(2) = 4$, $g(4) = 3$. Then $g(3) = 2 + 4 = 6$, $g(6) = 4 + 3 = 7$, $g(7) = g(4) + g(3) = 3 + 6 = 5$ and $g(5) = g(1) + g(4) = 2 + 3 = 1$. It has order seven. It moves all points in one cycle and keeps none. So it keeps no line, and since the orbits on the lines have $1$ or $7$ elements, it moves the lines in one cycle, too. Let $\ell$ be a line. Match the point $g^k(1)$ with the line $g^k(\ell)$. This is compatible with the seven powers. So for this small group the points and the lines cannot be told apart.
:::

:::write cards proof | A game with cards
A popular card game has cards with eight pictures each. Any two cards have exactly one picture in common, and the players have to find it quickly.

(a) Make such a game with seven cards and three pictures on each card.

(b) Now let $k \ge 1$, and suppose that there is at least one card, that every card has $k$ pictures, that any two cards have exactly one picture in common, that any two pictures are together on exactly one card, and that every picture is on $k$ cards. How many cards are there? How many pictures?

(c) How many cards belong to such a game with $k = 8$? The game in the shops has $55$ cards. What can you conclude?
+++ hint
In (b) hold one card in your hand and count the others by the picture that they share with it.
+++
(a) The cards are the seven committees and the pictures are the seven people.

(b) Take one card. Every other card has exactly one picture in common with it. Each of the $k$ pictures of the card is on $k - 1$ other cards. So there are $1 + k(k - 1)$ cards. Since $k \ge 1$, there is also at least one picture. If one exchanges the words card and picture, the conditions stay the same. So there are also $1 + k(k - 1)$ pictures.

(c) $1 + 8 \cdot 7 = 57$. So a game with $55$ cards cannot fulfil all conditions of (b). If any two of its cards share exactly one picture, then each card has a picture that is on fewer than eight cards. For otherwise the card would share a picture with $8 \cdot 7 = 56$ others, and there are only $54$. If one leaves out two cards of a full game with $57$, one gets a game with $55$ cards in which any two still share exactly one picture. Whether the game in the shops was made in this way does not follow from these numbers.
:::

::problem x.grp.zoo.matrix-groups-over-small-fields.13
