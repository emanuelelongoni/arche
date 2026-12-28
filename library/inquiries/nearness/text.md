title: A map from a table
question: What does it mean to be near?
design: nearness
needs: square roots, sums, how to follow a proof; chance in the fifth chapter
colour: #7c1f63
form: chapters

# A map from a table
@ Can one always draw places so that their distances come out right?

In an old guide for walkers there is a table and no map. It says how many hours one needs from each of four places to each other. Somebody has torn out the map, and you want to draw it again.

:::piece draw
:::

*Pull the four places until all six distances fit. Then try the second table.* The first one works. The second one comes from a hut $H$ in the mountains and three villages $A$, $B$, $C$ in three valleys. From each village one needs three hours up to the hut, and there is no other way from one valley to the next. However you move the places, something is wrong.

:::try cannot
Show that the second table cannot be drawn, not on paper and not in space either.
+++ A hint
Look at $A$, $H$ and $B$ only. What do the numbers $3$, $3$ and $6$ say about where $H$ is?
+++ Ours
A way from $A$ to $B$ over a point $H$ that does not lie on the straight segment between them is longer than the segment. Here it is equally long, $3 + 3 = 6$. So $H$ lies on the segment from $A$ to $B$, and it is the midpoint. In the same way $H$ is the midpoint of $A$ and $C$. But if one knows $A$ and the midpoint $H$, there is only one place for the other end. So $B$ and $C$ would be the same point, while the table puts them six hours apart. In space the argument is the same, word for word.
:::

And yet nothing is wrong with the second table. People live there. They know very well what is near and what is far. So what is near and far cannot be something that one must be able to draw.

:::answer 0
A first answer, however rough. **What does it mean to be near?**
:::

## What a table must obey

Which tables are possible at all, if we do not ask for a drawing? If the numbers are lengths of shortest ways, and each way can be walked in both directions, then three things are certain.

:::law A distance
Let $X$ be a set. A *distance* on $X$ gives to any two members $x$ and $y$ a number $d(x, y) \ge 0$ such that for all $x, y, z$
1. $d(x, y) = 0$ exactly if $x = y$,
2. $d(x, y) = d(y, x)$,
3. $d(x, z) \le d(x, y) + d(y, z)$.
:::

The third rule says that a detour is never shorter. It is the only one that connects different entries of the table with one another. We call the members of $X$ *places*, whatever they are.

:::try three
Take only three places, with a table that obeys the rules. Show that they can always be drawn on paper.
+++ Ours
Let the three distances be $a \ge b \ge c > 0$. Draw a segment of the length $a$. Around its ends draw circles with the radii $b$ and $c$. By the third rule $a \le b + c$, so the circles are not too far apart to meet. And none of them lies inside the other, since $b \le a < a + c$. So they have a common point, and this is the third place.
:::

So with three places one sees no difference between a table and a drawing. It begins with four.

:::try new
Let $d$ be a distance on $X$. Which of these are distances too?
$$\min(d, 1), \quad \sqrt d, \quad d^2, \quad \tfrac d2, \quad d + d'$$
Here $d'$ is a second distance on the same set.
+++ A hint
Only the third rule can fail. For the square root compare $\sqrt a + \sqrt b$ with $\sqrt{a + b}$.
+++ Ours
All but the square. Let $a = d(x, y)$, $b = d(y, z)$ and $c = d(x, z)$, so $c \le a + b$.

*Cut off at $1$.* If $a$ or $b$ is at least $1$, then $\min(a, 1) + \min(b, 1) \ge 1$. If both are smaller, the sum is $a + b \ge c$. In both cases it is at least $\min(c, 1)$.

*Square root.* $(\sqrt a + \sqrt b)^2 = a + b + 2\sqrt{ab} \ge a + b \ge c$.

*Half, and sum.* One divides the inequality by $2$, or adds two inequalities.

*Square.* Three places on a line, one step apart: the squares are $1$, $1$ and $4$, and $4 > 1 + 1$.
:::

The first of these is remarkable. Whoever measures with $\min(d, 1)$ cannot tell ten hours from a hundred. All that is far is equally far. But what is close remains exactly as close as before. The two distances agree about which sequences of places come [as near as one likes to a given one](A:ana.near.same-limits). For the question of what is near, a distance may be careless with everything that is far.

:::read R:dev.ana.near.limits.distances-alone | What can one say with distances alone?
Limits, sequences that settle, and maps that keep things together, for any distance whatever. There the powers of two come closer and closer to zero.
:::

# Known by the others
@ Is there a kind of space in which every table can be drawn?

You arrive in a foreign town and do not know where you are. Somebody tells you: it is ten minutes from here to the station, four to the cathedral, and seven to the river. If you hear enough of this, you know the place. A place is known by its distances from the others.

Let us take this seriously. Instead of a point on paper we give each place a *row of numbers*, its distances from all the places of the table.

:::piece rows
:::

*Compare two rows.* The entries differ here by more and there by less. The largest difference is always the distance itself.

:::law The world of rows
Let $p_1, \dots, p_n$ be the places of a table that obeys the three rules. Give to the place $x$ the row of numbers $\bigl(d(x, p_1), \dots, d(x, p_n)\bigr)$. Then for any two places $x$ and $y$ the largest difference between their rows, taken entry by entry, is exactly $d(x, y)$.
:::

:::try rowproof
Prove it.
+++ A hint
Why can no difference be larger than $d(x, y)$? In which column do you find a difference of $d(x, y)$?
+++ Ours
By the third rule $d(x, p) \le d(x, y) + d(y, p)$, so $d(x, p) - d(y, p) \le d(x, y)$. With $x$ and $y$ exchanged one gets the same for the other sign. So no difference is larger than $d(x, y)$. In the column of the place $p = y$ the entries are $d(x, y)$ and $d(y, y) = 0$. They differ by exactly $d(x, y)$.
:::

So there is a world in which *every* finite table can be drawn. Its points are rows of $n$ numbers, and the distance of two rows is their largest difference. You know this distance if you play chess. A king moves one square in any direction, also diagonally. To get $5$ squares to the right and $3$ squares up he needs $5$ moves, the larger of the two numbers. A row of $n$ numbers is a square on a chessboard with $n$ directions. And each finite table with whole numbers tells how many moves a king needs there between some squares.

:::try king
Put the hut and the three villages on an ordinary chessboard with two directions, so that a king needs $3$ moves from each village to the hut and $6$ moves from one village to another. Is there room for a fourth village? For a fifth?
+++ Ours
Put the hut at $(0, 0)$ and the villages at $(3, 3)$, $(3, -3)$ and $(-3, 3)$. Any two of the villages differ by $6$ in some direction, and never by more. A fourth village can be at $(-3, -3)$.

There is no room for a fifth. All villages are at most $3$ away from the hut in both directions. If two of them differ by $6$ in a direction, then one is at $3$ there and the other at $-3$. A village that differs in this way from some other has one of its two numbers equal to $3$ or $-3$. Look at each village and note for both directions whether its number is at least $0$ or below $0$. There are only four possible notes. Two villages with the same note differ in no direction by $6$.
:::

:::try fewer
A row for $n \ge 2$ places does not need all $n$ entries. Show that one may leave out any one of the columns.
+++ Ours
For two places $x \ne y$ the difference $d(x, y)$ appears in the column of $y$, and also in the column of $x$. At most one of the two has been left out.
:::

## How many must one ask?

In the foreign town nobody will tell you the distances to all places. How many does one have to ask?

:::try where
On paper, with the usual distance: how many fixed points $p_1, p_2, \dots$ does one need, so that every point of the plane is known by its distances from them? And in a table with $n \ge 2$ places in which any two different places are at the distance $1$?
+++ A hint
Two circles that are not the same meet in at most two points. Where are they?
+++ Ours
*Three points on paper that are not on one line are enough.* Let $x$ and $y$ be two different points with the same distances from $p$. Then $p$ lies on the line of all points equally far from $x$ and $y$. If this were so for three fixed points, they would all be on this line. Two fixed points are not enough: a point and its mirror image in the line through $p_1$ and $p_2$ have the same distances from both.

*In the table one needs $n - 1$.* If two places $x$ and $y$ have not been asked, nothing distinguishes them. Both are at the distance $1$ from all who have been asked. If only one has not been asked, it is the one that is at the distance $1$ from all the others.
:::

So a flat sheet is very simple. Three witnesses know everything about every point. And [two figures with the same distances can be laid on one another](A:geo.motions.congruence). Among places that are all equally far from one another nobody is a good witness for anybody else.

The thought works for infinitely many places too. One only has to take care that the differences stay finite, and they do, as none is larger than $d(x, y)$. In this form it goes back to Maurice Fréchet, in 1910, and [Kazimierz Kuratowski](https://en.wikipedia.org/wiki/Kuratowski_embedding). It says that *the three rules are not too few*. Whoever invents a table with these rules, however strange, has described some points in the world of rows. No further rule holds for all distances.

# Is it a tree?
@ What can one read off from a table, without a drawing?

Before there were printers, books were copied by hand. Whoever copies makes mistakes, and whoever copies the copy repeats them and adds some new ones. Five copies of a text have come down to us. We compare them word by word and count in how many places two of them differ.

$$\begin{array}{c|ccccc}
 & A & B & C & D & E\\ \hline
A & 0 & 5 & 5 & 9 & 11\\
B & 5 & 0 & 6 & 10 & 12\\
C & 5 & 6 & 0 & 6 & 8\\
D & 9 & 10 & 6 & 0 & 6\\
E & 11 & 12 & 8 & 6 & 0
\end{array}$$

Who has copied from whom? If each mistake was made only once and never corrected, then the copies, the lost ones included, are joined by ways in which no ring occurs. Along each piece of a way some changes were made. The table says how long the way between any two is, and the drawing has to be found. A drawing without rings, made of finitely many pieces with positive lengths, is called a *tree*.

Go from $A$ to $B$ and from $A$ to $C$. The two ways run together for a while, and then they part. How long do they run together? If it is the length $t$, then the way from $B$ to $C$ has the length $d(A, B) + d(A, C) - 2t$. So
$$t = \tfrac12\bigl(d(A, B) + d(A, C) - d(B, C)\bigr) = \tfrac12(5 + 5 - 6) = 2 .$$
The table knows it. So we can draw the tree from $A$, branch by branch.

:::piece stemma
:::

*Move the bar up, and see who is still together. Then begin at another copy.* You see different drawings, but they are the same tree, held up at another point. That is also a warning. The table shows who hangs together with whom. It does not show which copy is the oldest, since it looks the same from each of them.

## When it works

For which tables does this succeed? Not for all. Four crossings around a block of houses, with a street of the length $1$ between neighbours, make a ring. There the numbers are $1, 1, 1, 1$ and twice $2$. Look at *four* places at a time, and divide them into two pairs. That can be done in three ways, and gives three sums:
$$d(x, y) + d(z, w), \qquad d(x, z) + d(y, w), \qquad d(x, w) + d(y, z) .$$

:::law A table that is a tree
The places of a finite table with the three rules can be put on a tree, so that the distances are the lengths of the ways, exactly if for any four places the two largest of the three sums are equal.
:::

For $A, B, C, D$ in the table above the sums are $5 + 6 = 11$, $5 + 10 = 15$ and $9 + 6 = 15$. For the block of houses they are $2$, $2$ and $4$, and the largest one stands alone.

We need a name for the length that two ways have in common. Choose one place $o$ of the table, and let
$$(x|y) = \tfrac12\bigl(d(o, x) + d(o, y) - d(x, y)\bigr) .$$

:::try sums
Show that the condition for the four places $o, x, y, z$ says the same as this: *of the three numbers $(x|y)$, $(x|z)$, $(y|z)$ the two smallest are equal.* Why is this so in a tree?
+++ A hint
Let $s = d(o, x) + d(o, y) + d(o, z)$. What is $d(o, z) + d(x, y)$, written with $s$ and $(x|y)$?
+++ Ours
By the definition $d(x, y) = d(o, x) + d(o, y) - 2(x|y)$. So $d(o, z) + d(x, y) = s - 2(x|y)$. In the same way the other two sums are $s - 2(x|z)$ and $s - 2(y|z)$. The largest sums belong to the smallest numbers.

In a tree $(x|y)$ is the length on which the ways from $o$ to $x$ and to $y$ run together. After they have parted they never meet again. Let $(y|z)$ be the largest of the three numbers. Until the length $(y|z)$ the ways to $y$ and to $z$ are one and the same. The way to $x$ leaves this common piece at some place, or it leaves both at its end. In both cases it leaves them at the same length, so $(x|y) = (x|z)$.
:::

:::try treeproof
Now the other direction. Let the condition hold. Build the tree.
+++ A hint
Take a stick of the length $d(o, x)$ for each place $x$, and glue any two sticks together from the bottom up to the height $(x|y)$. What could go wrong?
+++ Ours
First, $(x|y)$ is a possible height. By the third rule it is at least $0$ and at most $d(o, x)$ and $d(o, y)$.

What could go wrong is that gluing $x$ to $y$ and $y$ to $z$ up to the height $t$ would force $x$ and $z$ together where we do not want it. But if $t \le (x|y)$ and $t \le (y|z)$, then also $t \le (x|z)$, since the two smallest of the three numbers are equal. So being glued at the height $t$ divides the sticks that are so long into clear groups, and nothing is glued by accident.

It becomes a tree. Add the sticks one after the other. The new stick $x$ is glued to the earlier ones up to the largest of its numbers $(x|y)$, and up to there it runs along the stick of that $y$. From there on it is glued to nobody. So with each stick one new piece is attached at one point, or none, and no ring arises.

The distances are right. The way from the end of the stick $x$ to the end of the stick $y$ goes down to the height $(x|y)$ and up again. Its length is $d(o, x) + d(o, y) - 2(x|y) = d(x, y)$.
:::

The proof has used only sets of four that contain $o$. So one does not have to test all of them. And it is a recipe: it draws the tree. The theorem is connected with the name of Peter Buneman, who published it in 1971 in [a volume on mathematics in archaeology and history](https://mathworld.wolfram.com/TreeMetric.html). In the same way biologists draw family trees of living beings, from differences in their genes.

With real copies the two sums are never quite equal. A scribe may correct a mistake, or two scribes may make the same one. Then the table lies near to a tree, and one looks for the one that fits best. But one knows what one is looking for.

:::try clock
Suppose that the table is a tree, and that all its places except $o$ are equally far from $o$, as if all had been growing for the same time. Show that among any three of them the two largest distances are equal. So every triangle has two equal sides, and the third is not longer.
+++ Ours
If all are at the distance $h$ from $o$, then $d(x, y) = 2h - 2(x|y)$. The largest distances belong to the smallest numbers $(x|y)$, and the two smallest of three are equal.
:::

:::answer 1
A table can be a drawing on paper, squares on a chessboard, or a tree. **What does it mean to be near?** Compare with your first answer.
:::

# What does not lie flat
@ How far must one bend the truth to get a flat map?

The world of rows takes in everybody. But we are used to another one. In flat space, on paper or in more dimensions, one measures with the theorem of Pythagoras: the distance of two rows of numbers is the *square root of the sum of the squares* of the differences. We have seen that the hut and its valleys do not fit into it. How does one see that for other tables?

:::piece flat
:::

*Pull the corners.* The squares of the four sides are always at least as much as the squares of the two diagonals. When are they equal?

:::try quadrilateral
Let $a, b, c, d$ be four points of a flat space, of any number of dimensions. Show that
$$|a - c|^2 + |b - d|^2 \le |a - b|^2 + |b - c|^2 + |c - d|^2 + |d - a|^2 .$$
+++ A hint
It is enough to do it for a single coordinate, that is, for four numbers. The difference of the two sides is one square.
+++ Ours
For numbers one calculates that
$$\begin{aligned}(a - b)^2 &+ (b - c)^2 + (c - d)^2\\ + (d - a)^2 &- (a - c)^2 - (b - d)^2\\ &= (a - b + c - d)^2 .\end{aligned}$$
Both sides are $a^2 + b^2 + c^2 + d^2 - 2ab - 2bc - 2cd - 2da + 2ac + 2bd$. Add up over all coordinates. The difference is $|a - b + c - d|^2 \ge 0$. It is $0$ exactly if $a - b = d - c$, that is, if the figure is a parallelogram.
:::

Now go around the block of houses. The four sides are $1$, the diagonals are $2$. The squares of the sides add up to $4$, and those of the diagonals to $8$. So this block does not lie flat, in no number of dimensions, although it looks so harmless. And one sees how much one has to give up. If no distance may come out smaller than in the table, and none larger than $D$ times as much, then $8 \le 4D^2$, so $D \ge \sqrt2$. With $D = \sqrt2$ it can be done: draw a square with the side $\sqrt2$. Its diagonals are $2$.

## The cube

This is only the beginning. Take all rows of $n$ digits, each $0$ or $1$. They are the $2^n$ corners of a cube in $n$ dimensions. Let the distance be the number of places in which two rows differ, as for the copies of a text. This is the number of edges that one has to walk.

:::law The cube does not lie flat
Let $n \ge 1$. If one puts the $2^n$ corners into a flat space so that no distance becomes smaller, and none larger than $D$ times as much, then $D \ge \sqrt n$. And with $D = \sqrt n$ it can be done.
:::

:::try cube
Prove it. The corner opposite to $x$ is the one that differs from $x$ in all $n$ places. Show first: *for any $2^n$ points of a flat space, one for each corner, the squares of the distances between opposite corners add up to at most the sum of the squares of all edges.*
+++ A hint
For $n = 2$ this is the inequality for four points. Go from $n$ to $n + 1$: a cube consists of two smaller ones, and of the edges between them.
+++ Another hint
Let $x$ and $\bar x$ be opposite in the lower cube, and $x'$ and $\bar x'$ above them. Apply the inequality to $x, \bar x, \bar x', x'$. What are the diagonals?
+++ Ours
*The inequality.* For $n = 1$ there is one edge, and it joins the two opposite corners. Suppose that it is shown for $n$. In the cube with $n + 1$ dimensions take opposite corners $x, \bar x$ of the lower cube and the corners $x', \bar x'$ above them. The four sides of $x, \bar x, \bar x', x'$ are the pair $x\bar x$, opposite in the lower cube, the pair $\bar x'x'$, opposite in the upper cube, and two edges between the cubes. The diagonals $x\bar x'$ and $\bar xx'$ are two pairs that are opposite in the large cube. Add up the inequalities for four points over all pairs $x, \bar x$. On the left stand all opposite pairs of the large cube, each once. On the right stand the opposite pairs of the two smaller cubes, and each edge between them once. For the smaller cubes we may put the sum over their edges instead.

*The bound.* There are $2^{n-1}$ opposite pairs, at the distance $n$, and $n2^{n-1}$ edges of the length $1$. If no distance becomes smaller, and none larger than $D$ times as much, then
$$2^{n-1} n^2 \le n2^{n-1} D^2,$$
so $D^2 \ge n$.

*It can be done.* Take the usual corners, with coordinates $0$ and $1$, and enlarge everything by the factor $\sqrt n$. If two rows differ in $k \ge 1$ places, the corners now have the distance $\sqrt n\sqrt k$. As $1 \le k \le n$, this is at least $k$ and at most $\sqrt n\,k$.
:::

[Per Enflo](https://en.wikipedia.org/wiki/Per_Enflo) found this in 1969. It means that there is no fixed price for flatness. Whoever wants to replace a table by a flat picture, and be wrong by a factor of at most $10$, will fail with some table, namely with the corners of a cube with $101$ dimensions. The picture that everybody knows of the cube is the best one, and it is bad.

## The same formula, with squares

For trees there was a formula that decides everything. For flat space there is one too, and it looks nearly the same. Choose a place $o$, and let
$$x \cdot y = \tfrac12\bigl(d(o, x)^2 + d(o, y)^2 - d(x, y)^2\bigr) .$$

:::law A table that is flat
The places of a finite table with the three rules can be put into a flat space with exactly these distances, in some number of dimensions, if and only if
$$\sum_x \sum_y c_x c_y\,(x \cdot y) \ge 0$$
for all choices of real numbers $c_x$, one for each place.
:::

If the places are points of a flat space with $o$ at zero, then $x \cdot y$ is the inner product of $x$ and $y$. The double sum is the square of the length of $\sum c_x x$, and so it is not negative. Conversely, a symmetric table of numbers whose double sums are never negative [is the table of inner products of some vectors](A:lin.spectral.positive). These vectors are the places, for the distance is now right: $|x - y|^2 = x \cdot x + y \cdot y - 2\,(x \cdot y) = d(x, y)^2$, and the length of $x$ is $d(o, x)$, so that $o$ itself stands at zero.

For a tree the numbers $(x|y)$ said how much two ways have in common. For flat space $x \cdot y$ says how much two arrows have in common. This is more than a play with words.

:::try root
Let $d$ be the distance on a finite table that is a tree. It need not be flat, as the hut and its valleys show. Show that $\sqrt d$ is always flat.
+++ A hint
Give each piece of the tree a direction of its own.
+++ Ours
Let the tree consist of the pieces $e$ with the lengths $l_e$. Take a flat space with one coordinate for each piece. Choose $o$, and give the place $x$ the coordinate $\sqrt{l_e}$ for each piece $e$ on the way from $o$ to $x$, and $0$ for all others. (Cut the pieces first at all places, so that each way consists of whole pieces.) Two places $x$ and $y$ differ exactly in the pieces that lie on one of the two ways and not on the other. Together they are the way from $x$ to $y$. So the square of their distance is the sum of these $l_e$, and this is $d(x, y)$.
:::

So the three valleys lie flat after all, if one measures with the square root of the time. The hut is a corner, and the three ways up run along three edges that are at right angles to each other. For the corners of the cube it is the same. With the square root of the number of differing places they are the usual cube.

# Very many dimensions
@ What is near, if there is a great deal of room?

A photograph with a million dots is a row of a million numbers. So is a text, if one counts how often each word occurs. Computers compare such rows by their distances: show me the pictures that are near to this one. Our feeling for near and far comes from two or three dimensions. What happens to it here?

Throw a coin $n$ times and write down $0$ or $1$. You have a random corner of the cube with $n$ dimensions. Do this forty times and measure all the distances.

:::piece crowd
:::

*Go to more and more dimensions.* In two dimensions everything occurs. In ten thousand all the forty stand at nearly the same distance from each other. There is a nearest one and a farthest one, but the difference is hardly worth mentioning.

:::law Everybody is equally far
Let $k \ge 2$ corners of the cube with $n$ dimensions be chosen at random, by independent throws of a fair coin, and let $t > 0$. The chance that some two of them differ in a number of places that is at least $tn$ away from $\frac n2$ is at most $\dfrac{k^2}{8t^2n}$.
:::

:::try crowdproof
Prove it. In how many places do two random corners differ on average, and how much does this number vary?
+++ A hint
In each place two random digits differ with the chance $\frac12$, independently of the other places. Then use [the inequality of Chebyshev](A:prob.finite.markov-chebyshev): the chance of a deviation of at least $s$ is at most the variance divided by $s^2$.
+++ Ours
In each place the two digits differ with the chance $\frac12$. So the number of differing places is the number of heads in $n$ throws. Its mean is $\frac n2$ and its variance is $\frac n4$. By Chebyshev's inequality it deviates by at least $tn$ with a chance of at most $\frac{n/4}{t^2n^2} = \frac1{4t^2n}$. There are $\frac{k(k-1)}2 < \frac{k^2}2$ pairs. The chance that something happens to at least one pair is at most the sum of the chances, and so at most $\frac{k^2}{8t^2n}$.
:::

In flat space one takes the square root of these numbers, and that makes the differences even smaller. So whoever looks for the nearest picture among random ones finds nothing that deserves the name. That such a search works for real pictures shows that they are not random. They occupy a small and special part of all that would be possible.

## Nearly equal, and exactly equal

How many points can one place so that *all* distances are the same? On a line two, on paper three, in space four.

:::try exact
Show that in flat space with $n$ dimensions there are at most $n + 1$ points of which any two have the distance $1$.
+++ A hint
Let one of them be zero. What are the inner products of the others, by the formula?
+++ Ours
Let $o, x_1, \dots, x_m$ be such points, with $o$ at zero. The formula gives $x_i \cdot x_i = 1$ and $x_i \cdot x_j = \frac12(1 + 1 - 1) = \frac12$ for $i \ne j$. For real numbers $c_1, \dots, c_m$ we get
$$\Bigl|\sum_i c_i x_i\Bigr|^2 = \tfrac12 \sum_i c_i^2 + \tfrac12\Bigl(\sum_i c_i\Bigr)^2 .$$
This is $0$ only if all $c_i$ are $0$. So the arrows $x_1, \dots, x_m$ are linearly independent, and there are at most $n$ of them.
:::

In ten thousand dimensions there are at most $10\,001$ such points. But now let the distances be a little unequal. The bound with Chebyshev's inequality is weak. [Hoeffding's inequality](A:prob.finite.hoeffding) gives much more: the chance that two random corners deviate by at least $tn$ from $\frac n2$ is at most $2e^{-2t^2n}$. With $k$ corners the chance of any deviation is less than $k^2e^{-2t^2n}$. For $n = 10\,000$, $t = \frac1{20}$ and $k = 10^{10}$ this is less than $0.02$. So there are ten thousand million points in ten thousand dimensions, such that any two of them differ in more than $4500$ and in less than $5500$ places. Measured flat, no distance is more than $11$ per cent larger than any other. *A little tolerance, and instead of ten thousand there is room for ten thousand million.*

One can turn this round. If there is so much room, a few points do not need it. William Johnson and Joram Lindenstrauss showed that $N$ points in as many dimensions as you like can be moved into [a number of dimensions that grows only like the logarithm of $N$](A:prob.concentration.johnson-lindenstrauss), and all distances stay nearly as they were. Nearly: that is the word that decides. A table that need not be exactly right is something quite different from a table that must be.

# Somebody new
@ What must a new place say about itself?

So far the places were given. Now somebody comes and says: "I am new here. I live two hours from $A$, five from $B$ and three from $C$." Can that be true?

:::piece newcomer
:::

*Move the three distances of the newcomer.* Around each place stands a circle that shows what is said about it. The newcomer is possible if any two circles meet. They need not all go through one point. That would be a question about paper, and we ask only for a table.

:::law The newcomer
Let $X$ be a set of places with a distance $d$, and let $f$ give a number $f(x) \ge 0$ to each of them. There is a set of places that contains $X$, with the same distances, and a place $p$ with $d(p, x) = f(x)$ for all $x$ in $X$, exactly if for all $x$ and $y$ in $X$
$$f(x) - f(y) \le d(x, y) \le f(x) + f(y) .$$
:::

:::try laws
Prove it. Where does the case belong in which $f(x) = 0$ for some $x$?
+++ Ours
If there is such a $p$, both inequalities are the third rule, for the triangle $x, y, p$.

Conversely, let them hold. If $f(x) = 0$ for some $x$, then the two inequalities say $f(y) \le d(x, y) \le f(y)$ for all $y$. So $p = x$ will do. The newcomer is an old acquaintance. If $f$ is never $0$, add a new place $p$ and define its distances by $f$. The first two rules hold. The third one holds for triangles in $X$, and for triangles with $p$ it is just what the inequalities say. If the detour goes over $p$, it is the second one, and if $p$ is at an end, the first.
:::

We call an $f$ with these two inequalities a *newcomer* to $X$, also if it is an old place in disguise. Newcomers are polite. They need not say everything at once.

:::try guest
A newcomer has only spoken to some of the places, to a finite set $A$ that is not empty, and there both inequalities hold. Show that he can always be completed: there is a newcomer $g$ to all of $X$ with $g(a) = f(a)$ for all $a$ in $A$.
+++ A hint
How long would he need to $y$ if he had to go over one of the places of $A$?
+++ Ours
Let $g(y)$ be the smallest of the numbers $f(a) + d(a, y)$ with $a$ in $A$. For $y = b$ in $A$ this is $f(b)$, since $f(b) \le f(a) + d(a, b)$ for all $a$.

*First inequality.* Let $g(y) = f(a) + d(a, y)$. Then $g(x) \le f(a) + d(a, x) \le f(a) + d(a, y) + d(y, x) = g(y) + d(x, y)$.

*Second inequality.* Let $g(x) = f(a) + d(a, x)$ and $g(y) = f(b) + d(b, y)$. Then
$$g(x) + g(y) \ge d(a, x) + d(a, b) + d(b, y) \ge d(x, y),$$
as $f(a) + f(b) \ge d(a, b)$.
:::

## Missed by everybody

Some newcomers are special. They live as near to old places as one likes, and yet they are nobody's double. Take the fractions with their usual distance, and let $f(r) = |r - \sqrt2|$. This newcomer tells each fraction how far away he is. There are fractions to which he says "I am less than a millionth away". And no fraction is he. The fractions notice that somebody is missing, without ever having heard of $\sqrt2$.

:::law Nobody is missing
Let $X$ be a set, not empty, with a distance. Let $\hat X$ be the set of all newcomers $f$ to $X$ that take values as near to $0$ as one likes, and let the distance of $f$ and $g$ be the least upper bound of $|f(x) - g(x)|$. Then $\hat X$ contains a copy of $X$, each member of $\hat X$ has members of the copy as near as one likes, and in $\hat X$ nobody is missing any more: every sequence whose members come as near to each other as one likes, from some place on, has a limit.
:::

:::try missing
Prove it. Which newcomer is the copy of the place $x$? How far is $f$ from it?
+++ A hint
The copy of $x$ says $d(x, y)$ to each $y$. Show that its distance from $f$ is $f(x)$.
+++ Ours
The copy of $x$ is $\hat x(y) = d(x, y)$. It takes the value $0$. By the thought with the rows, the distance of $\hat x$ and $\hat y$ is $d(x, y)$.

*The distance from $f$ to $\hat x$ is $f(x)$.* The two inequalities say that $f(y) - f(x) \le d(x, y)$ and $d(x, y) - f(y) \le f(x)$. So $|f(y) - d(x, y)| \le f(x)$ for all $y$, and for $y = x$ this is an equality. As $f$ takes values as near to $0$ as one likes, there are copies as near to $f$ as one likes. The distances in $\hat X$ are finite too, since $f$ and $g$ are at most $f(x) + g(x)$ apart. The three rules hold for the least upper bounds.

*Nobody is missing.* Let $f_1, f_2, \dots$ be a sequence in $\hat X$ whose members come as near to each other as one likes. For each $x$ the numbers $f_1(x), f_2(x), \dots$ do the same, so they have a limit $f(x)$. For $\varepsilon > 0$ choose $N$ such that $|f_m(x) - f_n(x)| \le \varepsilon$ for all $m, n \ge N$ and all $x$. With $m$ growing one gets $|f(x) - f_n(x)| \le \varepsilon$ for all $x$. The two inequalities pass to the limit. And $f$ takes values as near to $0$ as one likes, since $f_N$ does and $f$ differs from it by at most $\varepsilon$. So $f$ is in $\hat X$, and it is the limit.
:::

So one can fill all holes at once, and the material is taken from the places themselves. A missing place is nothing but a consistent report of how far it is from all the others. This is the sentence about [heaps of fractions and the numbers between them](Q:line-gaps), said with distances and without an order. All constructions of this kind [lead to the same result](A:ana.near.completion-arrows).

:::read R:dev.ana.near.completion.the-horizon | What is added when a space is completed?
The same is told there with sequences. A walker who goes on for ever gets an end of the road, or two, or none. It depends on how one measures.
:::

:::answer 2
A place can be given by nothing but its distances. **What does it mean to be near?** What does a distance know about a place, and what does it not know?
:::

# A house with room for everybody
@ Is there one space that contains all tables?

A newcomer who has spoken to finitely many places need not be there yet. In the plane, three places that are at the distance $1$ from each other may wait for a fourth one at the distance $1$ from all three. The newcomer is possible, but there is no such point on paper. Is there a set of places in which *each* such wish is already fulfilled?

Let us first allow two distances only, $1$ and $2$.

:::try onetwo
Show that every table with $0$ on the diagonal in which only the numbers $1$ and $2$ occur elsewhere, the same in both directions, is a distance. So a newcomer may choose $1$ or $2$ freely for each place.
+++ Ours
The only thing to test is the third rule for three different places. On the left stands at most $2$, and on the right at least $1 + 1$.
:::

Here is a house for them. Its rooms are the numbers $0, 1, 2, 3, \dots$ For two rooms $m < n$ write $n$ with the digits $0$ and $1$, as computers do. Look at the digit that stands for $2^m$. If it is $1$, the distance from $m$ to $n$ is $1$. If it is $0$, the distance is $2$. That is all.

:::piece house
:::

*Choose the distances to the first six rooms, as you like.* Somebody with these distances is already there, and you can read off the number.

The same works for each finite set of rooms and for any wish. Choose a number $M$ larger than all the rooms in question, and let $n$ be the sum of $2^m$ over all rooms $m$ to which the distance shall be $1$, and of $2^M$. Then $n$ is larger than all of them, and its digits say the right thing. So in this house everybody is at home who is possible at all. And if one only throws a coin for the distance of any two of infinitely many rooms, $1$ or $2$, then [one gets the same house, up to the names of the rooms, with probability $1$](A:logic.models.random-graph).

## All fractions as distances

Now let all positive fractions be allowed as distances.

:::law The house
There is a set $U$, whose members can be written in a list, not empty, with a distance whose values are fractions, such that for each finite subset $A$ of $U$ that is not empty, and each newcomer to $A$ whose distances are fractions, somebody in $U$ has just these distances to $A$. Any two such houses are the same: there is a matching of their members that keeps all distances.
:::

:::try build
Build one.
+++ A hint
Begin with one place, and fulfil one wish after the other. How do you make sure that each wish gets its turn, although each new place brings new wishes?
+++ Ours
At each time there will be finitely many places. A *wish* consists of a finite set $A$ of places, not empty, and a newcomer to $A$ with fractions as distances. For finitely many places the wishes can be written in a list, as a wish is given by finitely many fractions.

Begin with one place. In the step number $n$ make a list of all wishes for the places that are there by now. Then fulfil the first $n$ wishes in each of the $n$ lists made so far, one after the other. To fulfil a wish, look whether somebody has the wanted distances already. If nobody has, let the newcomer speak to all the places that are there, over the shortest detour, as above. The new distances are sums of fractions and so again fractions, and none is $0$, for then he would be there. Add him.

Each wish that ever arises has some number in some list, and so its turn comes in some step. Let $U$ be the set of all places that are added at some time. A finite subset of $U$ is complete after finitely many steps, and so each wish for it is fulfilled.
:::

:::try same
Show that two such houses $U$ and $V$ can be matched so that all distances are kept. Then show that $U$ contains a copy of each table whose places can be written in a list and whose distances are fractions.
+++ A hint
Match finitely many first. Whom can you match with the next member of $U$?
+++ Ours
Write $U$ and $V$ as lists. Match any member of $U$ with any member of $V$. Suppose that finitely many pairs have been matched, with equal distances. Take the first member $u$ of $U$ that has no partner. Its distances to the matched members of $U$ are a newcomer to them, and so, carried over, to their partners in $V$. Somebody $v$ in $V$ has these distances. They are not $0$, so $v$ is none of the partners. Match $u$ with $v$. In the next step do the same with the first member of $V$ that has no partner, and so on, in turn. In the end nobody is left.

For a table one goes in one direction only. Its first place goes to any member of $U$. If the first $n$ places have their copies, then the distances of the next one are a newcomer to these copies, and somebody in $U$ has them.
:::

It is the same thought with which [Cantor matched the fractions with other orders](A:logic.models.dense-orders). There the wish was to stand between two neighbours. Here it is to have certain distances.

In the first step one may begin with any two finite parts of the house that have the same distances. So *whatever looks the same in the house, by its distances, is the same*: some rearrangement of the whole house takes the one part to the other and keeps all distances. In the plane this is so as well, but the plane is small. The house has room for the plane too, if one fills its holes. For the plane is known if one knows its points with fractions as coordinates, and their distances are, if not fractions, then as near to fractions as one likes. This completed house was one of the last discoveries of Pavel Urysohn, who [drowned in 1924 at the age of 26](https://en.wikipedia.org/wiki/Pavel_Urysohn). [It contains a copy of every space with a distance](https://en.wikipedia.org/wiki/Urysohn_universal_space) in which some list of places comes as near as one likes to all the others.

# Near without a number
@ Is every nearness a distance?

One can invent many distances. For texts, for photographs, for shapes. Is there for everything that one wants to call near a distance that says it?

Think of functions that give a number to each real number. One says that the functions $f_1, f_2, f_3, \dots$ *approach* $f$ if this is so at each single place: for each real number $x$ the numbers $f_1(x), f_2(x), \dots$ come as near to $f(x)$ as one likes and stay so. Nothing could be more natural. It is what one sees if one looks at one place at a time.

:::law No distance says it
There is no distance $d$ on the set of all functions from the real numbers to the real numbers such that $f_1, f_2, \dots$ approach $f$ at each place exactly if the numbers $d(f_n, f)$ approach $0$.
:::

:::try nodistance
Prove it. For each real number $s$ let $e_s$ be the function that is $1$ at $s$ and $0$ everywhere else. How far can $e_s$ be from the function $0$?
+++ A hint
Take infinitely many different $s_1, s_2, s_3, \dots$ What do $e_{s_1}, e_{s_2}, \dots$ approach?
+++ Another hint
How many $s$ can there be with $d(e_s, 0) \ge \frac1{100}$?
+++ Ours
Suppose that there is such a distance. Let $s_1, s_2, \dots$ be different real numbers. At each place $x$ at most one of the functions $e_{s_1}, e_{s_2}, \dots$ is not $0$. So they approach the function $0$, and $d(e_{s_n}, 0)$ approaches $0$.

So for each whole number $m \ge 1$ there are only finitely many $s$ with $d(e_s, 0) \ge \frac1m$. For otherwise one could choose infinitely many different ones, and their distances would not approach $0$. Now $e_s$ is not the function $0$, so $d(e_s, 0) > 0$, and this is at least $\frac1m$ for some $m$. So each real number $s$ is in one of these finite sets, and one can write all real numbers in a list: first those for $m = 1$, then those for $m = 2$, and so on. But [the real numbers do not fit into a list](A:top.trace.interval-uncountable).
:::

What has gone wrong? A distance has only a list of degrees of nearness: nearer than $1$, nearer than $\frac12$, nearer than $\frac13$, and so on. Whatever one wants to say, one of these is enough to say it. For functions, being near means being near *at this place and at that place*, up to this and that error. There are as many such demands as there are finite sets of places, and no list of them is enough for all.

So a distance is one way to say what is near, and not the only one. What remains if one gives up the numbers? One can still say for each place which sets *surround* it, so that whoever comes near must enter each of them in the end. Around $f$ these are the sets of all functions that differ from $f$ at certain finitely many places by less than a certain number. From this one can speak of limits, of continuous maps, of holes and of being in one piece, and never mention a number.

:::read R:dev.top.nearness.axioms.all-around | What does it mean to lie around a point?
Which rules must the surroundings of a point obey, if there is no distance to define them? Four are enough.
:::

# Your turn
@ Which world fits?

You know now several worlds for a table: paper, trees, the rows of a king, the house of Urysohn. And you have formulas that tell where a table belongs. In each of the following problems you have to choose.

## Four problems

:::try capital
**All trains go through the capital.** There are $n \ge 3$ towns, and the town $x$ is $h(x) > 0$ hours from the capital. Every journey between two different towns goes through the capital. Is this table a tree? Can it be drawn in flat space, with the capital? Without the capital, if all the $h(x)$ are equal?
+++ Ours
It is a tree, a star with the capital in the middle.

With the capital it is not flat, by the argument with the hut: the capital would lie on the segment between any two towns. Let $a$, $b$ and $c$ be three towns. From the capital, $b$ and $c$ would both lie in the direction opposite to $a$, so both on one side of it, and then the capital would not lie between $b$ and $c$.

Without the capital, and with equal $h$, any two towns are $2h$ apart. This is flat: $n$ points at equal distances exist in $n - 1$ dimensions. For example, take in $n$ dimensions the points with one coordinate $\sqrt2\,h$ and all others $0$. They all lie in the flat part where the sum of the coordinates is $\sqrt2\,h$.
:::

:::try closer
**Nobody comes closer.** There are finitely many places. Each is moved to one of the places, so that no two of them come closer to each other. Two places may move to more distant ones. Show that in fact all distances stay the same. Is this true for infinitely many places?
+++ A hint
Add up all the distances.
+++ Ours
Let the place $x$ go to $f(x)$, with $d(f(x), f(y)) \ge d(x, y)$ for all $x$ and $y$. Two different places do not come together, since their distance does not become $0$. So $f$ is a rearrangement of the finitely many places. Then the numbers $d(f(x), f(y))$, for all pairs, are the numbers $d(x, y)$ in another order, and have the same sum. As none has become smaller, none has become larger.

For infinitely many places it is false. Move the whole number $n$ to $2n$. All distances between whole numbers are doubled.
:::

:::try serve
**One place for all.** Around each of finitely many places $p_i$ lies a region with the radius $r_i \ge 0$, consisting of all that is at most $r_i$ away. Any two of the regions could meet, as far as the numbers go: $r_i + r_j \ge d(p_i, p_j)$. Show that in the world of rows, with the largest difference as distance, there is a point that lies in all the regions. Show that on paper this can fail.
+++ A hint
In the world of rows, what is a region, seen in one single coordinate?
+++ Ours
A row lies in the region of $p_i$ exactly if in each coordinate it is at most $r_i$ away from the number of $p_i$. So one can choose each coordinate for itself. In one coordinate the regions are segments of the line, and any two of them meet, since the numbers of $p_i$ and $p_j$ are at most $d(p_i, p_j) \le r_i + r_j$ apart. Take the largest of all left ends. It is not larger than any right end, since any two segments meet. So it lies in all the segments. Choose such a number in each coordinate.

On paper take three places at the distance $1$ from each other, and all radii $\frac12$. Any two discs touch, in the midpoint between them. The three midpoints are different, so no point lies in all three.
:::

:::try odd
**Only odd numbers.** Show that there are no four points on paper such that all six distances between them are odd whole numbers.
+++ A hint
Which of the formulas belongs to paper? Take one point as $o$, and look at the numbers $2\,(x \cdot y)$ for the other three. What remains if one divides them by $8$?
+++ Another hint
The square of an odd number leaves the remainder $1$ when it is divided by $8$. And three arrows on paper are linearly dependent, so that the determinant of their inner products is $0$.
+++ Ours
Let $o, x, y, z$ be such points. The square of an odd number leaves the remainder $1$ when it is divided by $8$. So $2\,(x \cdot x) = 2d(o, x)^2$ leaves the remainder $2$, and $2\,(x \cdot y) = d(o, x)^2 + d(o, y)^2 - d(x, y)^2$ leaves the remainder $1 + 1 - 1 = 1$. The same holds for the others. So the determinant of the nine numbers $2\,(x \cdot x), 2\,(x \cdot y), \dots$ is a whole number that leaves the same remainder as
$$\begin{vmatrix}2 & 1 & 1\\ 1 & 2 & 1\\ 1 & 1 & 2\end{vmatrix} = 4 .$$
So it is not $0$. But the arrows from $o$ to $x$, $y$ and $z$ lie in a plane, so they are linearly dependent, and [the determinant of their inner products is $0$](A:lin.svd.gram). This is a contradiction.

In space the proof says nothing, and four corners at the distance $1$ from each other show that there it is possible.
:::

## Still open

**Equal distances, measured differently.** In flat space with $n$ dimensions there are $n + 1$ points at equal distances, and no more. Now let the distance be another one, which also does not change if one shifts everything, and which grows in proportion if one enlarges. With the king's distance there are $2^n$ such points. In 1971 Clinton Petty conjectured that there are always at least $n + 1$, however one measures. For up to four dimensions this has been proved. For five, [a preprint of October 2026](https://arxiv.org/abs/2610.39967) gives a proof, which was found by a computer program and has not been judged by others so far. In general the question is open.

**A table with few different numbers.** Take $n$ points on paper and write down all their distances. Many numbers may occur several times. How few different ones can there be? For the points of a square grid their number is, up to a constant factor, $\frac{n}{\sqrt{\log n}}$. In 1946 Paul Erdős conjectured that one cannot do essentially better. Larry Guth and Nets Katz proved that there are always at least $\frac{cn}{\log n}$ different ones, with a fixed $c > 0$. For points in space and in more dimensions the corresponding question has recently been answered, but [on paper a gap remains](https://functor.network/user/3333/entry/2106).

:::answer 3
**What does it mean to be near?** Answer for the last time. Say what a distance must obey, what one can find out from it, and where it ends.
:::

:::ours
**Our answer.** To be near means that a number is small, and which number it is, is our choice. It may count hours, mistakes, or differing dots. It only has to obey three rules, of which the one about detours is the important one. These rules are enough: every finite table that obeys them is a true picture of points in the world of rows, where the largest difference counts.

Whether a table also lies on paper, or in flat space, or on a tree, is an additional property, and one can read it off from the table. For trees and for flat space one formula each decides it. Both ask how much two places have in common, seen from a third one. Not every table can be flattened, and for some the error is as large as one likes.

A place is what it says about its distances from the others. So one can add places that are missing, and there is a space with a list of places in which every finite wish for a new one, with fractions as distances, is already fulfilled.

But a distance is only one way to speak of nearness. For functions that are compared at each place no distance can say what is meant. What remains then is what lies around a point.
:::

:::found
- Why some tables of distances cannot be drawn, and three rules that they all obey
- A world of rows of numbers in which every finite table can be drawn exactly
- How to see that a table is a tree, and how to draw the tree
- A formula that decides whether a table is flat, and that the corners of a cube cannot be flattened without a large error
- That random points in very many dimensions are nearly equally far from each other
- When a new place is possible, and how to add all that are missing
- A house in which every finite wish for distances that are fractions is fulfilled
- That nearness of functions at each place is not a distance
:::
