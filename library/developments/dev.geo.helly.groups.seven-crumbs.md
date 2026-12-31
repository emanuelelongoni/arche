---
id: dev.geo.helly.groups.seven-crumbs
title: Can a cloud be divided into groups around one point?
status: draft
commission: the reading "can-crumbs-be-shared" of the inquiry "helly" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.helly.groups.seven-crumbs/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Put seven crumbs on the table, wherever you like. They can always be divided into three groups whose hulls have a common point: perhaps [a triangle and two segments that cross inside it][^seven], perhaps two triangles and one crumb inside both.

[^seven]: ![seven]
  Seven crumbs, one triangle, two segments, and the point that lies in all three.

With six crumbs this can fail.

:::write guess line | Write your guess
How many crumbs would you need for *four* groups around one point? Four crumbs are enough for two groups, and seven for three.
:::

## What we have, and what it costs

For two groups we know the answer. [Four points of the plane can always be divided into two groups whose hulls meet](/read/dev.geo.helly.few.crumbs-and-coin). This is Radon's theorem, and it comes from one relation between the points.

Can one use it again and again? Take sixteen crumbs, in four fours. Each four gives two groups and a point in both hulls. That makes four points $z_1, \dots, z_4$. Now apply Radon's theorem to these.

:::pause
What do you get for the sixteen crumbs?
+++
The $z_i$ are divided into two sets whose hulls have a common point $z$. Each $z_i$ lies in the hull of a first and of a second group of its four crumbs. Take one of the two sets. Put the first groups of its $z_i$ together, and then their second groups. Both hulls contain all $z_i$ of this set, and so they contain $z$. The other set gives two more groups in the same way. So there are four groups around $z$.
:::

Nothing is wrong with this, but it is wasteful. For four groups it takes $16$ crumbs, and we shall see that $10$ are enough. Each step forgets everything about the crumbs except for one point. *We shall do better by choosing all groups at once.*

Why are six crumbs too few for three groups? Put them at the corners of a triangle, two at each corner. If they are divided into three groups, each corner is missing in one of the groups, since it has only two crumbs. A common point would be an average without the first corner, and also one without the second and one without the third. In a triangle [the weights of a point are determined](/read/dev.geo.affine.determined.three-points). So all three would be $0$, and their sum is $1$.

:::pause
You may object that two crumbs cannot lie at the same place. Does it help to move them a little apart?
+++
No. Write every point of the plane with its three weights in the old triangle, which may be negative now. Move the crumbs so little that each of the weights changes by less than $\frac13$. Divide them into three groups. There is still a group without a crumb from the first corner. All its crumbs have a first weight less than $\frac13$, and so has every point of its hull. The same holds for the second and the third corner. So a common point would have three weights less than $\frac13$, and their sum would not be $1$.
:::

## Three colours

We leave the crumbs for a while and play another game. There are [three triangles, a red, a green and a blue one][^colours] (in the picture full, dashed and dotted), and each of them contains the point $0$. Choose one red corner, one green and one blue. Can you do it so that the new triangle contains $0$ as well?

[^colours]: ![colours]
  Three triangles around the hollow point, drawn as full, dashed and dotted lines. On the left a bad choice of corners, on the right one of them has been exchanged.

::live geo-helly/own-colours

If a choice is bad, one would like to improve it. *How does one see that a choice is better than another?* Measure how near the chosen triangle comes to $0$.

:::pause
Suppose that the chosen triangle misses $0$, and let $z$ be [its nearest point](/read/dev.geo.helly.corners.rubber-band) to $0$. Where on the triangle does $z$ lie? How many of the three corners are needed for it?
+++
The nearest point lies on the edge of the triangle, on a side or at a corner. So *two of the corners are already enough* for $z$, and the third one plays no part.

More exactly, the wall through $z$ perpendicular to the direction from $0$ to $z$ has the whole triangle behind it. The corners that are needed for $z$ lie in this wall.
:::

Say the blue corner is not needed. Then it may be exchanged. Let the *wall* be the line through $z$ perpendicular to the direction from $0$ to $z$. As $z$ is the nearest point, the whole chosen triangle lies on the wall or behind it. So the wall separates $0$ from the chosen triangle. But the blue *triangle* contains $0$. So it is not entirely behind the wall, and one of its corners $y$ lies on the side of $0$. Any such corner will do. We can even choose one with $y \cdot z \le 0$, and this makes the calculation short. If all three blue corners had $y \cdot z > 0$, then so would every average of them, and $0$ would not be one.

:::pause
Take $y$ in place of the old blue corner. Why does the new triangle come nearer to $0$?
+++
It still contains $z$, because the other two corners are enough for $z$. And it contains $y$, so it contains the segment from $z$ to $y$. Its points are $z + t(y - z)$, and

$$|z + t(y - z)|^2 = |z|^2 + 2t\,(y \cdot z - |z|^2) + t^2|y - z|^2 .$$

The bracket is at most $-|z|^2 < 0$. So for small $t > 0$ this is less than $|z|^2$.
:::

There are only finitely many choices, and each exchange makes the distance smaller. So the game ends, and it can end only when the triangle contains $0$. *Do not search for a good choice. Take the best one, and show that every one that is not good can be improved.*

:::atom geo.discrete.colourful-caratheodory | Few points, one of each colour
(Bárány) Let $S_1, \dots, S_{d+1}$ be finite subsets of $\mathbb{R}^d$ with $0$ in the hull of $S_i$ for each $i$. Then there are $x_i \in S_i$ such that $0$ is in the hull of $\lbrace x_1, \dots, x_{d+1} \rbrace$.
:::

In $\mathbb{R}^d$ the proof is the same. The needed corners lie in a wall of dimension $d - 1$, so [$d$ of them are enough](/read/dev.geo.helly.few.crumbs-and-coin), and one of the $d + 1$ colours is free. If all $S_i$ are the same set $S$, this says that $d + 1$ points of $S$ are enough for the point $0$. This is Carathéodory's theorem, which we knew before. The theorem on colours is stronger, and it is called the *colourful Carathéodory theorem*.

::drills colours

## From colours to groups

Now back to the seven crumbs $x_1, \dots, x_7$. A division into three groups is a choice: for each crumb one of the numbers $1$, $2$, $3$. *And the theorem on colours is a theorem on choices.* So let every crumb be a colour, with three points to choose from, one for each group.

Take three vectors $v_1, v_2, v_3$ of the plane that have the sum $0$ and do not lie on one line. For example $(1, 0)$, $(0, 1)$ and $(-1, -1)$.

:::pause
For which numbers $\alpha_1, \alpha_2, \alpha_3$ is $\alpha_1v_1 + \alpha_2v_2 + \alpha_3v_3 = 0$?
+++
For our example the sum is $(\alpha_1 - \alpha_3,\ \alpha_2 - \alpha_3)$. It is $0$ exactly if all three numbers are *equal*. For other vectors of this kind it is the same. Since $v_3 = -v_1 - v_2$, the sum is $(\alpha_1 - \alpha_3)v_1 + (\alpha_2 - \alpha_3)v_2$. And $v_1$ and $v_2$ are independent, since otherwise all three would lie on one line.
:::

This is the point of the whole trick: a sum that vanishes says that three things are equal. We want three averages to be equal, one for each group.

Write the crumb $x_i$ with a $1$ below it, as $y_i = (x_i, 1) \in \mathbb{R}^3$. If the crumb number $i$ goes into the group $j$, let it be represented by the $3 \times 2$ matrix $y_iv_j^{\top}$, whose entry in row $a$ and column $b$ is the product of the entry $a$ of $y_i$ and the entry $b$ of $v_j$. These matrices lie in the space of all $3 \times 2$ matrices, which has dimension $6$.

:::pause
Let the colour $S_i$ consist of the three matrices $y_iv_1^{\top}$, $y_iv_2^{\top}$, $y_iv_3^{\top}$. Can the theorem on colours be applied?
+++
Yes. The mean of the three is $\frac13\,y_i(v_1 + v_2 + v_3)^{\top} = 0$, so $0$ is in the hull of each $S_i$. The space has dimension $6$, and there are $6 + 1 = 7$ colours. *This is where the seven comes from.*
:::

So one can choose a group $j(i)$ for each crumb, and weights $\lambda_i \ge 0$ with the sum $1$, such that $\sum_i \lambda_i\,y_iv_{j(i)}^{\top} = 0$. Collect what belongs to one group: $w_j = \sum_{j(i) = j}\lambda_iy_i$. Then

$$w_1v_1^{\top} + w_2v_2^{\top} + w_3v_3^{\top} = 0 .$$

In each row this is a relation between $v_1, v_2, v_3$. So $w_1 = w_2 = w_3$.

:::pause
Finish the proof. What does the last entry of $w_1 = w_2 = w_3$ say? And the first two?
+++
The last entry of $w_j$ is the sum of the weights in the group $j$. The three sums are equal, and together they are $1$. So each is $\frac13$, and no group is empty.

The first two entries of $3w_j$ are then the average of the crumbs of the group $j$ with the weights $3\lambda_i$, which have the sum $1$. This point is the same for all three groups. It lies in all three hulls.
:::

:::atom geo.discrete.tverberg | Tverberg's theorem
Let $d \ge 1$, $r \ge 2$ and $N = (r - 1)(d + 1) + 1$. Any points $x_1, \dots, x_N$ in $\mathbb{R}^d$ can be divided into $r$ groups, none of them empty, such that the hulls of the groups have a common point.
:::

For $r$ groups one takes $r$ vectors in $\mathbb{R}^{r-1}$ that have the sum $0$ and span the space. Then $v_1, \dots, v_{r-1}$ span it, too, since $v_r = -v_1 - \dots - v_{r-1}$. So these $r - 1$ vectors are independent, and as above the only relations between all $r$ have equal coefficients. Nothing else changes. For four groups in the plane this gives $3 \cdot 3 + 1 = 10$ crumbs.

[Helge Tverberg][^tverberg] found the first proof in 1964, on a cold morning in a hotel room in Manchester. The way through the colours is due to Karanbir Sarkaria, and Imre Bárány found the theorem on colours.

[^tverberg]: *A generalization of Radon's theorem*, [Journal of the London Mathematical Society 41 (1966)](https://doi.org/10.1112/jlms/s1-41.1.123).

One crumb fewer is not enough, in any dimension and for any number of groups.

:::atom geo.discrete.false-tverberg | One point fewer
Let $d \ge 1$ and $r \ge 2$. Any $(r - 1)(d + 1)$ points in $\mathbb{R}^d$ can be divided into $r$ groups, none of them empty, whose hulls have a common point.
:::

::drills groups

## The middle, seen directly

[Every cloud has a middle](/read/dev.geo.helly.middle.endless-vote), also called a *centrepoint*: a point $c$ such that every closed half-plane that contains $c$ contains at least a third of the crumbs. It was found by counting what large groups miss. Now one can see it.

:::pause
Let $n = 3(r - 1) + 1$ crumbs be divided into $r$ groups whose hulls have the common point $c$. Let $H$ be a closed half-plane that contains $c$. Why does it contain at least $r$ crumbs?
+++
It contains a crumb of every group. For if all crumbs of a group lay outside of $H$, their hull would, too, since the complement of $H$ is convex. But $c$ lies in this hull and in $H$. There are $r$ groups without common members, so there are at least $r$ crumbs in $H$.
:::

And $r = \frac{n + 2}3$ is more than a third of $n$. *Each group is a witness, and every half-plane through $c$ must take one from each.*

:::write whole-proof proof | The colours, from memory
Three finite sets of points of the plane, red, green and blue, each have $0$ in their hull. Show that one can choose one point of each colour so that $0$ lies in the hull of the three.
+++ hint
Among all choices take one whose hull comes nearest to $0$.
+++
There are finitely many choices. Take one whose hull $C$ has the smallest distance from $0$, and suppose that this distance is not $0$. Let $z$ be the point of $C$ nearest to $0$. Then $x \cdot z \ge |z|^2$ for all $x \in C$.

Write $z$ as an average of the three chosen points, with weights that are not negative. Taking the product with $z$, we see that only points $x$ with $x \cdot z = |z|^2$ have a positive weight. These lie on a line. On a line an average of three points is one of two of them. So one of the three points, say the blue one, is not needed for $z$.

If $y \cdot z > 0$ for all blue points $y$, this would hold for all averages of them, and not for $0$. So there is a blue point $y$ with $y \cdot z \le 0$. Exchange the blue point for $y$. The new hull contains $z$ and $y$, and so it contains $z + t(y - z)$ for $0 \le t \le 1$. The square of the length of this is $|z|^2 + 2t(y \cdot z - |z|^2) + t^2|y - z|^2$, which is less than $|z|^2$ for small $t > 0$. This contradicts the choice.
:::

:::recall guess
Ten crumbs are enough for four groups in the plane, and in general $3(r - 1) + 1$ for $r$ groups. This was your guess for four groups:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a step is repeated and each time only one point is kept, much is lost. Look for a way to decide everything at once.
- Take the choice that is best in some measure, and show that a bad one can be improved.
- If something is not needed for the nearest point, it is free to be exchanged.
- A decision for one of $r$ groups can be written as a choice of one of $r$ vectors that have the sum $0$ and span a space of dimension $r - 1$. That a weighted sum of them vanishes then means that all groups have the same weight.
- Separate groups around one point are separate witnesses: every closed half-plane through the point takes one crumb from each. If there are at least a third as many groups as crumbs, the point is a middle.
:::

## Problems

::problem x.geo.discrete.centre-point

:::write nine-crumbs proof | Nine crumbs, three triangles
Nine crumbs lie in the plane. By the theorem on the middle there is a point $c$ such that every closed half-plane that contains $c$ contains at least three of the crumbs. Suppose that $c$ is not one of the crumbs.

Look from $c$ at the crumbs, and number them $p_1, \dots, p_9$ in the order in which you see them when you turn once to the left. (If several lie in the same direction, number them in any order.) Show that the three triangles $p_1p_4p_7$, $p_2p_5p_8$ and $p_3p_6p_9$ all contain $c$. A triangle may be so flat here that it is a segment.
+++ hint
If you turn from $p_1$ to $p_4$, by which angle do you turn? What would it mean if it were more than $180$ degrees?
+++
Suppose that you turn by more than $180^\circ$ from $p_i$ to $p_{i+3}$, where the numbers are continued with $p_{10} = p_1$ and so on. Strictly between these two directions you see at most the two crumbs $p_{i+1}$ and $p_{i+2}$. In a sector of more than $180^\circ$, without its two edges, there is room for a closed half-plane with $c$ on its border. Except for $c$ all its points are seen strictly between the two directions. So it contains at most two crumbs. This contradicts the choice of $c$.

So the three turns from $p_1$ to $p_4$, to $p_7$ and back to $p_1$ are at most $180^\circ$ each, and together they are $360^\circ$. If $c$ were not in the hull of $p_1, p_4, p_7$, there would be a line through $c$ with all three strictly on one side. Then they would be seen within less than $180^\circ$, and the turn over the empty rest would be more than $180^\circ$. So $c$ lies in the triangle. For the other two it is the same.

*With $3r$ crumbs one gets $r$ triangles around $c$ in this way, if $c$ is not one of the crumbs.* Tverberg's theorem needs two crumbs fewer for $r$ groups, but its groups need not be triangles.
:::

:::write two-groups proof | Two groups from two signs
Carry out the proof through the colours for two groups in the plane. Which vectors $v_1, v_2$ do you take? What are the colours, and in which space? Show that the result is Radon's theorem.
+++
Two vectors of $\mathbb{R}^1$ with the sum $0$ and no other relation than its multiples: $v_1 = 1$ and $v_2 = -1$. The crumb $x_i$ becomes $y_i = (x_i, 1) \in \mathbb{R}^3$, and its colour is $S_i = \lbrace y_i, -y_i \rbrace$. The mean of the two is $0$. The space has dimension $3$, so there must be four colours, that is, four crumbs.

The theorem gives signs $\varepsilon_i$ and weights $\lambda_i \ge 0$ with the sum $1$ and $\sum \lambda_i\varepsilon_iy_i = 0$. So with $c_i = \lambda_i\varepsilon_i$ we have $\sum c_i = 0$ and $\sum c_ix_i = 0$, and not all $c_i$ are $0$. This is the relation from which Radon's theorem was proved. Put the crumbs with $c_i > 0$ into one group and all others into the other. *There the relation came from counting equations. For two groups the signs of a relation do the choosing, and for more groups one needs more than two signs.*
:::
