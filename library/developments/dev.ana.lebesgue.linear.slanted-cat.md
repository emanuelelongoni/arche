---
id: dev.ana.lebesgue.linear.slanted-cat
title: What does a determinant do to volume?
status: draft
commission: the reading "what-determinant-volume" of the inquiry "measure" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.lebesgue.linear.slanted-cat/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Push the top of a stack of paper sideways. From the side the stack was a rectangle, and now it is slanted, longer and thinner. Its area is the same. If the top has moved by at most the width of the stack, one can see it: [cut off a triangle][^cut] and put it back on the other side.

[^cut]: ![cut]
  The triangle that hangs over on the right fills the gap on the left.

Now draw [a cat][^cat] on the side of the stack, before you push. After the push the cat is slanted too. Has its area changed?

[^cat]: ![cat]
  The same cat before and after the push. Each sheet has only moved sideways.

Cutting does not help here. A cat is round, and nobody can cut it into finitely many triangles. And the cat is still harmless. What about a dust, or any other Borel set?

:::write guess line
What do you believe about the area of the cat? And what would you say to somebody who believes that a push may change the area of a very ragged set, although it keeps the area of all rectangles?
:::

## Follow every little square

One can begin like this. Cover the cat with small squares, almost without waste. After the push each square has become a slanted figure of the same area, and these figures cover the slanted cat. So the cat has not become larger. Push back, and the same argument shows that it has not become smaller.

:::pause
This is a proof for the push. What does one need to do the same for any linear map $A$ of the plane that has an inverse?
+++
One has to know that $A$ multiplies the area of *every* square, small or large, wherever it lies, by the same number. Then covers of a set $E$ become covers of its image with the price multiplied by this number. So one must find the area of all the figures that arise. In space these are slanted boxes, and nobody likes to cut them.
:::

So there is work to do, and the work is a calculation with slanted figures. Let us not do it. Let us ask a different question: *what kind of thing is the new area?*

## One factor for all sets

Let $A$ be an invertible linear map of $\mathbb R^n$ to itself. For each Borel set $E$ let

$$\nu(E) = \lambda(AE) ,$$

[the volume of the image][^borel]. What do we know about $\nu$?

[^borel]: The image $AE$ is a Borel set, for it consists of the points that the inverse map sends into $E$, and this map is continuous. The letter $\lambda$ stands for the volume, in the plane for the area.

:::pause
Is $\nu$ a measure? What happens to $\nu(E)$, if $E$ is translated by $x$? Is $\nu$ finite on the unit cube?
+++
It is a measure, because sets without a common point have images without a common point, and a union goes to the union of the images. If $E$ is translated by $x$, the image is translated by $Ax$, since $A(e + x) = Ae + Ax$. So $\nu(E + x) = \nu(E)$. And the image of the unit cube is bounded, so its volume is finite.
:::

But [there is only one volume][^only]! So $\nu$ is a multiple of $\lambda$, and there is a number $c(A)$ with

$$\lambda(AE) = c(A)\,\lambda(E)$$

for *all* Borel sets $E$.

[^only]: A measure on the Borel sets of $\mathbb R^n$ that no translation changes and that is finite on the unit cube is a multiple of the volume. [How few sets decide a measure?](/read/dev.ana.measure.generator.four-boxes)

We have calculated nothing, and the ragged sets are already done. Whatever $A$ does to the area of one square, it does to every square, every cat and every dust. All that remains is to find one number, and for this one may choose the set that is most convenient: *any Borel set whose volume is finite and positive*.

The numbers $c(A)$ also know about products. First apply $B$ and then $A$. The volume is multiplied by $c(B)$ and then by $c(A)$. So $c(AB) = c(A)\,c(B)$.

:::pause
The unit square is a good test set for the push $S(x, y) = (x + y, y)$. Find $c(S)$. What does this say about the cat?
+++
The image of the unit square is the slanted figure of all $(x, y)$ with $0 \le y < 1$ and $y \le x < y + 1$. Take the part with $x \ge 1$ and move it to the left by $1$. It fills exactly what is missing from the unit square. So the image has the area $1$, and $c(S) = 1$. The cat has kept its area.
:::

:::recall guess
A push keeps the area of the square, so its factor is $1$. The factor is the same for all Borel sets. So the cat, the dust and every other Borel set keep their areas.
:::

::drills factor

::live ana-lebesgue/own-cat show=factor

## It is the determinant

We could now test one matrix after the other on the unit cube. But the factor respects products, so it is enough to know it for matrices from which all others can be made. Each invertible matrix is [a product of simple ones][^simple], and there are three kinds of them.

[^simple]: Each step of elimination multiplies by such a matrix from the left, and an invertible matrix ends as the identity. [Why does every road lead to the same reduced matrix?](/read/dev.lin.pivot.unique.same-form)

- *Two coordinates are exchanged.* The unit cube goes to itself, so $c = 1$.
- *One coordinate is multiplied by* $a \ne 0$. The unit cube becomes a box with one edge of length $|a|$, so $c = |a|$.
- *A multiple of one coordinate is added to another one.* This is a push. We know it for the multiple $1$.

:::pause
The push $S_a(x, y) = (x + ay, y)$ with $a \ne 0$ can be made from the push $S$ with $a = 1$ and from a change of scale. How? What is its factor?
+++
First multiply $y$ by $a$, then push with $S$, then divide $y$ by $a$. This sends $(x, y)$ to $(x, ay)$, to $(x + ay, ay)$, to $(x + ay, y)$. The factors are $|a|$, $1$ and $\frac1{|a|}$. So $c(S_a) = 1$. In $\mathbb R^n$ the other coordinates stay as they are, and exchanges of coordinates give all other pushes.
:::

The determinants of these three kinds are $-1$, $a$ and $1$. And [determinants respect products too][^same]. So $c(A) = |\det A|$ for every invertible matrix $A$.

[^same]: $\det(AB) = \det A \cdot \det B$. There the reason was the same: all volumes with a sign are multiples of one. [What does a linear map do to every volume?](/read/dev.lin.det.maps.same-factor)

:::atom ana.lebesgue.linear | The factor is the determinant
Let $A$ be a real $n \times n$ matrix. If $A$ is invertible, then

$$\lambda(AE) = |\det A|\,\lambda(E)$$

for every Borel set $E$ in $\mathbb R^n$. If $A$ is not invertible, the image of the whole space has the volume $0$.
:::

:::pause
Prove the last sentence. The image $V$ is a subspace that is not the whole space. Take a vector $e$ outside $V$, and look at the [translates of a bounded piece][^plates] of $V$.
+++
Let $K$ be the part of $V$ in some ball. The sets $K + \frac1m e$ for $m = 1, 2, 3, \dots$ have no common points, for the difference of two of the shifts is a multiple of $e$, not $0$, and not in $V$. All have the volume of $K$, and all lie in one larger ball. So infinitely many equal volumes have a finite sum. So $\lambda(K) = 0$. And $V$ is the union of a sequence of such pieces.
:::

[^plates]: ![plates]
  Infinitely many copies of a flat piece fit into one ball. So each has the volume $0$.

## A ball does not notice a rotation

The proof was short, but it follows the steps of elimination, and these tell us little about space. For a rotation it is even strange: one writes it as a product of pushes and stretches, each of which spoils all angles, and in the end the volume has not changed. There must be a better reason.

There is. We may choose the test set. Which set is made for rotations?

:::pause
Let $U$ keep the distance of each point from the origin. What is the image of the unit ball? What is $c(U)$?
+++
The image of the ball is the ball itself, because $U$ and its inverse keep the distance from the origin. The ball has a finite and positive volume. So $c(U) = 1$. We need not know what this volume is.
:::

This holds for rotations, for reflections and for everything composed of them, all [orthogonal][^orth] maps. No angle was needed, and no formula.

[^orth]: A linear map is orthogonal if it keeps the length of each vector. Its determinant is $1$ or $-1$.

And the other matrices? Here helps a [theorem of linear algebra][^svd]: each matrix is $UDV$, where $U$ and $V$ are orthogonal, and $D$ multiplies the coordinates by numbers $s_1, \dots, s_n \ge 0$. So every linear map does three things: it turns, it stretches along the axes, and it turns again, where a turn may be a reflection too. Only the stretching changes volumes, by the factor $s_1 \cdots s_n$. As $\det U$ and $\det V$ are $\pm1$, this is $|\det A|$.

[^svd]: The singular value decomposition. [The theorem](/atom/lin.svd.existence)

Now one can *see* the determinant. The unit ball goes to [an ellipsoid with the half axes][^ellipse] $s_1, \dots, s_n$, some of which may be $0$, and $|\det A|$ is their product.

[^ellipse]: ![ellipse]
  The unit disc and its image under a linear map. The area is multiplied by the product of the half axes.

::live ana-lebesgue/own-cat show=ball

The two proofs begin in the same way and then [ask different sets][^compare]. The first one asks the cube and needs only elimination. The second one asks the ball and shows what the number means.

[^compare]: [A comparison of the two proofs](/atom/ana.lebesgue.linear.comparison)

::proofs two-proofs

:::pause
An ellipse has the half axes $a$ and $b$. What is its area, if you know that the unit disc has the area $\pi$? Is it possible to find the *length* of the curve in the same way?
+++
The ellipse is the image of the unit disc under $(x, y) \mapsto (ax, by)$. So its area is $\pi ab$. For lengths there is no such factor. A stretch along one axis changes the lengths of lines in some directions and keeps them in others. So the length of the ellipse needs an integral.
:::

::drills ball

## What the volume cannot see

A reflection has the determinant $-1$, and it changes no volume. So the volume forgets the sign. The sign says whether a map turns a left hand into a right hand. A size does not know this. It lives with [areas that have a sign][^sign].

[^sign]: There the area of a figure depends on the order in which one names its sides. [Why must an area have a sign?](/read/dev.lin.det.sign.two-squares)

And the whole page has spoken of maps with one factor everywhere. A bent map stretches more here and less there. But if it is smooth, it is nearly linear near each point, so it has a factor at each place, and [one has to add up][^bent].

[^bent]: [Change of variables](/atom/ana.lebesgue.change-of-variables)

## Two tiles for one floor

Here is something that one can do with volumes, although the question has nothing to do with them. Take all points of the plane whose two coordinates are whole numbers. Among them look at those of the form $m\,(3, 1) + k\,(1, 2)$ with whole numbers $m$ and $k$. They form a subgroup $L$. How many cosets has it?

One can try to list them. Or one can lay the floor twice. The slanted tile with the sides $(3, 1)$ and $(1, 2)$, moved by all points of $L$, [covers the plane once][^tiles]. Now make another tile: choose one point from each coset, and put a unit square on it. If this tile is moved by all points of $L$, there is a unit square on every point with whole coordinates, and each only once. So it covers the plane once too.

[^tiles]: ![tiles]
  A slanted tile, and a tile of five unit squares. Moved by the same points, each covers the plane once.

:::pause
Two tiles are moved by the same countable group $L$ of translations, and each covers the plane exactly once. Why have they the same area? How many cosets has $L$?
+++
Let $E$ and $E'$ be the tiles. Cut $E$ into its parts in the different copies of $E'$. Move each part back by the shift of its copy. The parts now lie in $E'$, and they fill it exactly once, because the copies of $E$ cover each point once. So the areas are equal. The first tile has the area $|3 \cdot 2 - 1 \cdot 1| = 5$. The second one has as many unit squares as there are cosets. So there are five.
:::

The same argument shows that for a matrix $A$ with whole entries and $\det A \ne 0$ the subgroup of all $Av$, with $v$ in $\mathbb Z^n$, has [exactly $|\det A|$ cosets][^index] in $\mathbb Z^n$. A question about groups is answered by a volume.

[^index]: [The problem on its own](/atom/x.ana.length.count-by-volume). [Why do all the cosets of a subgroup have the same size?](/read/dev.grp.cosets.lagrange.equal-cosets)

::drills tiles

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Uniqueness is a way to calculate. Do not follow the cat. Ask what the new volume still satisfies, and it must be a multiple of the old one.
- An invertible linear map multiplies the volumes of all Borel sets by one number. To find it, one Borel set of finite positive volume is enough, and you may choose it.
- The number is $|\det A|$. A cube shows it for simple matrices, and a ball shows at once that rotations and reflections change no volume.
- A map without an inverse sends the whole space to a set of volume $0$.
- Two tiles that cover the space once with the same countable group of translations have the same volume.
:::

:::write proof proof | From memory
Let $A$ be an invertible real $n \times n$ matrix. You know that a measure on the Borel sets of $\mathbb R^n$ that no translation changes and that is finite on the unit cube is a multiple of the volume $\lambda$. Show that there is a number $c(A)$ with $\lambda(AE) = c(A)\lambda(E)$ for all Borel sets $E$, and that $c(A) = 1$ if $A$ is orthogonal.
+++ hint
Which measure depends on $A$? For the second part find a set that $A$ sends to itself.
+++
For a Borel set $E$ let $\nu(E) = \lambda(AE)$. The set $AE$ consists of the points that the continuous map $A^{-1}$ sends into $E$, so it is a Borel set. As $A$ is one-to-one, sets without common points have images without common points, so $\nu$ is a measure. As $A(E + x) = AE + Ax$, we have $\nu(E + x) = \nu(E)$. The image of the unit cube is bounded, so $\nu$ is finite there. So $\nu = c(A)\lambda$. If $A$ is orthogonal, $A$ and $A^{-1}$ keep the distance from the origin, and the unit ball $B$ satisfies $AB = B$. As $0 < \lambda(B) < \infty$, it follows that $c(A) = 1$.
:::

## Problems

:::write simplex proof | Sort the coordinates
1. Take all points $(x_1, \dots, x_n)$ with $0 \le x_1 \le x_2 \le \cdots \le x_n \le 1$. Find the volume of this set without any integral.
2. What is the volume of a pyramid in $\mathbb R^3$ with a triangle as its base and the corners $v_0, v_1, v_2, v_3$?
+++ hint
How many sets like the first one fill the cube, one for each order of the coordinates?
+++
1. Each point of the cube $[0, 1]^n$ has its coordinates in some order. There are $n!$ orders. The sets that belong to them arise from the first one by exchanges of coordinates, so they all have the same volume. Two of them have only points in common that have two equal coordinates, and these lie in finitely many subspaces of volume $0$. So the volume is $\frac1{n!}$.
2. Let $M$ be the matrix with the columns $v_1 - v_0$, $v_2 - v_0$, $v_3 - v_0$. The volume is $\frac16|\det M|$. For the pyramid of all $(t_1, t_2, t_3)$ with $t_i \ge 0$ and $t_1 + t_2 + t_3 \le 1$ this is part 1, since $(t_1, t_2, t_3) \mapsto (t_1, t_1 + t_2, t_1 + t_2 + t_3)$ has the determinant $1$ and sends it to the set there with $n = 3$. Every other one is the image of this pyramid under $M$, followed by a translation. If $\det M = 0$, it is flat and has the volume $0$. ([The problem in every dimension](/atom/x.ana.length.simplex).)
:::

:::write ellipse short | The largest triangle in an ellipse
Among all triangles with corners on a circle of radius $1$, the triangles with three equal sides have the largest area, $\frac{3\sqrt3}4$. How large can a triangle be whose corners are on an ellipse with the half axes $a$ and $b$? How many such largest triangles are there?
+++ hint
Which map sends the circle to the ellipse? What does it do to the areas of two triangles?
+++
The map $(x, y) \mapsto (ax, by)$ sends the circle to the ellipse and triangles to triangles, and it multiplies all areas by $ab$. So it sends the largest triangles to the largest ones. The largest area is $\frac{3\sqrt3}4ab$. There are infinitely many, one through each point of the ellipse, because this is so on the circle. They look very different, but [an affine map does not see sides and angles](/read/dev.geo.affine.determined.three-points). It sees which of two areas is the larger one.
:::
