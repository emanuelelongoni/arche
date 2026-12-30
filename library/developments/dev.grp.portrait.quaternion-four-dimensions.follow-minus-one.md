---
id: dev.grp.portrait.quaternion-four-dimensions.follow-minus-one
title: Is there a figure whose motions form the quaternion group?
status: draft
commission: the reading "what-quaternion-group-show" of the inquiry "small-specimens" in docs/proposals/levels
mathematics: dev.grp.portrait.quaternion-four-dimensions.follow-minus-one/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

So far a figure was given and we asked what its group remembers. Now a group is given, and we ask where it can act.

The *quaternion group* has the eight elements $\pm1, \pm i, \pm j, \pm k$. They are multiplied by the rules
$$\begin{aligned} &i^2 = j^2 = k^2 = -1, \\ &ij = k, \quad jk = i, \quad ki = j, \\ &ji = -k, \quad kj = -i, \quad ik = -j . \end{aligned}$$

The group of the square also has eight elements, and it moves four corners. What does the quaternion group move?

It has three subgroups with four elements, $\lbrace \pm1, \pm i \rbrace$, $\lbrace \pm1, \pm j \rbrace$ and $\lbrace \pm1, \pm k \rbrace$, and each has two cosets. So there are six cosets, and the group permutes them by multiplication from the left. That looks promising.

:::write guess line
Try it with $-1$. What does it do with the six cosets? And how many different permutations of the six cosets do you get from the eight elements?
:::

## Minus one is everywhere

The coset $g\lbrace \pm1, \pm i \rbrace$ contains with every element also its negative. So $-1$ carries each of the six cosets to itself. Then $i$ and $-i$ do the same thing, and so do $j$ and $-j$, and $k$ and $-k$. That leaves at most four permutations, those of $1$, $i$, $j$ and $k$. And these four are different: $1$ leaves all six cosets alone, while each of $i, j, k$ leaves only the two cosets of its own subgroup alone and exchanges the two cosets of each other subgroup. The six cosets show [a smaller group, in which $-1$ counts as $1$](/read/dev.grp.actions.coset-spaces.kernel-is-the-core).

:::atom grp.zoo.q8-multiplication | The rules
The eight elements $\pm1, \pm i, \pm j, \pm k$ form a group. The element $-1$ commutes with all others. Write $i, j, k$ round a circle in this order. The product of two different ones, taken in the order of the circle, is the third, and taken against it, minus the third. The square of each of them is $-1$.
:::

:::note
*Where do they come from?* That these rules fit together, so that $(xy)z = x(yz)$ always holds, needs a reason. One way is to give eight matrices that are multiplied like this:
$$\begin{aligned} i &\to \begin{pmatrix} \mathrm i & 0 \\ 0 & -\mathrm i \end{pmatrix}, \quad j \to \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \\ k &\to \begin{pmatrix} 0 & \mathrm i \\ \mathrm i & 0 \end{pmatrix} . \end{aligned}$$
Here the upright $\mathrm i$ is the complex number. Products of matrices always satisfy the rule. Do all these rules follow from fewer? [One line of William Hamilton's is enough](/read/dev.grp.obey.hamilton.lost-minus-one).
:::

Can other cosets help? For this one must know the subgroups. Let $H$ be a subgroup that contains something other than $1$. If it contains one of $\pm i, \pm j, \pm k$, it contains the square of this element, and that is $-1$. Otherwise it contains only $-1$ and $1$. So in every case $-1$ lies in $H$.

:::atom grp.zoo.q8-subgroup-lattice | The subgroups of the quaternion group
The quaternion group has exactly six subgroups: $\lbrace 1 \rbrace$, $\lbrace \pm1 \rbrace$, three with four elements, $\lbrace \pm1, \pm i \rbrace$, $\lbrace \pm1, \pm j \rbrace$, $\lbrace \pm1, \pm k \rbrace$, and the whole group. The element $-1$ is the only one of order two. It lies in every subgroup except $\lbrace 1 \rbrace$.
:::

That is very different from the group of the square, although the two agree in much.

:::atom grp.zoo.q8-versus-d4 | One count tells them apart
The quaternion group and the group of the square both have eight elements, and both have classes of conjugate elements of the sizes $1, 1, 2, 2, 2$. But the quaternion group has one element of order two and the group of the square has five. So they are not isomorphic.
:::

::drills the-rules

## At least eight points

Suppose the quaternion group permutes some points, and every element except $1$ really moves something. Six points were not enough in our attempt. Would another choice of six or seven points work?

*Follow the element that is hardest to see.* The element $-1$ must move some point $x$. Let $H$ be the subgroup of all elements that leave $x$ alone. It does not contain $-1$. But every subgroup except $\lbrace 1 \rbrace$ contains $-1$. So $H = \lbrace 1 \rbrace$.

:::pause
How many points does the group make of $x$?
+++
[As many as there are cosets of $H$](/read/dev.grp.actions.orbit-map.fibres-are-cosets), so $8 : 1 = 8$. No two of the eight elements carry $x$ to the same point.
:::

:::atom grp.zoo.q8-minimal-permutation-degree | Eight points are needed, and enough
If the quaternion group acts on a set and only $1$ leaves every point alone, then some point is carried to eight different points. So the set has at least eight points. And eight are enough: the group acts on its own eight elements by multiplication from the left.
:::

So we know what this group moves, when it moves as little as possible: a copy of itself. The multiplication by $i$ [runs round in two rings of four][^rings], and so does the one by $j$, in two other rings.

[^rings]: ![rings]
  Multiplication by $i$ from the left runs round both rings. Multiplication by $j$ goes from one ring to the other and back.

::live grp-portrait/follow-minus-one

::drills count-the-points

## Four perpendicular directions

Now we ask for a body in space. A motion of the plane or of space is here any map that keeps all distances, so reflections are allowed. Is there a figure whose motions form the quaternion group?

The same idea helps again. Now $-1$ must move a *vector*.

First the group has a fixed point. Take any point $p$ and its eight images $gp$, one for each $g$ in the group. Some of them may be the same point. Then it counts as often as it occurs. Each motion of the group only permutes the eight images, so it leaves their centre of gravity alone. We take this centre as the origin. [Then all eight motions are linear maps](/read/dev.geo.motions.isometry.seven-trees), and they keep lengths and the product $\langle v, w \rangle$.

The motion $-1$ is not the identity, so there is a vector $u$ with $(-1)u \ne u$. Be careful: we do not know yet that the motion called $-1$ turns every vector into its negative. This is only its name. Let $v = u - (-1)u$. If we apply the motion $-1$ to $v$, we get $(-1)u - u$, which is $-v$. So there *is* a vector $v \ne 0$ that is reversed.

[Where do $i$, $j$ and $k$ carry $v$?][^angles] The motion $i$ keeps the product of two vectors. So
$$\langle v, iv \rangle = \langle iv, i^2v \rangle = \langle iv, -v \rangle = -\langle v, iv \rangle .$$

A number that is equal to its negative is $0$. So $iv$ stands at a right angle to $v$. In the same way $jv$ and $kv$ do.

[^angles]: ![angles]
  Only three of the four directions fit into space. The vectors $v$, $iv$, $jv$ are at right angles, and $kv$ would have to be at a right angle to all three.

And how do $iv$ and $jv$ stand to each other? Apply $i$ to both:
$$\langle iv, jv \rangle = \langle i^2v, ijv \rangle = -\langle v, kv \rangle = 0 .$$

:::pause
Two pairs are left, $iv$ with $kv$, and $jv$ with $kv$. Do them.
+++
Apply $i$ to the first pair: $\langle iv, kv \rangle = \langle i^2v, ikv \rangle = \langle -v, -jv \rangle = 0$. Apply $j$ to the second: $\langle jv, kv \rangle = \langle j^2v, jkv \rangle = -\langle v, iv \rangle = 0$.
:::

So $v, iv, jv, kv$ are four vectors, all of the same length and any two at a right angle. They are linearly independent, for if $\alpha v + \beta iv + \gamma jv + \delta kv = 0$, the product with $v$ gives $\alpha\langle v, v \rangle = 0$, and the others follow in the same way. In space there is no room for them.

:::atom grp.portrait.quaternion-four-dimensions | Four dimensions are needed
No group of motions of the line, the plane or the space is isomorphic to the quaternion group, even if reflections are allowed. In four dimensions there is such a group. Its eight elements carry the vector $e_1$ to the eight vectors $\pm e_1, \pm e_2, \pm e_3, \pm e_4$.
:::

The second half we get as a present, since the proof tells us what to do. In four dimensions call the four unit vectors $1, i, j, k$, and multiply from the left. So $i$ carries $e_1$ to $e_2$, $e_2$ to $-e_1$, $e_3$ to $e_4$ and $e_4$ to $-e_3$, and $j$ carries $e_1$ to $e_3$, $e_3$ to $-e_1$, $e_2$ to $-e_4$ and $e_4$ to $e_2$. These maps keep all lengths, because they only exchange coordinates and change signs.

:::recall guess
$-1$ does nothing on the six cosets. If it moves a point, this point is carried to eight different points. If it moves a vector, there is also a vector that it reverses, and from this one we get four perpendicular directions.
:::

::drills right-angles

## What we have shown, and what not

The eight points $\pm e_1, \dots, \pm e_4$ in four dimensions are carried to one another by the quaternion group. But this figure has many more motions. One may permute the four axes and turn round each of them, which gives $24 \cdot 16 = 384$ motions. There are no others. For a motion of the figure keeps its centre of gravity, the origin, so it is linear. It carries $e_1, \dots, e_4$ to four of the eight points, any two of them perpendicular, so to one point on each axis.

So we have a group of motions that is a copy of the quaternion group. It is not yet a figure that has *only* these eight motions. In the plane and in space there is none, because there is not even a group of motions of this kind.

:::pause
And in four dimensions? Let $P$ be the figure of the eight points $\pm e_1, \dots, \pm e_4$. Add a second set of eight points, farther away from the origin, so that only the eight motions are left.
+++
Let $M$ be the group of the $384$ motions of $P$. Each of them permutes the four coordinates and then keeps or changes the sign of each one. Take the point $x = (1, 2, 3, 4)$. It is farther from the origin than the points of $P$. Its coordinates are positive and all different, so a motion in $M$ that leaves $x$ alone can change no sign and exchange no coordinates. It is the identity. Add the eight points $gx$, where $g$ runs through the quaternion group. The eight motions of this group keep the new figure, because they keep $P$ and permute the points $gx$.

Now let $f$ be a motion of the new figure. It keeps the centre of gravity, which is the origin, so it keeps the distances from it. So it carries $P$ to $P$ and lies in $M$. And it carries $x$ to some $gx$. Then $g^{-1}f$ lies in $M$ and leaves $x$ alone, so it is the identity, and $f = g$. *So there is a figure with sixteen points that has only these eight motions.*
:::

There is a second way to say what goes wrong in space. The turns of space by half a turn about three axes at right angles are multiplied almost like $i, j, k$: the product of two of them is the third. But each of them, done twice, is the identity. If one lets $i$ and $-i$ stand for the same half turn, everything fits. [This holds for all quaternions](/atom/geo.quaternions.rotation) $t + xi + yj + zk$ with real numbers for which $t^2 + x^2 + y^2 + z^2 = 1$: each gives a turn of space, and $q$ and $-q$ give the same one.

:::write whole-proof proof | No room in space, from memory
Let $G$ be a group of linear maps of $\mathbb R^m$ that keep the product $\langle v, w \rangle$, and let $G$ be isomorphic to the quaternion group. Show that $m \ge 4$.
+++ hint
Begin with the element that is called $-1$. Find a vector that it reverses.
+++ hint
Apply $i$ to both vectors in $\langle v, iv \rangle$.
+++
Let $z$ be the element of $G$ that corresponds to $-1$, and let $a, b, c$ correspond to $i, j, k$. As $z$ is not the identity, there is $u$ with $zu \ne u$. Put $v = u - zu$. Since $z^2$ is the identity, $zv = zu - u = -v$, and $v \ne 0$.

For each $w$ of $a, b, c$ we have $w^2 = z$. So $\langle v, wv \rangle = \langle wv, w^2v \rangle = \langle wv, -v \rangle = -\langle v, wv \rangle$, and $\langle v, wv \rangle = 0$.

Next $\langle av, bv \rangle = \langle a^2v, abv \rangle = -\langle v, cv \rangle = 0$. From $ik = -j$, that is $ac = zb$, and since $z$ commutes with $b$, we get $\langle av, cv \rangle = \langle a^2v, zbv \rangle = \langle -v, -bv \rangle = 0$. From $jk = i$ we get $\langle bv, cv \rangle = \langle b^2v, av \rangle = -\langle v, av \rangle = 0$.

So $v, av, bv, cv$ are four vectors different from $0$, and any two are perpendicular. If a linear combination of them is $0$, the product with each of them shows that its coefficient is $0$. So they are linearly independent, and $m \ge 4$.
:::

## What to take with you

- To find where a finite group with more than one element can act, try to follow an element other than $e$ that lies in as many subgroups as possible. If it moves a point, the stabiliser of this point is none of these subgroups. For the quaternion group and $-1$ only $\lbrace 1 \rbrace$ is left.
- Every orbit looks like the cosets of a subgroup $H$ of $G$. If $N$ is a normal subgroup of the whole group $G$ and lies in $H$, then $N$ leaves every point of this orbit alone.
- In a real space with an inner product, if $w$ is a linear map that keeps lengths, and $w^2v = -v$, then $wv$ is perpendicular to $v$.
- A name such as $-1$ says nothing about what the element does. That must be proved.

## Problems

:::write combing proof | Combing a sphere
A *field of directions* on the unit sphere of $\mathbb R^m$ gives at each point $v$ of the sphere a vector $f(v)$ of length one that is perpendicular to $v$ and depends continuously on $v$.

(a) Show that on the unit sphere of $\mathbb R^4$ there are three fields of directions that are perpendicular to one another at every point.

(b) A field is called linear if $f$ is the restriction of a linear map $A$ of $\mathbb R^m$. For which $m$ is there a linear field of directions on the unit sphere of $\mathbb R^m$?
+++ hint
For (b): if $\langle v, Av \rangle = 0$ for all $v$, look at $\langle v + w, A(v + w) \rangle$.
+++ hint
What is the determinant of the transposed matrix, and what is the determinant of $-A$?
+++
(a) Take $v \mapsto iv$, $v \mapsto jv$, $v \mapsto kv$, where $i, j, k$ are the linear maps of $\mathbb R^4$ described above. They keep lengths, so $iv$, $jv$, $kv$ have length one. The map $-1$ now really carries every $v$ to $-v$, because $i^2$ does this on all four unit vectors. So the calculation of the reading holds for *every* $v$, and $v, iv, jv, kv$ are perpendicular to one another.

(b) For every even $m$ there is one: join the coordinates in pairs and carry $(x_1, x_2, x_3, x_4, \dots)$ to $(-x_2, x_1, -x_4, x_3, \dots)$. This keeps the length, and the product with $x$ is $0$.

For odd $m$ there is none. Let $A$ be the matrix. From $\langle v, Av \rangle = 0$ for all $v$ of length one, and so for all $v$, we get $0 = \langle v + w, A(v + w) \rangle = \langle v, Aw \rangle + \langle w, Av \rangle$ for all $v$ and $w$. So the transposed matrix is $-A$. Hence $\det A = \det(-A) = (-1)^m\det A = -\det A$, and $\det A = 0$. So there is a $v$ of length one with $Av = 0$, and this is no vector of length one.

For odd $m \ge 3$ there is not even a field that is only continuous, linear or not. The vectors of length one in $\mathbb R^m$ form a sphere of the even dimension $m - 1$, and this is what the [hairy ball theorem](/atom/top.degree.hairy-ball) says about it.
:::

::problem x.grp.portrait.four-at-a-time
