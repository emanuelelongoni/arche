---
id: dev.grp.reflections.crystal.five-arrows
title: Which rotations can a lattice have?
status: draft
commission: the reading "which-rotations-can-lattice-have" of the inquiry "rotations" in docs/proposals/levels
mathematics: dev.grp.reflections.crystal.five-arrows/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Draw points on a large sheet, as many as you like and without end, with two properties. First: if one pushes the sheet, without turning it, from one point to another, the pattern falls on itself. Second: a fifth of a full turn about one of the points carries the pattern to itself.

Many have tried, with patience and good rulers. Begin with the point of the second property and look for the other point that is nearest to it. Draw the arrow to it. By the second property this arrow comes [five times][^five].

[^five]: ![five]
  Five arrows from one point, and the sum of two that are not neighbours.

Now add two of the five arrows that are not neighbours.

:::write guess line
How long is the sum? What does this mean for the pattern?
:::

## Too short

Pushes can be done one after the other. So if one can push the pattern by an arrow $v$ and by an arrow $w$, one can push it by $v + w$. The sum of the two arrows leads from our point to a point of the pattern again.

Let the arrows have the length $1$. Two that are not neighbours have an angle of $144°$ between them. Their sum has the length $2\cos 72° \approx 0.62$. *But we began with the nearest point.* So in a pattern with these two properties no point can be the nearest one.

What kind of pattern is meant exactly? In the first property all arrows between points are pushes, and we want a nearest point. This is so for a *lattice*: one takes two arrows $a$ and $b$ that do not lie on one line, and all points $ma + nb$ with whole numbers $m$ and $n$. The numbers $m$ and $n$ are found from the point by an inverse matrix. So for the points in a disc they stay between fixed bounds, and *in each disc there are only finitely many points*. So one of them is nearest to $0$.

:::pause
Take all sums of the five arrows, each as often as you like, also backwards. This set has both properties. Why is it no counterexample?
+++
It is no lattice, because there is no nearest point. With the arrows one gets a sum of about $0.62$ times the length, in five directions. With these five one gets sums that are shorter again by the same factor, and so on. The points lie arbitrarily close together. One cannot draw them.
:::

:::atom grp.reflections.crystal | The rotations of a lattice
Let a rotation of the plane about $0$ carry a lattice to itself. Then its order is $1$, $2$, $3$, $4$ or $6$.
:::

Why only about $0$? A lattice also has turns about other points, for example the half turn about the middle of a cell. Let $f(x) = Ax + c$ be a turn that carries the lattice to itself, where $A$ is the turn by the same angle about $0$. For a point $v$ of the lattice $Av = f(v) - f(0)$ is a difference of two of its points. So $A$ carries the lattice into itself, and in the same way so does $A^{-1}$. And $A$ has the same order as $f$. So it is enough to look at turns about $0$.

:::write arrows-proof proof | Seven and more
Let $v$ be a shortest arrow of the lattice, not $0$, and let $\varrho$ be a rotation about $0$ that carries the lattice to itself.

(a) Why is the order of $\varrho$ finite?

(b) Let the order be $m \ge 7$. Find an arrow of the lattice that is shorter than $v$ and not $0$.
+++ hint
For (a): how many points of a lattice lie on the circle through the tip of $v$?
+++ hint
For (b): among the powers of $\varrho$ there is the turn by $\frac{360°}m$. Subtract two neighbours.
+++
(a) On the circle about $0$ through the tip of $v$ there are only finitely many points of the lattice. The images of $v$ under $\varrho, \varrho^2, \varrho^3, \dots$ all lie there. So two of them are equal, $\varrho^kv = \varrho^lv$ with $k < l$. Then $\varrho^{l-k}$ leaves $v$ alone. As $v \ne 0$, it fixes two different points of the plane, $0$ and the tip of $v$. So it is the identity.

(b) The powers of $\varrho$ are $m$ different turns whose $m$-th power is the identity. So they are all the turns by multiples of $\frac{360°}m$. Let $\sigma$ be the turn by the smallest positive angle, $\frac{360°}m$. Then $\sigma v - v$ is an arrow of the lattice. The tips of $v$ and $\sigma v$ have the distance $2|v|\sin\frac{180°}m$. For $m \ge 7$ this is less than $2|v|\sin 30° = |v|$, and it is not $0$. This cannot be.
:::

::live grp-centres/arrows

::drills arrows

## Only whole numbers

There is a second proof, without a single picture. Write a rotation about $0$ that carries the lattice to itself [as a matrix](/read/dev.lin.bases.matrix.two-tables) in the basis $a, b$ of the lattice.

:::pause
Which entries can this matrix have?
+++
Only whole numbers. The rotation carries $a$ to a point of the lattice, so to $ma + nb$ with whole $m, n$. These are the entries of the first column. The same holds for $b$.
:::

For a turn by $60°$ with the triangular lattice, $a = (1, 0)$ and $b = \bigl(\frac12, \frac{\sqrt3}2\bigr)$, one gets
$$\begin{pmatrix} 0 & -1 \\ 1 & 1 \end{pmatrix}, \qquad\text{and in the usual basis}\qquad \begin{pmatrix} \frac12 & -\frac{\sqrt3}2 \\ \frac{\sqrt3}2 & \frac12 \end{pmatrix} .$$
The entries are quite different. But the sum on the diagonal, *the trace*, is $1$ both times. It [does not depend on the basis][^trace].

[^trace]: The matrices of a map in two bases are $M$ and $SMS^{-1}$, and the trace of $XY$ is that of $YX$. So the trace of $SMS^{-1}$ is that of $S^{-1}SM = M$.

:::write trace-proof proof | Few cosines
Finish the proof. Let a turn about $0$ by the angle $t$ carry a lattice of the plane to itself. Which values can $\cos t$ have, and which orders follow?
+++
In the usual basis the trace is $2\cos t$. In a basis of the lattice it is a whole number. So $2\cos t$ is a whole number between $-2$ and $2$. The five values $-2, -1, 0, 1, 2$ give $\cos t = -1, -\frac12, 0, \frac12, 1$. Up to full turns $t$ is $180°$, $\pm120°$, $\pm90°$, $\pm60°$ and $0°$. The orders are $2$, $3$, $4$, $6$ and $1$.
:::

The proof is shorter than the first one, and it goes further. *In space* every rotation about $0$ has an axis, and in a suitable basis it is a turn by $t$ beside a $1$. So the trace is $1 + 2\cos t$. If the rotation carries a lattice of space to itself, this is a whole number again, so it is $-1$, $0$, $1$, $2$ or $3$. For $\cos t$ the same five values remain.

:::atom grp.linear.crystallographic-restriction | The same in space
Let a rotation of the plane or of space carry a lattice to itself. Then its order is $1$, $2$, $3$, $4$ or $6$.
:::

::drills traces

## What each proof sees

The first proof sees *where it fails*. It shows the shorter arrow. The second one sees only that a number is not whole. But it needs no nearest point and no angles between arrows, only integers.

Do the two proofs still work in dimension four?

:::pause no
A turn of the space with four dimensions can turn two planes at the same time that are perpendicular to each other, by the angles $s$ and $t$. Suppose that it carries a lattice of this space to itself. "Then $2\cos s$ and $2\cos t$ must be whole numbers, so five is impossible there, too." Is this right?
+++
No. The trace of this turn tells us only that the *sum* $2\cos s + 2\cos t$ is whole. For $s = 72°$ and $t = 144°$ the two terms are about $0.62$ and $-1.62$. Neither is whole, but the sum is exactly $-1$. For take five arrows of length $1$ in the plane, each turned by $72°$ from the one before. The turn does not change their sum, so the sum is $0$. Their parts along the first arrow give $1 + 2\cos 72° + 2\cos 144° = 0$. So this trace does not forbid a rotation of order five.

The first proof has a gap as well. The sum of two arrows was short because the angle between them was $144°$. In four dimensions the five images of an arrow need not lie in one plane, and other angles are possible. If the angle is $120°$, the sum is as long as the arrows, and if it is $90°$, it is longer.
:::

That a proof fails does not yet say that there is such a lattice. You will find out in the last problem.

There is a third way, and it speaks about all dimensions at once. Take the whole-number matrix and keep only [the remainders of its entries modulo $3$](/read/dev.grp.linear.count.coin-tosses). One could think that much is lost.

:::atom grp.linear.finite-subgroups-of-integer-matrices | Remainders modulo three are enough
Let $G$ be a finite subgroup of $GL_n(\mathbb Z)$. That is, the elements of $G$ are $n$ by $n$ matrices with whole entries, they are multiplied as matrices, and the neutral element is the usual identity matrix. If two matrices in $G$ have the same remainders modulo $3$, they are equal. So the number of elements of $G$ divides the number of invertible $n$ by $n$ matrices over $\mathbb{F}_3$.
:::

For $n = 2$ this number is $(9 - 1)(9 - 3) = 48$. It is not divisible by $5$. So here is a third proof that no lattice in the plane has a fifth of a turn.

:::write modulo-three proof | Why nothing is lost
Let $g$ be a matrix with whole entries that has the remainders of the identity matrix, and let $g^q = 1$ for a prime number $q$. Show that $g = 1$. Do the case $q \ne 3$. If you like, go on to $q = 3$.
+++ hint
If $g \ne 1$, write $g = 1 + 3^kB$, with $k \ge 1$ as large as possible. Then not every entry of $B$ is divisible by $3$.
+++ hint
Multiply out $(1 + 3^kB)^q$. Which terms are divisible by $3^{k+1}$?
+++
Suppose that $g \ne 1$. Write $g = 1 + 3^kB$ with $k \ge 1$, where some entry of $B$ is not divisible by $3$. Multiply out:
$$1 = g^q = 1 + q\,3^kB + \tbinom q2\,3^{2k}B^2 + \dots + 3^{qk}B^q .$$
All terms after $q\,3^kB$ are divisible by $3^{2k}$, and so by $3^{k+1}$. So $q\,3^kB$ is, too, and $3$ divides all entries of $qB$. If $q \ne 3$, it divides all entries of $B$, a contradiction.

For $q = 3$ the equation is $0 = 3^{k+1}B + 3^{2k+1}B^2 + 3^{3k}B^3$. Since $k \ge 1$, the numbers $2k + 1$ and $3k$ are at least $k + 2$. So $3^{k+1}B$ is divisible by $3^{k+2}$, and again $3$ divides all entries of $B$.
:::

This gives the statement about $G$. First, different elements have different remainders. If $x$ and $y$ in $G$ have the same remainders, then $g = xy^{-1}$ has those of the identity. If $g$ were not $1$, some power of it would have a prime order and also the remainders of the identity. Second, taking remainders respects products. So the remainders of the elements of $G$ form a subgroup of the group of all invertible matrices over $\mathbb{F}_3$, with as many elements as $G$. By [Lagrange's theorem](/read/dev.grp.cosets.lagrange.equal-cosets) this number is a divisor.

::drills three

:::recall guess
The sum has about $0.62$ times the length of the arrows. So it leads to a point that is nearer than the nearest one. A pattern with the two properties has no nearest point, and in particular no lattice has them.
:::

## What to take with you

- A lattice has a shortest arrow. Now turn it in the plane. If the smaller angle between the arrow and its image lies strictly between $0°$ and $60°$, their difference is shorter and not zero. For a turn by a fifth one adds two images that are not neighbours.
- In a basis of the lattice a turn about $0$ that keeps the lattice is a matrix of whole numbers. The trace does not depend on the basis.
- Two proofs of the same sentence can see different things. The picture shows the reason, the trace reaches further.
- Where a proof stops, an example may begin. It may also not.

## Problems

:::write pyrite proof | The false dodecahedron
Pyrite, fool's gold, often forms crystals with twelve faces, each with five sides. They look like regular dodecahedra. Inside pyrite, iron and sulphur form a pattern that repeats like a lattice. Think of this pattern as going on without end, and let $L$ be the lattice of all pushes in space that carry it to itself. If a turn with the linear part $A$ carries the pattern to itself, then $A$ carries $L$ to itself, because first the turn backwards, then the push by $v$, then the turn is the push by $Av$.

(a) A regular dodecahedron has turns by a fifth. Why can such a pattern have none?

(b) Consider the solid of all points $x$ with $u \cdot x \le 1$ for each of the twelve arrows $u$, which are $(\pm2, \pm1, 0)$, $(0, \pm2, \pm1)$, $(\pm1, 0, \pm2)$. It has the form of a pyrite crystal, and its faces are perpendicular to these arrows. Show that a third of a full turn about $(1, 1, 1)$ and the half turns about the three axes carry these arrows to each other.

(c) In a regular dodecahedron the arrows of two neighbouring faces always have the same angle. Is this so for the solid in (b)? Take $(2, 1, 0)$, $(2, -1, 0)$ and $(0, 2, 1)$, and look at the points $\bigl(\frac12, 0, 0\bigr)$ and $\bigl(\frac3{10}, \frac25, \frac15\bigr)$.

(d) In 1982 Dan Shechtman saw pictures of an alloy in which sharp points were arranged with fivefold symmetry. Which theorem did his colleagues hold against him? What did one have to give up in the end, the theorem or something else?
+++ hint
For (c) compare the inner products. All the arrows have the same length. Two faces are neighbours if a point lies on both of them and on no other face.
+++
(a) Its linear part would be a rotation of order $5$ that carries the lattice $L$ to itself. No lattice in space allows this.

(b) The turn about $(1, 1, 1)$ carries $(x, y, z)$ to $(z, x, y)$. It carries $(\pm2, \pm1, 0)$ to $(0, \pm2, \pm1)$, these to $(\pm1, 0, \pm2)$, and these to $(\pm2, \pm1, 0)$. A half turn about an axis changes two of the three signs. All signs occur in the list, so it carries the list to itself.

(c) No. All arrows have the length $\sqrt5$. The inner products are $(2, 1, 0) \cdot (2, -1, 0) = 3$ and $(2, 1, 0) \cdot (0, 2, 1) = 2$. So the angles have the cosines $\frac35$ and $\frac25$. And both pairs are neighbours. At $\bigl(\frac12, 0, 0\bigr)$ the inner products with the first two arrows are $1$, and with all others they are smaller. At $\bigl(\frac3{10}, \frac25, \frac15\bigr)$ this is so for the first and the third arrow.

In the regular dodecahedron all neighbours have the same cosine $c$. One can calculate it. The arrows of length $1$ of the five neighbours of a face have the part $c$ along the arrow of this face, and their other parts, of length $\sqrt{1 - c^2}$, are turned by $72°$ from one to the next. Two consecutive ones are neighbours, too, so $c = c^2 + (1 - c^2)\cos 72°$. Since $c \ne 1$, one can divide by $1 - c$ and gets $c = (1 + c)\cos 72°$, so $c = \frac{\cos 72°}{1 - \cos 72°}$. With $\cos 72° = \frac{\sqrt5 - 1}4$ this is $\frac1{\sqrt5} \approx 0.45$. Pyrite comes close to it and misses it.

(d) The theorem was: a lattice in space has only rotations of the orders $1, 2, 3, 4, 6$. It stayed. One had to give up the belief that every solid with sharp points in such pictures repeats like a lattice. The inside of his alloy is in good order, but its pattern has no lattice of pushes in space. Today such solids are called quasicrystals, and Shechtman received the Nobel Prize in 2011.
:::

::problem x.grp.centres.order-five
