---
id: dev.grp.zoo.d4-automorphisms.corners-and-sides
title: Which symmetry does the group of the square have that the square lacks?
status: draft
commission: the reading "what-square-show" of the inquiry "small-specimens" in docs/proposals/levels
mathematics: dev.grp.zoo.d4-automorphisms.corners-and-sides/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A square has two mirrors that go through corners, and two that go through the middles of sides. Nobody would confuse them.

Now you get only the table of the eight motions of the square, with names that say nothing. You find the turns and the four reflections. Which two of the four are the reflections in the diagonals?

:::write guess line
With the triangle, the table gave back how the motions move the three corners, up to the names of the corners. Here the question is only which two reflections belong to the corners. What would you look for?
:::

## What the table says

Let $r$ be the turn by a quarter and $s$ the reflection in a diagonal. The eight motions are $e, r, r^2, r^3$ and $s, rs, r^2s, r^3s$, and $sr = r^{-1}s$.

The quarter turns $r$ and $r^3$ are the only elements of order four. So they can be found in the table. Then $r^2$ is found, the half turn. The other four elements of order two are the reflections.

Now carry the reflections to one another. We have $r s r^{-1} = r^2 s$ and $r(rs)r^{-1} = r^3s$. A quarter turn carries a mirror to the one at a right angle to it. So [the four reflections form two pairs][^pairs]:
$$\lbrace s,\ r^2s \rbrace \qquad\text{and}\qquad \lbrace rs,\ r^3s \rbrace .$$

[^pairs]: ![pairs]
  The two pairs of mirrors. Each motion of the square carries a pair to itself.

No motion of the square carries a mirror of one pair to a mirror of the other. So the table shows clearly that there are *two kinds* of mirrors, and which ones belong together.

:::atom grp.zoo.d4-elements-and-classes | The eight motions, sorted
In the group $D_4$ of the square there are one element of order one, five of order two and two of order four. The classes of conjugate elements are
$$\lbrace e \rbrace, \quad \lbrace r^2 \rbrace, \quad \lbrace r, r^3 \rbrace, \quad \lbrace s, r^2s \rbrace, \quad \lbrace rs, r^3s \rbrace .$$
Only $e$ and the half turn $r^2$ commute with every element.
:::

It remains to say which pair belongs to the diagonals. With the triangle we asked what the reflection leaves alone. But the table knows no corners. We must find a difference between the two pairs that can be said with products. Try it for a while.

:::pause
Does this help: the product of the two reflections of a pair, or the product of a reflection of one pair with one of the other?
+++
No. $s \cdot r^2s = r^2$ and $rs \cdot r^3s = r^{-2} = r^2$, so the product within a pair is the half turn both times. And $rs \cdot s = r$ and $s \cdot rs = r^{-1}$. These tests give the same results for both pairs. In general $(r^is)(r^js) = r^{i-j}$. For two different mirrors of one pair this is the half turn, and for mirrors of different pairs it is a quarter turn in one direction or the other.
:::

::drills sort-them

## An exchange that is allowed

If every attempt fails, there may be a reason. Perhaps the two pairs can be exchanged so that the table stays true. Then there is no difference that can be said with products, and one need not look for it any longer.

So we look for a renaming of the eight elements with $s \mapsto rs$ that respects all products. And there is one. We only have to leave the square.

Turn the whole plane by an *eighth* about the centre of the square, in the direction of $r$. Let $t$ be this turn, so $t^2 = r$. It is no motion of the square: each corner comes to lie behind the middle of a side, a little farther out. But look at what happens to the *motions*. If $g$ is a motion of the square, take $tgt^{-1}$: turn back by an eighth, do $g$, and turn forward again.

- The quarter turn remains what it is, $trt^{-1} = r$, since all turns about the centre commute.
- The reflection in a diagonal becomes [the reflection in the turned diagonal][^eighth]. And this is a line through the middles of two opposite sides. One can also calculate it: $s$ reverses the turn $t$, so $st^{-1} = ts$ and $tst^{-1} = t^2s = rs$.

[^eighth]: ![eighth]
  The square before and after an eighth of a turn. The square does not come back to its place, but its four mirrors come to its four mirrors.

So $t$ does not carry the square to itself, but it carries *the group of the square* to itself. The map $g \mapsto tgt^{-1}$ is an automorphism. It exchanges the reflections in the diagonals with the reflections in the lines through the middles of opposite sides.

So the answer to our question is: nobody can say it. The two pairs are different, but the table does not know which is which.

::live grp-portrait/octagon

:::recall guess
Whatever you looked for, if it can be said with products, the eighth of a turn carries it from one pair to the other.
:::

::drills eighth

## All of them

How many automorphisms are there? An automorphism is known if we know where $r$ and $s$ go, because the two generate the group. The element $r$ has the order four, so it goes to $r$ or $r^3$. The element $s$ has the order two, and it cannot go to the half turn, because this is the square of the image of $r$. So it goes to one of the four reflections. There are at most $2 \cdot 4 = 8$ automorphisms.

And how many do we have? Every motion of the regular *octagon* gives one. The four corners of the square are every second corner of the octagon. Number the corners of the octagon $0, 1, \dots, 7$, so that the square has the even ones. The octagon has the $16$ motions $x \mapsto \pm x + k$, counted modulo $8$, and the eight with even $k$ carry the square to itself. So the group of the square is one half of the group of the octagon, and [such a half is carried to itself by all conjugations](/read/dev.grp.cosets.index-two.one-other-coset). So each of the $16$ motions $h$ gives an automorphism $g \mapsto hgh^{-1}$ of the group of the square.

Do different motions of the octagon give different automorphisms? Not always. The half turn commutes with everything, so $h$ and $hr^2$ give the same. If $h$ gives the identity, $h$ commutes with $r$, so it is not a reflection. And it commutes with $s$, so as a turn it is its own inverse. So it is $e$ or the half turn. Now write $c_h$ for the map $g \mapsto hgh^{-1}$. Then $c_{hk}(g) = h(kgk^{-1})h^{-1}$, so $c_{hk} = c_hc_k$, and $h \mapsto c_h$ is a homomorphism. So [exactly two motions give the same automorphism](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel), and we have $16 : 2 = 8$.

These are all. The eight motions of the square give four of them. The other motions of the octagon are $t$ times a motion of the square, so the other four automorphisms exchange the two pairs.

:::atom grp.zoo.d4-automorphisms | The automorphisms of the group of the square
The group $D_4$ has exactly eight automorphisms. For each choice of an image of $r$ among $r, r^3$ and of an image of $s$ among the four reflections there is exactly one. The eight automorphisms form a group that is again isomorphic to $D_4$. Four of them are conjugations by elements of $D_4$. The other four exchange the two pairs of reflections.
:::

Why is the group of the automorphisms again a copy of $D_4$? It consists of the $16$ motions of the octagon, where a motion counts as equal to its product with the half turn. Let $T$ and $S$ be what becomes of $t$ and $s$ there. Then $T^4 = e$, since four eighths are a half turn, and $T^2 \ne e$, since $t^2 = r$ is neither $e$ nor the half turn. So $T$ has the order four. Also $S$ has the order two, and $STS = T^{-1}$. So $TS$ and $S$ are two different elements of order two, and their product is $T$. [Two such elements generate a copy of $D_4$](/read/dev.grp.zoo.dn-two-involutions.two-mirrors). It has eight elements, so it is the whole group.

::drills count-them

## The same number is not enough

For the triangle there were six motions and six automorphisms, and every automorphism was a conjugation. For the square there are eight motions and eight automorphisms. One would like to conclude the same.

:::atom grp.zoo.false-aut-isomorphic-to-g-means-all-inner | As many as elements, so all are conjugations?
"If the automorphisms of a group $G$ form a group isomorphic to $G$, then every automorphism is a conjugation by an element of $G$."

No. In the group of the square, $s \mapsto rs$, $r \mapsto r$ is an automorphism, and it is not a conjugation by an element of the group.
:::

The error lies in the half turn. The eight motions do not give eight conjugations, because $r^2$ commutes with everything and gives the same conjugation as $e$. So only four different ones are left, and there is room for four others.

:::pause
Let $G$ be a finite group with exactly as many automorphisms as elements. When is every automorphism a conjugation?
+++
Exactly when only $e$ commutes with all elements. If $z$ elements commute with all, then always $z$ elements give the same conjugation, so there are $|G| : z$ conjugations. These are all $|G|$ automorphisms exactly if $z = 1$. The group of the triangle is of this kind.
:::

## Two squares

Join the middles of the sides of a square. You get another square, smaller and turned by an eighth. The corners of the new one are the middles of the sides of the old one. Both have the same eight motions. [The diagonals of each are the lines through the middles of opposite sides of the other][^two].

[^two]: ![two]
  Two squares with the same group. The two mirrors through the corners of the one go through the middles of the sides of the other.

So the group of the square is just as much the group of the other square. It does not belong to one of them more than to the other. That is what the additional automorphism means.

The same thing happens in space. The middles of the faces of a cube are the corners of an octahedron, and both have the same motions. There the group knows a little more. It can tell the axes through the corners of the cube from the axes through the middles of its faces, because three is not four: [three faces meet at a corner of the cube](/read/dev.geo.motions.solids.three-pentagons), and four edges bound a face. But it does not say whether the cube or the octahedron was drawn.

:::write whole-proof proof | The eight automorphisms, from memory
Let $r$ and $s$ generate the group $D_4$ of the square, with $r$ of order four and $srs = r^{-1}$, $s^2 = e$. Show that there are at most eight automorphisms. Then give one that is not a conjugation, and prove both that it is an automorphism and that it is no conjugation.
+++ hint
Where can $r$ go? Where can $s$ go, if we know this?
+++ hint
You may use the plane.
+++
An automorphism is known from the images of $r$ and $s$. The image of $r$ has the order four, so it is $r$ or $r^3$. In both cases $r^2$ goes to $r^2$. The image of $s$ has the order two and is not $r^2$. So it is one of the four $r^ks$. This gives at most $2 \cdot 4$ automorphisms.

Let $t$ be the turn of the plane by an eighth about the centre of the square. If $g$ is a turn by a multiple of a quarter, then $tgt^{-1} = g$. If $g$ is the reflection in a line through the centre, then $tgt^{-1}$ is the reflection in the line turned by an eighth. From each of the four mirrors of the square to the next the angle is an eighth of a turn, so $t$ carries mirrors to mirrors. So $g \mapsto tgt^{-1}$ carries the group to itself. It respects products and is injective. So it is an automorphism.

It carries the reflection in a diagonal to a reflection in a line through the middles of two opposite sides. No motion $g$ of the square does this by conjugation. For $gsg^{-1}$ is the reflection in the image of the mirror of $s$ under $g$, and $g$ carries diagonals to diagonals.
:::

## What to take with you

- To show that a table cannot decide a question, find an automorphism that exchanges the two answers.
- An automorphism of a group may come from a motion that does not belong to the group.
- To count the automorphisms, bound them by the possible images of a few generators, and then produce as many.
- That two groups are isomorphic does not say that the map one has in mind is the isomorphism.

## Problems

:::write integers proof | Squared paper
The points of the plane with integer coordinates form a lattice, and the eight matrices with one entry $\pm1$ in each row and each column, and otherwise $0$, carry it to itself. They form the group of the square with the corners $(\pm1, \pm1)$. Let
$$r = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad s = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \qquad A = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix} .$$
Calculate $ArA^{-1}$ and $AsA^{-1}$. Then show that no matrix with integer entries and with the determinant $\pm1$ exchanges the two kinds of reflections in this way.
+++ hint
What is $A$ as a map of the plane?
+++ hint
Let $P$ have the property. Then $PrP^{-1}$ is $r$ or $r^{-1}$. In the first case calculate $Pr = rP$ entry by entry.
+++
$A$ is the turn by an eighth, followed by a stretching by $\sqrt2$. The stretching commutes with every matrix. So $ArA^{-1} = r$. And $As = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} A$. So $AsA^{-1} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, which is the reflection in a diagonal line, while $s$ is the reflection in an axis.

Now let $P$ have integer entries and determinant $\pm1$, and let $g \mapsto PgP^{-1}$ carry the group to itself. Then $PrP^{-1}$ has the order four, so it is $r$ or $r^{-1}$. In the second case replace $P$ by $sP$. This changes the automorphism only by the conjugation by $s$, which exchanges nothing between the two kinds, and now $PrP^{-1} = r$. From $Pr = rP$ it follows that $P = \begin{pmatrix} a & -b \\ b & a \end{pmatrix}$, with the determinant $a^2 + b^2 = 1$. As $a$ and $b$ are integers, one of them is $0$ and the other $\pm1$. So $P$ is a power of $r$. Then it belongs to the group, and conjugation by it carries each kind to itself.

So on squared paper the two kinds *can* be told apart. The matrix $A$ has the determinant $2$, and it does not carry the lattice onto itself. It brings $(x, y)$ to $(x - y, x + y)$, and these two numbers are both even or both odd. Every such pair $(u, v)$ is reached, from $\left(\frac{u+v}2, \frac{v-u}2\right)$. So the points that are reached are like the black squares of a chessboard, and the white ones are left out.
:::

::problem x.grp.zoo.dihedral-group-of-order-8.12
