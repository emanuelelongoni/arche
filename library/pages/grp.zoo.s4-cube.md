---
id: grp.zoo.s4-cube
status: draft
reading:
  - id: dev.grp.zoo.s4-cube.painted-faces
    says: What one sees if one watches only the three axes of the cube.
says: 'The rotations of a cube are the permutations of its four long diagonals: each of the $24$ permutations is made by exactly one rotation.'
needs: 'A *rotation of the cube* is a rotation of space about its middle that carries the cube to itself. A *long diagonal* joins two opposite corners. There are four. $S_4$ is the group of all permutations of four things.'
techniques:
  - atom: tech.compute-order-by-orbit-and-stabiliser
    name: Count by orbit and stabiliser
    says: A face can go to six places, and four rotations keep it. So there are $24$ rotations.
  - atom: tech.compare-sizes-to-force-equality
    name: Compare sizes
    says: Two sets of $24$ elements and a map that reaches everything. So the map takes no value twice.
neighbours:
  same:
    items:
      - atom: grp.zoo.pair-diagonals-and-pairings
        name: Diagonals and pairs of diagonals
        says: The table of the five kinds of rotations beside the five kinds of permutations. With it one can translate in both directions.
  stronger:
    items:
      - atom: grp.linear.rotation-groups-of-the-solids
        name: All regular solids
        says: The tetrahedron gives the even permutations of four corners, the icosahedron the even permutations of five triples of axes. The octahedron has the rotations of the cube.
      - atom: grp.linear.symmetry-groups-of-the-solids
        name: With reflections
        says: The cube has $48$ symmetries. The map $x \mapsto -x$ keeps all four diagonals, so now each permutation comes from two symmetries.
  weaker:
    items:
      - atom: grp.zoo.a4-tetrahedron
        name: The tetrahedron inside
        says: Take four corners of the cube of which no two lie on one edge. The rotations that keep these four are twelve, and they make the even permutations of the diagonals.
  elsewhere:
    items:
      - atom: grp.zoo.gl2-f3-acts-on-four-lines
        name: Four lines and nine points
        how: again all permutations of four lines
        says: The invertible matrices over the field with three elements permute four lines through zero in all ways. But each permutation comes from two matrices.
      - atom: grp.zoo.s4-quotient-by-v4
        name: From four things to three
        how: through the three axes of the cube
        says: The three axes through the middles of faces belong to the three ways to split four things into pairs. So $S_4$ maps onto $S_3$.
  confused:
    items:
      - atom: grp.linear.false-cube-rotations-faithful-on-face-pairs
        name: The three pairs of faces
        says: On them the rotations act, too, but four rotations leave every pair in its place.
      - name: The eight corners
        says: Every rotation is known from the corners, but not every permutation of the corners is a rotation. Of the $40320$ only $24$ are.
  next:
    items:
      - atom: grp.zoo.s4-subgroups
        name: What sits inside
        says: All thirty subgroups, each as the rotations that keep some mark on the cube.
      - atom: grp.actions.cube-colourings
        name: Painting a cube
        says: The table of the rotations tells how many really different cubes one can paint with a given number of colours.
---

## A solid that knows all arrangements

Four people sit round a table, and each morning they want to sit in a new order. They have a cube. On each long diagonal they have written one name, at both ends. Four corners of the cube are at the top. Every diagonal has exactly one end there. So one reads an order of the four names, going round the top.

:::write guess line
How many orders can appear, if one starts to read at the front corner? And if you want a certain order, in how many ways can you put the cube down to get it?
:::

*Every order of the four names appears, and each in exactly one position of the cube.*

::live grp-solids/cube

| rotation | how many | what it does to the diagonals |
| --- | --- | --- |
| none | $1$ | nothing |
| by $90°$ about an axis through two faces | $6$ | sends all four round |
| by $180°$ about an axis through two faces | $3$ | exchanges them in two pairs |
| by $120°$ about a long diagonal | $8$ | keeps one and sends three round |
| by $180°$ about an axis through the middles of two edges | $6$ | exchanges two and keeps two |

:::pause
Does a rotation that keeps a diagonal leave its two ends where they are?
+++
Not always. The half turn about an axis through the middles of two edges keeps two diagonals, and it turns both of them end for end.
:::

## The move it allows

*Replace a rotation of the cube by a permutation of four things, calculate there, and go back.* Two rotations one after another are hard to imagine. Two permutations one after another are quickly calculated.

For example, turn the cube by $90°$ about the upright axis and then by $90°$ about the axis from left to right. What is the result? Both make cycles of four. A product of two odd permutations is even. So the result is no turn by $90°$ and no half turn about an axis through edges. With the numbers of the diagonals $\pm(1,1,1)$, $\pm(-1,1,1)$, $\pm(1,-1,1)$, $\pm(1,1,-1)$ the first turn is $(1\,2\,4\,3)$ and the second $(1\,3\,2\,4)$. Their product is $(1\,3\,2\,4)(1\,2\,4\,3) = (1\,4\,2)$, a cycle of three. The result is a turn by $120°$ about a long diagonal.

It also works in the other direction. Questions about $S_4$ become visible. Why are there three subgroups with eight elements? Because the cube has three axes through faces, and eight rotations keep each.

::drills translate

## Why it is true

There are $24$ rotations, for a face can go to $6$ places, and $4$ rotations keep it. There are also $4! = 24$ permutations of the diagonals. So it suffices to show one of two things: that every permutation occurs, or that no two rotations make the same. *Then the other follows by counting.*

One way is to show that [nothing hides][^hides]. Here is the other one. It names a rotation for each exchange of two diagonals.

[^hides]: A rotation that keeps all four diagonals is the identity. This is shown in [What does one lose by watching only the axes of a cube?](/read/dev.grp.zoo.s4-cube.painted-faces)

:::write exchange proof | Every exchange is a half turn
The cube has the corners $(\pm1, \pm1, \pm1)$. Let $d$ and $d'$ be two different long diagonals.

(a) Show that one can choose ends $u$ of $d$ and $v$ of $d'$ that lie on one edge of the cube.

(b) Let $h$ be the half turn about the line through $0$ and $u + v$. Show that $h$ exchanges $d$ and $d'$ and keeps the other two diagonals.

(c) Finish the proof of the theorem.
+++ hint
For (b): a half turn about an axis reverses every vector that is perpendicular to the axis. Look at $u - v$, and at the inner products of $u + v$ with the other corners.
+++ hint
For (c): which permutations are products of exchanges?
+++
(a) Let $u$ be an end of $d$ and $v$ one of $d'$. They differ in one or two coordinates, because in three they would be opposite, and $d = d'$. If they differ in two, then $u$ and $-v$ differ in one. So one of $v$ and $-v$ is joined to $u$ by an edge.

(b) We have $u = \frac12(u + v) + \frac12(u - v)$. The vectors $u + v$ and $u - v$ are perpendicular, since $u \cdot u = v \cdot v$. So $h$ keeps the first part and reverses the second, and $hu = v$. In the same way $hv = u$. So $h$ exchanges $d$ and $d'$.

Suppose that $u$ and $v$ differ in the first coordinate. Then $u + v = (0, 2a, 2b)$ with $a, b = \pm1$. The corners of the other two diagonals are those with $(y, z) \ne \pm(a, b)$, that is $(y, z) = \pm(a, -b)$. Their inner product with $u + v$ is $\pm(2 - 2) = 0$. So $h$ reverses these diagonals, and it carries each of them to itself. For the other coordinates it is the same.

It remains to see that $h$ is a rotation of the cube. It sends corners to corners, as we have just seen for all eight.

(c) Every permutation is a product of exchanges. So every permutation of the four diagonals is made by a rotation. There are $24$ rotations and $24$ permutations, so each permutation is made by exactly one.
:::

## Why four diagonals

The rotations of the cube move many things: six faces, eight corners, twelve edges, three axes. Why just these four diagonals?

*Because there are few of them, and still they tell everything.* The $24$ rotations act faithfully on the corners, too. But there one sees only $24$ of $40320$ permutations, and one has to say which. With three things one could tell at most $6$ rotations apart. Four is the smallest number of things that suffices, and here all permutations occur.

:::pause no
The regular octahedron has eight faces and six corners. So its group must be a different one?
+++
No. The middles of the faces of a cube are the corners of an octahedron. Every rotation of the one is a rotation of the other. The four diagonals of the cube go through the middles of opposite faces of the octahedron.
:::

It does not work with a brick that has a square top and is higher than it is wide. It also has four long diagonals, but only $8$ rotations. So most arrangements of the diagonals do not occur.

::drills conditions

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write dice proof | How many dice are there?
The numbers $1$ to $6$ are written on the faces of a cube. Two dice are the same if a rotation carries one to the other.

(a) How many different dice are there?

(b) How many are there if opposite faces always have the sum $7$? What have they to do with each other?

(c) Somebody shows you only the faces with $1$, $2$ and $3$ of a die as in (b), all three at once. What must you look at to know which of the dice it is?
+++ hint
No rotation except the identity keeps all six numbers in their places. How large are the orbits?
+++
(a) There are $6! = 720$ ways to write the numbers. The rotations permute these ways, and only the identity leaves one of them as it is. So each orbit has $24$ ways, and there are $\frac{720}{24} = 30$ dice.

(b) The number $1$ has $6$ places, and then the place of $6$ is fixed. For $2$ there are $4$ places left and for $3$ two. This makes $48$ ways and $\frac{48}{24} = 2$ dice. A mirror carries a die with this rule to a die with this rule. It cannot be the same die: if a rotation undid the reflection, then a map with determinant $-1$ would keep all six faces, and only the identity does. So the two are mirror images of each other.

(c) The three faces with $1$, $2$, $3$ meet in a corner, because no two of them are opposite. Going round this corner from $1$ to $2$ to $3$, one goes clockwise or anticlockwise. This tells the two apart.
:::

:::write signs proof | Even and odd
A rotation of the cube permutes the four long diagonals, the six faces and the eight corners.

(a) Show: a rotation makes an odd permutation of the faces exactly if it makes an odd permutation of the diagonals.

(b) Show: every rotation makes an even permutation of the corners.

(c) Explain (a) and (b) without going through all kinds of rotations. You may use that there are only two homomorphisms from $S_4$ to $\lbrace 1, -1 \rbrace$.
+++ hint
For (c): what does it say about the sign of the permutation of the faces that a homomorphism is known once we know it on one exchange?
+++
(a) and (b) by kinds. The turn by $90°$ about an axis through faces sends all four diagonals round, which is odd. It keeps two faces and sends four round, which is odd. It sends the corners round in two cycles of four, which is even. The half turn about an axis through edges exchanges two diagonals, which is odd. It exchanges the six faces in three pairs, which is odd, and the eight corners in four pairs, which is even. The other rotations are squares or products of two squares: a turn by $180°$ about an axis through faces is the square of a turn by $90°$, and a turn by $120°$ is the square of its inverse. So they make even permutations of everything.

(c) The sign of the permutation of the faces is a homomorphism from the group of rotations, which is $S_4$, to $\lbrace 1, -1 \rbrace$. The same holds for the corners. There are only two such homomorphisms, the one that sends everything to $1$ and the sign of the permutation of the diagonals. They differ at the half turn about an axis through edges. This makes three exchanges of faces, so for the faces it is the second one. It makes four exchanges of corners, so for the corners it is the first one.
:::

::problem x.grp.zoo.symmetric-group-s4.15
