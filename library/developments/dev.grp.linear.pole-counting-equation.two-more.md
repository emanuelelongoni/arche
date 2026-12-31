---
id: dev.grp.linear.pole-counting-equation.two-more
title: Which finite groups turn a sphere?
status: draft
commission: the reading "which-finite-groups-turn-sphere" of the inquiry "rotations" in docs/proposals/levels
mathematics: dev.grp.linear.pole-counting-equation.two-more/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Put a cube inside a glass ball, both with the same centre. Now turn the cube so that it covers its old place, but not by the turn that moves nothing. Exactly two points on the surface of the ball have not moved. Stick a pin into each of them, if there is none yet. Do this for every such turn.

[In the end there are $26$ pins][^pins]: six over the middles of the faces, eight over the corners, twelve over the middles of the edges. The cube has $24$ rotations. The pins are two more.

[^pins]: ![pins]
  The three kinds of pins on a cube. The faint ones are on the back.

Try a brick with three different edges. It has four rotations if one counts the one that moves nothing, and six pins. *Again two more.*

On this page the tip of a pyramid lies straight above the middle of its base, and prisms are upright. Bases and the five solids are regular if we do not say otherwise.

:::write guess line
Is this an accident? Try a pyramid over a square. And guess the number of pins for the football, which has $60$ rotations.
:::

## Two pins for every rotation

A rotation of space other than the identity [has an axis][^axis], and it leaves no other line through the centre in its place point by point. So it leaves exactly two points of the surface of the ball alone, one opposite the other. We call them its *poles*.

[^axis]: That every rotation has an axis needs a proof, also for the product of two rotations about axes through the same centre. See [What does an orthogonal map look like?](/read/dev.lin.spectral.orthogonal.two-turns)

Let $G$ be a finite group of rotations about the centre of the ball, with $N$ elements, and $N \ge 2$. The pins are the poles of all its elements other than $e$. Two pins are *of one kind* if an element of $G$ carries one to the other. So a kind is [an orbit](/read/dev.grp.actions.orbit-map.fibres-are-cosets).

:::pause
Why does an element of $G$ carry a pin to a pin?
+++
Let $h$ leave $p$ alone, with $h \ne e$. Then $ghg^{-1}$ leaves $gp$ alone, and it is not $e$ either.
:::

At one pin $p$ several rotations may meet. Together with $e$ they form the group $G_p$ of all elements that leave $p$ alone, [the stabiliser](/read/dev.grp.actions.orbit-map.fibres-are-cosets) of $p$. For the cube it has four elements at the middle of a face, three at a corner and two at the middle of an edge.

:::atom grp.linear.poles-of-a-finite-rotation-group | The poles of a finite group of rotations
There are finitely many poles, and $G$ permutes them. The stabiliser of a pole $p$ consists of all turns about the axis of $p$ by multiples of $\frac{360°}n$, for some $n \ge 2$.
:::

Let us count for the cube. $23$ rotations with two pins each make $46$. Now the other way round, pin by pin. At a face three rotations other than $e$ meet, at a corner two, at an edge one:
$$6 \cdot 3 + 8 \cdot 2 + 12 \cdot 1 = 46 .$$

::live grp-centres/poles

::drills pins

## The same count for every group

Let there be $k$ kinds of pins. At a pin of the kind number $i$ let the stabiliser have $n_i$ elements. Then there are $\frac N{n_i}$ pins of this kind, because [the size of an orbit](/read/dev.grp.actions.orbit-map.fibres-are-cosets) is the index of the stabiliser.

:::write count-pairs proof | Count twice
Count the pairs of an element $g \ne e$ of $G$ and a pin that $g$ leaves alone, once by elements and once by pins. Then show that there are $(k - 2)N + 2$ pins.
+++ hint
How many pins has an element? How many elements other than $e$ has a pin of the kind number $i$?
+++ hint
The pins are $\frac N{n_1} + \dots + \frac N{n_k}$ together. Find this sum in your equation.
+++
By elements: $N - 1$ elements with two pins each make $2(N - 1)$ pairs. By pins: a pin of the kind number $i$ belongs to $n_i - 1$ pairs, and there are $\frac N{n_i}$ such pins. So
$$2(N - 1) = \sum_{i=1}^k \frac N{n_i}(n_i - 1) = kN - \sum_{i=1}^k \frac N{n_i} .$$
The last sum is the number of pins. So there are $kN - 2(N - 1) = (k - 2)N + 2$ of them.
:::

If one divides the first equation by $N$, it looks like this.

:::atom grp.linear.pole-counting-equation | The equation of the poles
Let $G$ be a finite group of $N \ge 2$ rotations. Let there be $k$ kinds of poles, with stabilisers of the orders $n_1, \dots, n_k$. Then
$$\Bigl(1 - \frac1{n_1}\Bigr) + \dots + \Bigl(1 - \frac1{n_k}\Bigr) = 2 - \frac2N ,$$
and there are $(k - 2)N + 2$ poles.
:::

*So "two more" is no accident. It says that there are three kinds of pins.* The pyramid over a square has four rotations and only two pins, where the line through the tip and the middle of the base meets the surface of the ball. No rotation exchanges them, so there are two kinds, and the formula gives $0 \cdot 4 + 2 = 2$.

Can there be other numbers of kinds?

## Few solutions

Every $n_i$ is at least $2$. So each bracket is at least $\frac12$ and less than $1$. The right side is at least $1$ and less than $2$.

:::pause
What follows for $k$?
+++
One bracket alone is too small, since it is less than $1$. Four or more make at least $2$, which is too much. So $k$ is $2$ or $3$.
:::

For $k = 2$ the equation says $\frac1{n_1} + \frac1{n_2} = \frac2N$. No $n_i$ is larger than $N$. So both are equal to $N$, and all rotations have the same axis.

:::write three-kinds proof | Three kinds
Let $k = 3$ and $n_1 \le n_2 \le n_3$. Find all solutions in whole numbers.
+++ hint
Write the equation as $\frac1{n_1} + \frac1{n_2} + \frac1{n_3} = 1 + \frac2N$. How large can $n_1$ be?
+++ hint
$n_1 = 2$. Now how large can $n_2$ be?
+++
The equation becomes $\frac1{n_1} + \frac1{n_2} + \frac1{n_3} = 1 + \frac2N$, and this is more than $1$. If all $n_i$ were at least $3$, the left side would be at most $1$. So $n_1 = 2$, and
$$\frac1{n_2} + \frac1{n_3} = \frac12 + \frac2N > \frac12 .$$
If $n_2 \ge 4$, the left side would be at most $\frac12$. So $n_2$ is $2$ or $3$.

If $n_2 = 2$, then $\frac1{n_3} = \frac2N$. So $n_3$ can be any $n \ge 2$, and $N = 2n$.

If $n_2 = 3$, then $\frac1{n_3} = \frac16 + \frac2N > \frac16$, so $n_3$ is $3$, $4$ or $5$. For these $\frac2N$ is $\frac16$, $\frac1{12}$ or $\frac1{30}$, and $N$ is $12$, $24$ or $60$.
:::

| kinds | orders of the stabilisers | $N$ | a figure |
|---|---|---|---|
| $2$ | $N, N$ | any $N \ge 2$ | [pyramid][^pyramid] over a regular polygon |
| $3$ | $2, 2, n$ | $2n$ | [prism][^prism] over a regular polygon with $n$ corners |
| $3$ | $2, 3, 3$ | $12$ | tetrahedron |
| $3$ | $2, 3, 4$ | $24$ | cube, octahedron |
| $3$ | $2, 3, 5$ | $60$ | dodecahedron, icosahedron |

[^pyramid]: For $N = 3$ its height must be such that it is no regular tetrahedron. For $N = 2$ take a pyramid over a rectangle that is no square.

[^prism]: If $n = 4$, its height must be different from the edges of the square, since otherwise it is a cube. A polygon with two corners does not exist. For $n = 2$ take the brick.

There is no sixth line. Nobody will ever find a figure with exactly the rotations $2, 3, 6$ at its three kinds of pins, or with $100$ rotations of which none has an order above $20$.

::drills solve

## From numbers to groups

What have we proved? That the numbers of a finite group of at least two rotations about one centre stand in one of five lines. This is less than one would like to know. Do the numbers determine the group?

:::pause no
Perhaps already the number $N$ is enough. Two finite groups of rotations about the same centre have equally many elements. Is there a rotation of space that carries one to the other?
+++
No. For $N = 24$ there are three: the turns of a pyramid over a polygon with $24$ corners, the rotations of a prism over a polygon with $12$ corners, and the rotations of the cube. The first contains an element of order $24$. The second has no element of a higher order than $12$, the third none of a higher order than $4$.
:::

So the order alone does not suffice. But the whole line does. This needs a look at the places of the poles. For example, in the fourth line there are $\frac{24}4 = 6$ poles with a stabiliser of order $4$, and one has to show that they lie like the corners of an octahedron. We quote the result.

:::atom grp.linear.finite-subgroups-of-so3 | All finite groups of rotations
Every finite group of rotations about a point is one of these:

(a) the turns about one axis by the multiples of $\frac{360°}n$, for some $n \ge 1$,

(b) for some $n \ge 2$ the group generated by a turn by $\frac{360°}n$ about one axis and a half turn about an axis perpendicular to it. For $n \ge 3$ these are the rotations of a prism over a regular polygon with $n$ corners that is no cube, for $n = 2$ those of a brick with three different edges,

(c) the rotations of a regular tetrahedron, of a cube, or of a regular icosahedron.

If two finite groups of rotations about the same point are isomorphic, some rotation about this point carries one to the other.
:::

The groups in (a) are the *cyclic* ones, and those in (b) are called *dihedral*. All of them are subgroups of the group $SO(3)$ of all rotations about a point.

The last sentence of the theorem is remarkable. *Whoever knows only the multiplication table of such a group knows how it sits in space.* For the table tells the number of elements and the highest order of an element, and no two groups in the list agree in both numbers.

For [the five regular solids](/read/dev.geo.motions.solids.three-pentagons) there are only three groups, because a cube and the octahedron with corners at the middles of its faces have the same rotations. The same is true for the dodecahedron and the icosahedron.

:::atom grp.linear.rotation-groups-of-the-solids | The rotations of the solids
The rotations of the tetrahedron form a copy of $A_4$, those of the cube a copy of $S_4$, those of the icosahedron a copy of $A_5$.
:::

::drills groups

:::recall guess
There are two more pins than rotations exactly if there are three kinds of pins. For the football this gives $62$. Take as the football a regular icosahedron with its corners cut off, each cut at one third of the edges. Every rotation of the icosahedron is one of the football. And every rotation of the football permutes the middles of the $12$ pentagons, which lie like the corners of the icosahedron. So the two have the same $60$ rotations. The pins are over the middles of the $12$ pentagons, of the $20$ hexagons, and of the $30$ edges between two hexagons.
:::

## What to take with you

- Every rotation other than the identity has two poles. Count in two ways the pairs of a rotation $g \ne e$ and a pole that $g$ leaves alone. This gives an equation.
- For $N \ge 2$ the equation is $\sum\bigl(1 - \frac1{n_i}\bigr) = 2 - \frac2N$. It leaves two or three kinds of poles, and few combinations of stabilisers: two families and three single cases.
- The count gives numbers. That the numbers decide the group is a second step, and here it was quoted.
- The number $N$ alone does not tell the group.

On squared paper that goes on for ever there are infinitely many centres, and still one can count [their kinds](/read/dev.grp.centres.count.three-kinds) with a sum of the same form.

## Problems

:::write odd-order proof | An odd number of rotations
(a) Show with the equation: a finite group of rotations with an odd number $N \ge 3$ of elements has only one axis.

(b) Show that a finite group of rotations with more than one axis contains a half turn.
+++ hint
If $N$ is odd, which orders can a stabiliser have? How large are the brackets then?
+++
(a) The order $n_i$ divides $N$, so it is odd and at least $3$. Each bracket is at least $\frac23$. Three of them would make at least $2$, but the right side is less than $2$. So $k = 2$ and $n_1 = n_2 = N$. A stabiliser of order $N$ is the whole group, so all elements leave the same pole alone.

(b) If the group has more than one axis, then $k = 3$, for with $k = 2$ all rotations have the same axis. In every solution with $k = 3$ we found $n_1 = 2$. So at some pole the stabiliser has two elements, and the one other than $e$ is a half turn.
:::

:::write virus proof | The shell of a virus
Many small viruses protect their genes with a round shell, put together from many copies of one protein. Suppose that the shell has only finitely many rotations that carry it to itself, and that no such rotation except the identity carries a copy of the protein to itself.

(a) All copies are *alike* if each is carried to each other one by a rotation of the shell. How many copies has such a shell if it has $N$ rotations?

(b) Suppose that all copies are alike and that the shell looks neither like a pyramid nor like a prism, that is, its group stands in line three, four or five of the table. Which numbers of copies are possible? What is the largest?

(c) The shell of the tomato bushy stunt virus has $180$ copies and the rotations of an icosahedron. Into how many kinds do its copies fall?

(d) Francis Crick and James Watson concluded in 1956 that small viruses probably look like regular solids. Why is it an advantage for a virus with few genes to have many copies alike?
+++ hint
For (a) and (c): what are the orbits on the set of the copies? What is the stabiliser of a copy?
+++
(a) The rotations permute the copies, and there is one orbit. The stabiliser of a copy has only one element. So there are $\frac N1 = N$ copies.

(b) $12$, $24$ or $60$. The largest is $60$.

(c) Every orbit has $60$ elements. So there are $\frac{180}{60} = 3$ kinds.

(d) A plan for a protein costs room in the genes. If one plan is used often, the same few genes suffice for a large shell. And if all copies are alike, each touches its neighbours in the same way. So the same arrangement of contacts is repeated all over the shell, and no different plans for different places are needed.
:::

::problem x.grp.centres.fourteen-poles
