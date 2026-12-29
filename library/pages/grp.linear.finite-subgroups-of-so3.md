---
id: grp.linear.finite-subgroups-of-so3
status: draft
reading:
  - id: dev.grp.linear.pole-counting-equation.two-more
    says: How one count of poles leaves five lines of numbers.
says: 'Every finite group of rotations about a point of space consists of the turns about one axis, or of the rotations of a prism, or of the rotations of a regular tetrahedron, cube or icosahedron.'
needs: 'A *pole* of a group $G$ of rotations is a point of the sphere that some element of $G$ other than $e$ leaves alone. The elements that leave a point $p$ alone form its *stabiliser* $G_p$. Two poles are *of one kind* if an element of $G$ carries one to the other.'
techniques:
  - atom: tech.count-two-ways
    name: Count two ways
    says: Count pairs of an element and a point that it leaves alone, first by elements and then by points. Here this gives an equation in whole numbers with few solutions.
  - atom: tech.distinguish-by-an-invariant
    name: Tell apart by a number
    says: The groups of the list are told apart by two numbers that an isomorphism keeps, the number of elements and the highest order.
neighbours:
  same:
    items:
      - atom: grp.linear.pole-counting-equation
        name: The equation of the poles
        says: It is the first half of the proof. It gives the possible numbers, and no groups yet.
  stronger:
    items:
      - atom: grp.linear.symmetry-groups-of-the-solids
        name: With reflections
        says: If one also allows motions that exchange left and right, the finite groups become more numerous. Each has at least half of its elements among the rotations.
  weaker:
    items:
      - atom: grp.linear.finite-subgroups-of-o2
        name: In the plane
        says: There the finite groups of motions about a point are those of regular polygons, with or without reflections. No solid appears.
  elsewhere:
    items:
      - atom: grp.linear.finite-subgroups-of-su2
        name: Groups of quaternions
        how: by a map two to one
        says: Every finite group of quaternions of length $1$ belongs to one of these groups, with twice as many elements, or is cyclic of odd order.
      - atom: grp.centres.count
        name: Patterns in the plane
        how: the same count
        says: The same sum over the kinds of centres is $2$ instead of $2 - \frac2N$. This leaves four lists.
  confused:
    items:
      - name: There are five regular solids
        says: This is another theorem. The cube and the octahedron have the same rotations, and so have the dodecahedron and the icosahedron. And the prisms have groups that belong to no regular solid.
      - name: Every finite group is one of these
        says: The groups in the list are few. The quaternion group with eight elements, for example, is not among them.
  next:
    items:
      - atom: grp.linear.crystallographic-restriction
        name: Rotations of a lattice
        says: Of the groups in the list only those without elements of order five and of orders above six can carry a lattice to itself. The icosahedron falls out.
---

## A list that ends

One can build infinitely many different solids. One may put a pyramid on every face of a cube, cut off corners, hollow it out. How many different groups of rotations will one meet, if one wants only finitely many rotations?

:::write guess line
Which finite groups of rotations about one point do you know? Is there one with $24$ elements in which no element has an order above $3$?
:::

There are two endless rows, and beside them exactly three single groups.

| Group | Elements | Highest order | Kinds of poles, by their stabilisers | As an abstract group |
| --- | --- | --- | --- | --- |
| turns about one axis | $n$ | $n$ | $n, n$ | $C_n$ |
| prism over a polygon, $n \ge 2$ | $2n$ | $n$ | $2, 2, n$ | $D_n$ |
| tetrahedron | $12$ | $3$ | $2, 3, 3$ | $A_4$ |
| cube | $24$ | $4$ | $2, 3, 4$ | $S_4$ |
| icosahedron | $60$ | $5$ | $2, 3, 5$ | $A_5$ |

*Whatever one builds, its rotations have already been on this list.* A football has those of the icosahedron, a brick those of the prism with $n = 2$, a propeller with three blades, equal on both sides or not, those of the prism with $n = 3$ or only the turns about its axis.

:::pause
Is there a finite group of rotations with $24$ elements in which no element has an order above $3$?
+++
No. The groups with $24$ elements in the list have elements of the orders $24$, $12$ and $4$.
:::

Five of them can be taken in hand here. The dots are the poles, with one colour for each kind.

::live grp-centres/poles

## The move it allows

*Two numbers tell everything: how many rotations there are, and how large the highest order of an element is.* No two groups in the table have the same pair.

So if somebody gives you a complicated body, you need not search for the regular solid that is hidden in it. Count its rotations, and find the axis with the smallest turn.

For example, a body has $24$ rotations, and it has two different axes with quarter turns. In the first two rows there is only one axis for turns of an order above $2$. So it has the rotations of the cube, all $24$, with the four axes for thirds of a turn that you may not have noticed yet.

::drills which-group

## Why it is true

The first half is a count. Each element other than $e$ has two poles. If one counts the pairs of an element and a pole in two ways, one gets [an equation][^equation] for the orders of the stabilisers, and it has only the solutions in the fourth column.

[^equation]: $\sum\bigl(1 - \frac1{n_i}\bigr) = 2 - \frac2N$ for a group with $N$ elements. See [Which finite groups turn a sphere?](/read/dev.grp.linear.pole-counting-equation.two-more)

The second half finds the group from these numbers. Here is the case of the cube. The poles whose stabilisers have four elements are $\frac{24}4 = 6$. One shows that they are the corners of an octahedron.

:::write octahedron proof | From $2, 3, 4$ to the cube
Let $G$ have $24$ elements and three kinds of poles, with stabilisers of the orders $2$, $3$ and $4$. Let $O$ be the set of the six poles with stabilisers of order $4$.

(a) Show that with $p$ also $-p$ lies in $O$.

(b) Let $p$ be in $O$. Show that $G_p$ permutes the other four poles in one orbit, and that all four have the same inner product with $p$.

(c) Show that this inner product is $0$. So $O$ consists of the six points on three perpendicular axes.

(d) Finish the proof.
+++ hint
For (a): which elements leave $-p$ alone?
+++ hint
For (b): an element of $G_p$ other than $e$ leaves only $p$ and $-p$ alone. How long are the orbits of $G_p$ on the four other points?
+++ hint
For (c): with $x$ also $-x$ is one of the four.
+++
(a) A rotation leaves $p$ alone exactly if it leaves $-p$ alone. So $-p$ is a pole with a stabiliser of order $4$. Only the poles in $O$ have such stabilisers.

(b) $G_p$ keeps $O$, and it keeps $p$ and $-p$. So it permutes the other four points. Only $e$ leaves one of them alone, so each orbit has four points, and there is one orbit. For $g$ in $G_p$ we have $gx \cdot p = gx \cdot gp = x \cdot p$, since rotations keep inner products.

(c) Let $a$ be the common inner product. With $x$ also $-x$ is among the four, by (a). So $a = -a$, and $a = 0$. This holds for every $p$ in $O$. So any two points of $O$ that are neither equal nor opposite are perpendicular, and there are three perpendicular axes with two points each.

(d) These six points are the corners of a regular octahedron with its centre at $0$. Every element of $G$ carries $O$ to itself, so $G$ consists of rotations of the octahedron. The octahedron has exactly $24$ rotations, those of the cube whose faces have their middles above the points of $O$. So $G$ is the whole group.
:::

The tetrahedron goes in the same way. For the icosahedron one has to work more, because the ten other poles form two orbits of five points and one must find their height.

## Why *finite*, why *about a point*, why *rotations*

*Finite.* All rotations about one axis form an infinite group, and there are infinite groups that lie much more wildly in space. For them a pole can have an infinite stabiliser, and the count has no meaning.

*About a point.* A finite group of motions of space always leaves some point alone.

:::pause
Which point? Think of the images of any point of space under the finite group.
+++
The middle of all these images, that is, their sum divided by their number. A motion carries the middle of some points to the middle of their images, and an element of the group only permutes these points. So the condition costs nothing.
:::

*Rotations.* With reflections there are more groups. But in each of them the rotations make up all or half of the elements, and these are on the list.

::drills conditions

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write inside-each-other proof | Which group lies in which?
(a) Show that the rotations of the cube contain a copy of every group in the list with $12$ elements except two. Which two are missing?

(b) Which groups of the list occur as subgroups of the rotations of the icosahedron?

(c) A finite group of rotations contains the rotations of an icosahedron. Show that it consists of these only.
+++ hint
For (a): there are three groups with $12$ elements in the list. Compare the highest orders.
+++ hint
For (b): every subgroup is again in the list. Which orders have its elements?
+++
(a) The groups with $12$ elements are $C_{12}$, that of the prism over a hexagon, and that of the tetrahedron. The first two have elements of the orders $12$ and $6$. The rotations of the cube have only the orders $1$ to $4$. So these two are missing. The tetrahedron is there: take four corners of the cube of which no two lie on one edge. They are the corners of a regular tetrahedron, and each rotation of this tetrahedron carries the cube to itself, because the other four corners are the opposite points of the first four.

(b) The elements have the orders $1, 2, 3, 5$. So the cyclic groups that occur are $C_1$, $C_2$, $C_3$ and $C_5$. A prism group needs a turn of order $n$, so $n$ is $2$, $3$ or $5$. All three occur: the half turns about two perpendicular axes through middles of edges generate the group with $n = 2$, and about the axis through the middle of a face or through a corner there are half turns that exchange its ends, which gives $n = 3$ and $n = 5$. Of the last three rows the tetrahedron occurs, since $A_5$ contains $A_4$. The cube does not, since it has elements of order $4$. The icosahedron occurs as the whole group.

(c) The larger group $G$ is in the list. It has at least $60$ elements, and at least two axes for turns of order $5$. In the first two rows there is only one axis for turns of an order above $2$. The tetrahedron and the cube have fewer than $60$ elements. So $G$ has the $60$ rotations of an icosahedron, and it contains the $60$ given ones. So it consists of them.
:::

:::write dice proof | Fair dice
A die shall be a convex solid whose faces are all *alike*: any face can be carried to any other by a rotation of the solid.

(a) Let the solid have $N$ rotations. Show that the number of its faces divides $N$.

(b) Can there be such a die with $7$ faces? With $14$?

(c) Show that a die with $120$ alike faces must have the rotations of a pyramid or of a prism, but that no convex solid has a pyramid's rotations and all faces alike. (In a shop you can buy a die with $120$ faces that looks almost like a ball. Its faces are alike only if one allows reflections, too.)
+++ hint
For (a): the faces form one orbit.
+++ hint
For (c): if all rotations have the same axis, what about the arrows that stand on the faces?
+++
(a) The rotations permute the faces, and by assumption there is one orbit. Its size is the index of a stabiliser, so it divides $N$.

(b) $7$ must divide $N$. The numbers $12$, $24$ and $60$ are not divisible by $7$, so all rotations with an order above $2$ have one axis. Seven alike faces cannot close a solid with the turns about one axis only, by the argument in (c). With a prism's group, $N = 2n$ and $7$ divides $n$. If the seven faces form one orbit, the stabiliser of a face has $\frac{2n}7$ elements, an even number. It is cyclic, since its elements turn about the line through $0$ that is perpendicular to the face. If this line is the axis of the prism, a half turn carries the face to the opposite one, and there are only two faces. If it is another axis, the stabiliser has exactly two elements, $n = 7$, and all seven arrows on the faces are perpendicular to the axis of the prism. Then nothing closes the solid above. So there is no such die. With $14$ there is one: put a flat pyramid over a regular heptagon on a table and the same pyramid upside down below it. Its $14$ triangles are alike.

(c) $120$ does not divide $12$, $24$ or $60$. So the group is one of the first two rows. Suppose that all rotations have the same axis. Take for each face the arrow of length $1$ that is perpendicular to it and points outwards. The rotations carry these arrows to each other, so all have the same angle with the axis. If they all point a little upwards, no face closes the solid below, and in the same way for downwards. If all are perpendicular to the axis, it is open above and below. So the faces do not bound a solid.
:::

::problem x.grp.centres.fourteen-poles
