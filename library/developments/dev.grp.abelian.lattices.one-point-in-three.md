---
id: dev.grp.abelian.lattices.one-point-in-three
title: What are the subgroups of the points with whole coordinates?
status: draft
commission: the reading "what-subgroups-free-abelian-group" of the inquiry "fg-abelian" in docs/proposals/levels/designs/fg-abelian.yaml
mathematics: dev.grp.abelian.lattices.one-point-in-three/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Take the points of the plane whose two coordinates are whole numbers, and colour some of them green. If two points are green, then their sum and their difference shall be green as well. How many points are green?

It may be [one in two][^halves]. For instance the points with an even first coordinate are green. If one shifts them by one step to the right, one gets exactly the others. There are two more ways to colour one point in two: the second coordinate is even, or the sum of both is.

[^halves]: ![halves]
  One point in two, in three ways.

:::write guess short
In how many ways can one colour one point in three? And one in four? Draw, and guess a rule.
:::

## A subgroup and its shifts

Let us write $\mathbb{Z}^2$ for the set of all these points, and $\mathbb{Z}^n$ for the lists of $n$ whole numbers. With the addition of vectors they are abelian groups. We call them *lattices*. The green points form a subgroup $H$, since with $v$ also $v - v = 0$ and $0 - v = -v$ are green. "One in three" means that $H$ and two shifts of $H$ fill the whole lattice without overlapping. In other words, $H$ has [the index $3$][^index].

[^index]: The shifts $v + H$ are the cosets of $H$. Two of them are equal or have no common point, and the number of the cosets is the index. [More about this](/read/dev.grp.cosets.lagrange.equal-cosets).

In $\mathbb{Z}$ we know [all subgroups](/read/dev.grp.foundations.subgroups-of-z.least-element). They consist of the multiples of one number $d$. If $d \ge 1$, the index is $d$. In the plane one would expect the multiples of two vectors. So look for vectors $v$ and $w$ such that $H$ consists of the sums $av + bw$ with whole $a$ and $b$, each point once.

:::atom grp.abelian.free-abelian-group | Bases
A *basis* of an abelian group $A$ is a list $v_1, \dots, v_m$ of elements such that each element of $A$ is $c_1v_1 + \cdots + c_mv_m$ with whole numbers $c_i$ in exactly one way. A group that has such a list is called *free abelian* of rank $m$. For $m = 0$ this is the group $\{0\}$.
:::

The word is known [from vector spaces](/read/dev.lin.bases.basis.one-name), and one is tempted to go on as there. As long as something is missing, add a vector that is not yet reached. In a vector space of finite dimension every list without a relation can be extended to a basis. If it has as many vectors as the dimension, it is a basis already.

:::pause
Can $(2, 0)$ be a member of a basis of $\mathbb{Z}^2$?
+++
No. Let $(2, 0)$ and $w$ be a basis. The vector $(1, 0)$ would be $a(2, 0) + bw$. Double it: $(2, 0) = 2a(2, 0) + 2bw$. As there is only one way to write $(2, 0)$, we get $2a = 1$. But $a$ is a whole number.
:::

Also [as many vectors without a relation as the rank need not be enough][^rank]. The number $2$ alone is a basis of the even numbers, and $1$ is one of all whole numbers. Both groups have the rank one, and one is a proper subgroup of the other. Over the real numbers one would divide by $2$. This is what we may not do here.

[^rank]: The rank itself is well defined. If $A$ has a basis with $m$ elements, then $A$ has $2^m$ classes modulo the subgroup of all doubles, so $m$ can be read off from $A$.

## Look at the last coordinate

Let $H$ be a subgroup of $\mathbb{Z}^2$. We look at the heights, that is, the second coordinates of its points. If $v$ and $w$ lie in $H$, then their heights are added when $v$ and $w$ are. So the heights form a subgroup of $\mathbb{Z}$, and they are the multiples of one number $d \ge 0$.

:::pause
Let $d \ge 1$, and choose a point $w \in H$ at the height $d$. What is $h - kw$, if $h \in H$ has the height $kd$?
+++
It is a point of $H$ at the height $0$. So every point of $H$ is a multiple of $w$ plus a point of $H$ on the horizontal axis. And only one multiple of $w$ will do, because the height decides.
:::

What lies on the horizontal axis is a subgroup of a copy of $\mathbb{Z}$. So it consists of the multiples of $(e, 0)$ for some $e \ge 0$. If $e \ge 1$, then $(e, 0)$ and $w$ are a basis of $H$. In $\mathbb{Z}^n$ the same step takes away one coordinate after the other.

:::atom grp.abelian.subgroups-of-free-abelian | Subgroups of lattices
Every subgroup of $\mathbb{Z}^n$ has a basis with at most $n$ elements.
:::

:::atom grp.abelian.subgroups-of-free-abelian.proof-project-and-split | One coordinate after the other
For $n = 0$ there is only the group $\{0\}$ with the empty basis. Let $n \ge 1$ and $H$ a subgroup of $\mathbb{Z}^n$. The last coordinates of the elements of $H$ are the multiples of some $d \ge 0$. Let $H_0$ be the subgroup of the elements of $H$ whose last coordinate is $0$. If one leaves out this coordinate, $H_0$ is a subgroup of $\mathbb{Z}^{n-1}$, and we may suppose that it has a basis $v_1, \dots, v_j$ with $j \le n - 1$.

If $d = 0$, then $H = H_0$. If $d \ge 1$, choose $w \in H$ with the last coordinate $d$. If $h \in H$ has the last coordinate $kd$, then $h - kw$ lies in $H_0$, and no other multiple of $w$ does this. So $v_1, \dots, v_j, w$ is a basis of $H$.
:::

The number $d$ was not divided by anything. Instead we chose a vector whose last coordinate divides all the others.

::drills bases

## Counting the ways

The proof gives more than a basis. If $H$ is a subgroup of $\mathbb{Z}^2$ with finite index, it gives [three numbers][^three]. These are $e$, the step on the horizontal axis, $d$, the step in the height, and the place $a$ of the vector $w = (a, d)$. As one may add multiples of $(e, 0)$ to $w$, we can choose $0 \le a < e$, and then $a$ is determined by $H$. Neither $d$ nor $e$ is $0$. For $d = 0$ the points $(0, 0), (0, 1), (0, 2), \dots$ would lie in different cosets, and for $e = 0$ the points $(0, 0), (1, 0), (2, 0), \dots$

[^three]: ![three-numbers]
  The basis $(e, 0)$ and $(a, d)$ for $e = 3$, $d = 2$ and $a = 1$. In the box stand $e \cdot d = 6$ points.

:::pause
What is the index of $H$, in terms of $e$, $d$ and $a$?
+++
It is $de$. Add multiples of $(a, d)$ to a point, until its height is one of $0, 1, \dots, d - 1$. Then add multiples of $(e, 0)$, until its first coordinate is one of $0, \dots, e - 1$. So every point lies in a coset of one of these $de$ points. Two of them do not lie in the same coset. Their difference would have a height between $-d$ and $d$ in $H$, so the height $0$, and then the first coordinates differ by a multiple of $e$, so not at all.
:::

Now it is easy to count. For the index $n$ choose a divisor $e$ of $n$. Then $d = \frac ne$, and $a$ has $e$ values. Each choice occurs, since the subgroup generated by $(e, 0)$ and $(a, d)$ gives back the three numbers. So there are as many subgroups as the sum of all divisors of $n$. For $n = 1, 2, 3, 4, 5, 6$ these are

$$1, \; 3, \; 4, \; 7, \; 6, \; 12 .$$

:::recall guess
There are four ways to colour one point in three, and seven for one point in four. The rule is the sum of the divisors: $1 + 3 = 4$ and $1 + 2 + 4 = 7$.
:::

[For the index four][^seven] these are three groups of ways, with one, two and four members.

[^seven]: ![seven]
  All seven, sorted by $e = 1$, $e = 2$ and $e = 4$.

In more dimensions the same idea gives a rule that leads from each dimension to the next one.

:::atom grp.sums.count-lattices | How many subgroups with a given index
Let $a_k(n)$ be the number of subgroups of $\mathbb{Z}^k$ with the index $n$. For $k \ge 1$ and $n \ge 1$
$$a_k(n) = \sum_{e \mid n} e \cdot a_{k-1}(e) ,$$
where $a_0(1) = 1$ and $a_0(n) = 0$ for $n > 1$.
:::

[The last coordinate has the step $\frac ne$][^recursion], and the vectors with last coordinate $0$ form a subgroup of $\mathbb{Z}^{k-1}$ with the index $e$. In $e$ ways one can choose the vector at the lowest height. So $\mathbb{Z}^3$ has $1 + 2 \cdot 3 = 7$ subgroups with the index $2$.

[^recursion]: In the plane $H_0$ is a subgroup of $\mathbb{Z}$ with the index $e$, and there is one such subgroup. This is why $a_1(e) = 1$ and why the sum of the divisors appears.

## Without choosing the basis

Usually a subgroup is not given by such a convenient basis. Let $H$ be generated by $(4, 2)$ and $(1, 3)$. What is its index?

The area helps. The points $0$, $(4, 2)$, $(1, 3)$ and $(5, 5)$ are the corners of a parallelogram. Its area is the absolute value of the [determinant][^det] $4 \cdot 3 - 2 \cdot 1 = 10$. Shifts of the parallelogram by the elements of $H$ cover the plane, one of them for each element of $H$. And unit squares, one for each point of the lattice, cover it too. So for each point of $H$ there should be ten points of the lattice.

[^det]: The determinant tells by which factor a linear map changes areas. [More about this](/read/dev.lin.det.maps.same-factor).

This can be proved without any area. Change the generators step by step, as in the algorithm of Euclid. If one subtracts a multiple of one row from another row, the rows still generate the same subgroup, and the determinant does not change. If one exchanges two rows, only its sign changes. From $(4, 2)$ and $(1, 3)$ one gets

$$\begin{pmatrix} 4 & 2 \\ 1 & 3 \end{pmatrix} \to \begin{pmatrix} 0 & -10 \\ 1 & 3 \end{pmatrix} \to \begin{pmatrix} 1 & 3 \\ 0 & 10 \end{pmatrix} ,$$

where at the end two rows were exchanged and one was multiplied by $-1$. Now one can see the index, for in each coset there is exactly one of the points $(0, 0), \dots, (0, 9)$.

:::atom grp.abelian.square-row-subgroup-index | The index is a determinant
Let $A$ be a matrix with $n$ rows and $n$ columns of whole numbers, and let $H$ be the subgroup of $\mathbb{Z}^n$ that is generated by its rows. If $\det A \ne 0$, then $H$ has the index $|\det A|$. If $\det A = 0$, the index is infinite.
:::

:::atom grp.abelian.index-is-determinant.proof-triangular-box | A box for a triangle
Let $\det A \ne 0$. Look at the first column. As long as two of its entries are not $0$, subtract the row with the smaller entry, or add it, so that the larger one gets smaller in absolute value. At the end only one entry is not $0$, for if all were $0$, so would be the determinant. We bring this entry to the top. Go on with the second column and the rows below the first, and so on. So one reaches a matrix with $0$ everywhere below the diagonal, and with numbers $t_1, \dots, t_n \ge 1$ on the diagonal if one changes signs. Neither $H$ nor $|\det A|$ has changed, so $|\det A| = t_1 \cdots t_n$.

With the first row one can bring the first coordinate of a vector to one of the values $0, \dots, t_1 - 1$. The second row then does this for the second coordinate and leaves the first one as it is, and so on. So each coset has a point in the box of all $w$ with $0 \le w_i < t_i$. If two points of the box lie in the same coset, their difference is $c_1$ times the first row plus $c_2$ times the second and so on. In the first coordinate this is $c_1t_1$, and it lies between $-t_1$ and $t_1$. So $c_1 = 0$, and then in the same way $c_2 = 0$, until all are. So the box has exactly one point in each coset, and it has $t_1 \cdots t_n$ points.

If $\det A = 0$, the columns have a relation with rational coefficients. Multiply it by a common denominator. So there are whole numbers $c_1, \dots, c_n$, not all $0$, with $c_1w_1 + \cdots + c_nw_n = 0$ for all rows $w$ of $A$, and so for all $w \in H$. The number $c_1w_1 + \cdots + c_nw_n$ is constant on each coset of $H$, and on the lattice it has infinitely many values. So there are infinitely many cosets.
:::

::live grp-abelian/lattice

The case of the index one tells us when vectors are a basis of the whole lattice.

:::atom grp.abelian.bases-and-unimodular-matrices | Bases of the whole lattice
The rows of a matrix $A$ with $n$ rows and $n$ columns of whole numbers are a basis of $\mathbb{Z}^n$ if and only if $\det A$ is $1$ or $-1$.
:::

:::pause
Why? If the index is one, the rows generate everything. Why is there then only one way to write each vector? And why must the determinant of a basis be $\pm 1$?
+++
If the determinant is not $0$, there is no relation between the rows, not even with real coefficients. So two ways to write a vector are the same. If the rows are a basis, they generate $\mathbb{Z}^n$. So the index is $1$, and by the theorem $|\det A| = 1$.
:::

::drills index

:::write whole-proof proof | The theorem for the plane, from memory
Let $H$ be a subgroup of $\mathbb{Z}^2$ that contains a point with second coordinate different from $0$, and a point $(b, 0)$ with $b \neq 0$. Prove that $H$ has a basis of the form $(e, 0)$, $(a, d)$ with $e, d \ge 1$, and that its index is $de$. You may use that every subgroup of $\mathbb{Z}$ consists of the multiples of one number.
+++
The second coordinates of the elements of $H$ form a subgroup of $\mathbb{Z}$ that is not $\{0\}$. So they are the multiples of some $d \ge 1$. The numbers $b$ with $(b, 0) \in H$ also form a subgroup other than $\{0\}$, so they are the multiples of some $e \ge 1$. Choose $w = (a, d)$ in $H$.

*Basis.* Let $h \in H$ have the second coordinate $kd$. Then $h - kw$ lies in $H$ and has the second coordinate $0$, so it is $m(e, 0)$. So $h = m(e, 0) + kw$. The second coordinate determines $k$, and then the first one determines $m$.

*Index.* Every point can be changed by a multiple of $w$ so that its second coordinate is one of $0, \dots, d - 1$, and then by a multiple of $(e, 0)$ so that the first one is one of $0, \dots, e - 1$. If two such points differ by an element of $H$, then the second coordinate of the difference is a multiple of $d$ between $-d$ and $d$, so it is $0$. Then the first one is a multiple of $e$ between $-e$ and $e$, so it is $0$ as well. So the $de$ points lie in different cosets, and there are $de$ cosets.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A subgroup of $\mathbb{Z}^n$ never needs more than $n$ basis vectors. One finds a basis by looking at one coordinate after the other.
- One may not divide. So a list without a relation need not extend to a basis, and a proper subgroup can have the same rank as the whole.
- $n$ vectors in $\mathbb{Z}^n$ generate a subgroup with the index $|\det|$, if the determinant is not $0$.
- In the plane the number of subgroups with index $n$ is the sum of the divisors of $n$.
:::

## Problems

:::write divisible-by-four proof | A sum that is divisible by four
Let $H$ be the set of all $(x, y, z)$ in $\mathbb{Z}^3$ such that $x$ is even and $x + y + z$ is divisible by $4$. Find a basis of $H$. Find its index in two ways.
+++ hint
Which $(x, y, z) \in H$ have $x = y = 0$? Which ones have $x = 0$?
+++ hint
For the second way look for a homomorphism on $\mathbb{Z}^3$ whose kernel is $H$.
+++
The vectors of $H$ with $x = y = 0$ are the multiples of $(0, 0, 4)$. Among those with $x = 0$ the second coordinate can be any number, for example in $(0, 1, 3)$. The first coordinates are the even numbers, and $(2, 0, 2)$ lies in $H$. As in the proof, now from the front, the vectors
$$(2, 0, 2), \quad (0, 1, 3), \quad (0, 0, 4)$$
are a basis of $H$. The determinant is $2 \cdot 1 \cdot 4 = 8$, so the index is $8$.

The second way: map $(x, y, z)$ to the pair of the remainders of $x$ modulo $2$ and of $x + y + z$ modulo $4$. This is a homomorphism onto $\mathbb{Z}/2 \times \mathbb{Z}/4$, because $(1, 0, 0)$ goes to $(1, 1)$ and $(0, 0, 1)$ to $(0, 1)$, and these generate the group. Its kernel is $H$. So the cosets of $H$ correspond to the $8$ elements of this group.
:::

:::write three-in-the-plane short | Three generators in the plane
Let $H$ be the subgroup of $\mathbb{Z}^2$ that is generated by $(6, 0)$, $(4, 2)$ and $(1, 5)$. Find a basis and the index.
+++ hint
Subtract multiples of one of the vectors from the others, until one first coordinate is $0$ after another.
+++
Use $(1, 5)$ to remove the first coordinates. $(6, 0) - 6(1, 5) = (0, -30)$ and $(4, 2) - 4(1, 5) = (0, -18)$. The multiples of $30$ and $18$ together generate the multiples of $6$. So $(1, 5)$ and $(0, 6)$ are a basis, and the index is $6$.
:::

:::write common-divisor proof | When a vector can be completed
Let $a$ and $b$ be whole numbers, not both $0$. Show that $(a, b)$ is a member of some basis of $\mathbb{Z}^2$ if and only if $a$ and $b$ have no common divisor except $1$ and $-1$.
+++
Let $(a, b)$ and $(c, d)$ be a basis. Then $ad - bc = \pm 1$, and every common divisor of $a$ and $b$ divides $\pm 1$. Conversely, if $a$ and $b$ have no common divisor except $\pm 1$, there are whole numbers $x$ and $y$ with $ax + by = 1$. Then $(a, b)$ and $(-y, x)$ have the determinant $ax + by = 1$, so they are a basis.
:::
