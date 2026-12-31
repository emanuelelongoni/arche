---
id: dev.grp.zoo.gl2-f3-acts-on-four-lines.one-of-two
title: Can one choose one of two matrices for each turn of the cube?
status: draft
commission: the reading "which-groups-hide-between-s" of the inquiry "larger-specimens" in docs/proposals/levels
mathematics: dev.grp.zoo.gl2-f3-acts-on-four-lines.one-of-two/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Calculate with three numbers only: $0$, $1$ and $-1$, where $1 + 1 = -1$. They form a field, $\mathbb F_3$. Its plane has nine points $(x, y)$, and [through the point zero there are four lines][^plane].

[^plane]: ![plane]
  The nine points and the four lines through zero. Besides zero each line has two points, $v$ and $-v$.

An invertible $2 \times 2$ matrix carries lines through zero to lines through zero. So it permutes these four. There are $48$ invertible matrices and $24$ permutations, and it will turn out that each permutation comes from exactly two matrices, $A$ and $-A$. The $24$ permutations of four things are, as we know, [the turns of a cube](/read/dev.grp.zoo.s4-cube.painted-faces).

It looks as if the $48$ matrices were the group of the cube with a sign beside it, and nothing more. Then one could take one matrix from each pair, such that products of chosen matrices are chosen again.

::live grp-solids/two-matrices

:::write guess line
Try it. Can one choose for each permutation one of its two matrices, so that the product of any two chosen matrices is chosen too?
:::

## Four lines

Number the lines by one of their points:
$$L_1 \ni (1, 0), \quad L_2 \ni (0, 1), \quad L_3 \ni (1, 1), \quad L_4 \ni (1, -1) .$$

:::write kernel proof | Two matrices for each permutation
(a) Show that only $I$ and $-I$ carry each of the four lines to itself.

(b) Show that every permutation of the four lines is made by exactly two matrices. You may use that there are [$48$ invertible matrices](/read/dev.grp.linear.count.coin-tosses).
+++ hint
What does a matrix look like that keeps $L_1$ and $L_2$? When does it also keep $L_3$?
+++
(a) If $A$ keeps $L_1$ and $L_2$, it is diagonal, with entries $x$ and $y$ that are not $0$. It sends $(1, 1)$ to $(x, y)$, and this lies on $L_3$ only if $x = y$. So $A = I$ or $A = -I$. Both keep all lines.

(b) The map from matrices to permutations is a homomorphism, and by (a) its kernel is $\lbrace I, -I \rbrace$. So two matrices make the same permutation exactly if they differ by the sign. There are $\frac{48}2 = 24$ permutations that occur, and these are all.
:::

:::atom grp.zoo.gl2-f3-acts-on-four-lines | Forty-eight matrices, four lines
The action on the four lines through zero is a homomorphism from $GL_2(\mathbb F_3)$ onto $S_4$ with the kernel $\lbrace I, -I \rbrace$. The matrices of determinant $1$ go onto $A_4$.
:::

## The obstacle

Let us go through the kinds of permutations. $A$ and $-A$ have the same square, since $(-A)^2 = A^2$.

*One example of each kind is enough.* [Two permutations with cycles of the same lengths are conjugate](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names), say $\pi' = \sigma\pi\sigma^{-1}$. Let $\pm A$ be the matrices over $\pi$, and let $B$ be a matrix over $\sigma$. Then $\pm BAB^{-1}$ are the matrices over $\pi'$, and they have the same orders as $\pm A$.

*One line stays, the others go round.* An example is $u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. We have $u^3 = I$ and $(-u)^3 = -I$. So one matrix of the pair has order three and the other order six. Of course one chooses the first.

*Two lines change places, two stay.* An example is $d = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. Both $d$ and $-d$ have the square $I$. One can take either.

*The lines change places in two pairs.* An example is $a = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. It exchanges $L_1$ with $L_2$ and $L_3$ with $L_4$. But
$$a^2 = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix} = -I .$$

:::write no-choice proof | No choice is a group
Let $S$ be a set that contains exactly one matrix of each pair $\lbrace A, -A \rbrace$. Show that $S$ is not a group.
+++ hint
Which of $I$ and $-I$ must be in $S$, if it is a group?
+++
Suppose that $S$ is a group. Then $I$ is in $S$, so $-I$ is not. One of $a$ and $-a$ is in $S$. Its square is in $S$ as well. But this is $-I$, whichever of the two it was.
:::

*So the choice fails at one kind of permutation, and it fails whatever one does.* The sign cannot be set beside the group. It is built into the squares.

It gets worse with a cycle of four lines. The matrix $h = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ carries $L_1 \to L_2 \to L_3 \to L_4 \to L_1$. Its fourth power is $-I$, and so its order is eight.

:::atom grp.linear.false-gl2-f3-is-s4-times-c2 | A group and a sign
"$GL_2(\mathbb F_3)$ has the subgroup $\lbrace I, -I \rbrace$, which commutes with everything, and the quotient is $S_4$. So $GL_2(\mathbb F_3) \cong S_4 \times C_2$."

No. The matrix $h$ has order eight. In $S_4$ all orders are at most four, so in $S_4 \times C_2$ no element has order eight.
:::

:::atom grp.zoo.gl2-f3-not-a-direct-product | Not a product
$GL_2(\mathbb F_3)$ is isomorphic neither to $S_4 \times C_2$ nor to $SL_2(\mathbb F_3) \times C_2$. It has twelve elements of order eight, and the other two have none.
:::

The mistake is an old one. Somebody knows a normal subgroup and the quotient and thinks they know the group. [With the numbers modulo four it is the same](/read/dev.grp.products.complements.no-copy-inside): two elements, two cosets, and still not a product.

::drills choose

## The eight that remain together

The obstacle has a shape of its own. Take all matrices over the three permutations of the kind "two pairs", and over $e$. With $a$ from above and
$$b = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \qquad c = ab = \begin{pmatrix} 1 & -1 \\ -1 & -1 \end{pmatrix}$$
these are the eight matrices $\pm I, \pm a, \pm b, \pm c$.

:::pause
Calculate $b^2$ and $ba$. Which group do you recognise?
+++
$b^2 = -I$ and $ba = -c$. So $a^2 = b^2 = c^2 = -I$, and $ab = c = -ba$. This is [the quaternion group](/read/dev.grp.portrait.quaternion-four-dimensions.follow-minus-one).
:::

:::atom grp.zoo.sl2-f3-quaternion-subgroup | Quaternions among the matrices
The matrices $\pm I, \pm a, \pm b, \pm c$ form a subgroup $Q$ of $SL_2(\mathbb F_3)$ that is isomorphic to the quaternion group. It is normal, and it consists of all elements whose order divides four. The quotient $SL_2(\mathbb F_3)/Q$ has three elements.
:::

$Q$ lies over the group $V$, the four turns of the cube that [keep each of the three axes](/read/dev.grp.zoo.s4-cube.painted-faces). In $V$ every element has the square $e$. Above it, every element other than $\pm I$ has the square $-I$.

## Three groups with twenty-four elements

Let $SL_2(\mathbb F_3)$ be the group of the $24$ matrices of determinant $1$. It lies over the group of the tetrahedron, as $GL_2(\mathbb F_3)$ lies over the group of the cube. Here is a wrong way to find out what it is.

It has four subgroups with three elements. [Conjugation](/read/dev.grp.actions.orbit-counting.conjugates) permutes these four. So there is a homomorphism to $S_4$, and both groups have $24$ elements.

:::atom grp.zoo.false-order-24-with-four-subgroups-of-order-three-is-s4 | Four things and twenty-four elements
"A group with $24$ elements and exactly four subgroups with three elements is isomorphic to $S_4$."

No. $SL_2(\mathbb F_3)$ has four such subgroups. But $-I$ commutes with everything, so it carries each of them to itself. In $S_4$ this does not happen. There each of the four subgroups with three elements leaves exactly one of the four things alone, and they are permuted as the four things are. So only $e$ carries each of them to itself. Hence the two groups are not isomorphic.
:::

A quick look at the elements of order two tells three relatives apart.

| group | elements of order two | elements of order three |
|---|---|---|
| turns of the cube, $S_4$ | $9$ | $8$ |
| turns of the tetrahedron and a sign, $A_4 \times C_2$ | $7$ | $8$ |
| matrices of determinant one, $SL_2(\mathbb F_3)$ | $1$ | $8$ |

The last $8$ comes from the eight cycles of three in $A_4$. Over each of them lies one matrix of order three and one of order six, and both have the determinant $1$. The eight elements of order three fall into the $\frac82 = 4$ pairs $\lbrace g, g^{-1} \rbrace$. Each pair together with $I$ is a subgroup with three elements, and there are no others.

:::write one-involution proof | Only one
Show that $-I$ is the only element of order two in $SL_2(\mathbb F_3)$.
+++ hint
If $A^2 = I$, then $(A - I)(A + I) = 0$. What can $A$ be if it is neither $I$ nor $-I$?
+++
Let $A^2 = I$ with $A \ne I$ and $A \ne -I$. Then $(A - I)(A + I) = 0$, and neither factor is $0$. So neither factor is invertible, since otherwise the other one would be $0$. So there are vectors $v, w \ne 0$ with $Av = v$ and $Aw = -w$. They lie on different lines, because $v \ne -v$. In the basis $v, w$ the matrix is diagonal with the entries $1$ and $-1$, so its determinant is $-1$, and $A$ is not in $SL_2(\mathbb F_3)$.
:::

:::atom grp.linear.sl2-f3-structure | Not what they resemble
$SL_2(\mathbb F_3)$ has exactly one element of order two. It is $Q$ together with a cyclic group of three elements, $SL_2(\mathbb F_3) = Q \rtimes C_3$, and it is not isomorphic to $S_4$.
:::

We have met a group in which each turn has two elements that differ by a sign. [The quaternions of length one](/read/dev.grp.linear.su2-covers-so3.half-the-angle) do this for all turns of space. Put the corners of a tetrahedron at the four points $(\pm1,\pm1,\pm1)$ with the product $1$. Over its twelve turns there are $24$ quaternions: $\pm1, \pm i, \pm j, \pm k$ and $\frac12(\pm1 \pm i \pm j \pm k)$. Is this our group of matrices?

Yes. Send $i, j, k$ to $a, b, c$. That fits, since both have the same rules. And what is $\frac12$ here? The number that gives $1$ when it is doubled. In $\mathbb F_3$ this is $-1$. *So the quaternion $\frac12(1 + i + j + k)$ becomes the matrix $-(I + a + b + c)$.* That products really fit has to be checked, and we quote it.

:::atom grp.linear.binary-tetrahedral-group-is-sl2-f3 | Quaternions modulo three
The $24$ quaternions over the turns of a regular tetrahedron form a group that is isomorphic to $SL_2(\mathbb F_3)$.
:::

For the cube this fails. Over its turns there are $48$ quaternions, and among them only $-1$ has order two. Among our $48$ matrices $13$ have order two: two over each of the six single exchanges, and $-I$. So the same $24$ turns can be doubled in two different ways, and neither is a product.

::drills relatives

:::recall guess
No. For a permutation that exchanges the lines in two pairs, both matrices have the square $-I$. So $-I$ would have to be chosen along with $I$.
:::

## What to take with you

- The $48$ invertible matrices over $\mathbb F_3$ permute the four lines through zero in all $24$ ways, and $A$ and $-A$ do the same.
- One cannot choose one matrix of each pair so that products fit. The square of $a$ and of $-a$ is $-I$.
- A subgroup that commutes with everything and the quotient by it do not determine the group.
- Over the four turns that keep each of the three axes through the middles of opposite faces of the cube lies the quaternion group.
- To compare groups of the same order, count elements of order two.

## Problems

:::write where-possible proof | Where a choice succeeds
Let $K$ be a subgroup of $S_4$. A *choice over $K$* is a group of matrices that contains exactly one of the two matrices over each element of $K$, and no others.

(a) Find a choice over the six permutations that keep the line $L_1$.

(b) Show: there is a choice over $K$ exactly if $K$ contains none of the three permutations that exchange the lines in two pairs.
+++ hint
For (a): which matrices keep $L_1$? What can one demand of the entry at the top left?
+++ hint
For (b): how large can $K$ be if it meets $V$ only in $e$? Which subgroups of $S_4$ are these?
+++
(a) The matrices that keep $L_1$ are $\begin{pmatrix} x & y \\ 0 & z \end{pmatrix}$ with $x, z \ne 0$. There are twelve. Those with $x = 1$ are six, they are closed under products, and of $A$ and $-A$ exactly one has $x = 1$.

(b) If $K$ contains such a permutation, then a choice over $K$ would contain $a$ or $-a$, or another matrix with the square $-I$, together with $I$ and $-I$. This is not allowed.

Now let $K \cap V = \lbrace e \rbrace$. Then $K$ goes injectively into $S_4/V$, which has six elements. $K$ contains no cycle of four, because its square would be in $V$. So $K$ has $1$, $2$, $3$ or $6$ elements. With six it consists of the permutations that keep one line, by [the list of subgroups](/read/dev.grp.zoo.s4-cube.painted-faces). With three it is generated by a cycle of three, and with two by a single exchange, which also keep a line. So $K$ always lies in the group of the permutations that keep some line $L$. Let $B$ be a matrix with $BL_1 = L$, and let $T$ be the choice from (a). Then $BTB^{-1}$ is a choice over the permutations that keep $L$. The matrices in it that lie over $K$ are a choice over $K$.
:::

:::write pools proof | Four football matches
Before four matches one bets on each: the home team wins, the guests win, or a draw. One may hand in several slips. How many are needed so that one slip certainly has at least three correct bets?

Write the outcomes as $1$, $-1$, $0$, and take the nine slips
$$(x, \; y, \; x + y, \; x - y) \qquad \text{with } x, y \in \mathbb F_3 .$$

(a) Show that two different slips of these agree in at most one match.

(b) Show that for every outcome of the four matches exactly one of the nine slips has at least three correct bets. How many slips does one need at least?

(c) What does this have to do with the four lines? Show that an invertible matrix, applied to $(x, y)$, permutes the four matches and may also change signs. Which matrices leave every match in its place?
+++ hint
For (a): the difference of two slips is again one of the nine. When is one of its four numbers $0$?
+++ hint
For (b): how many outcomes differ from a given slip in at most one match?
+++
(a) The difference belongs to a pair $(x, y) \ne (0, 0)$. The number $x$ is $0$ on the line $L_2$, $y$ on $L_1$, $x + y$ on $L_4$, $x - y$ on $L_3$. The point $(x, y)$ lies on exactly one line. So exactly one of the four numbers is $0$, and two different slips agree in exactly one match.

(b) A slip has at least three correct bets if the outcome differs from it in at most one match. For one slip these are $1 + 4 \cdot 2 = 9$ outcomes. If an outcome belonged to two slips, they would differ from each other in at most two matches, but by (a) they differ in three. So the nine slips cover $9 \cdot 9 = 81$ outcomes, each once. There are $3^4 = 81$ outcomes. So these are all. Since one slip covers nine, fewer than nine slips never suffice.

(c) Each of the four numbers is a linear form that is $0$ on exactly one of the lines, and forms with the same line of zeros differ by a sign. If one replaces $(x, y)$ by $A(x, y)$, each form becomes another form, whose line of zeros is the one that $A$ carries to the old one. So the matches are permuted as the lines are, and signs may change. For $u$ from above no sign changes: $(x, y, x+y, x-y)$ becomes $(x+y, y, x-y, x)$. Every match stays in its place exactly if $A$ keeps every line, that is for $I$ and $-I$.
:::

::problem x.grp.zoo.matrix-groups-over-small-fields.06
