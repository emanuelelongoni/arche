---
id: dev.lin.det.division.one-in-five
title: What does a determinant say where one cannot divide?
status: draft
commission: the reading "what-without-division" of the inquiry "determinant" in docs/proposals/levels (issue 1297)
checks: dev.lin.det.division.one-in-five/checks/
mathematics: dev.lin.det.division.one-in-five/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Look for *whole* numbers $x$ and $y$ with

$$3x + y = b_1 , \qquad x + 2y = b_2 .$$

For $b_1 = 4$ and $b_2 = 3$ there are some: $x = y = 1$. For $b_1 = 1$ and $b_2 = 0$ there are none. Fractions $x$ and $y$ can be found, but no whole numbers.

:::write guess line
Take all whole numbers $b_1$ and $b_2$ up to some large bound. For about what share of these pairs are there whole numbers $x$ and $y$? Guess, and say what the share has to do with the numbers $3, 1, 1, 2$.
:::

## Put the right side into a column

Write $a_1 = (3, 1)$ and $a_2 = (1, 2)$ for the columns of the matrix

$$A = \begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix} ,$$

and $b = (b_1, b_2)$. The two equations say $b = x\,a_1 + y\,a_2$. Usually one would now eliminate, and divide. Let us do something else: take the determinant of $A$, and [put $b$ in the place of a column][^det].

[^det]: The determinant is [linear in each column, and $0$ if two columns are equal](/read/dev.lin.det.unique.twenty-seven-terms). No more is needed here.

:::pause
Let $b = x\,a_1 + y\,a_2$. What is $\det(b, a_2)$? And $\det(a_1, b)$?
+++
$\det(x\,a_1 + y\,a_2,\; a_2) = x\det(a_1, a_2) + y\det(a_2, a_2) = x \det A$. In the same way $\det(a_1, b) = y\det A$.
:::

So the unknowns stand there, each multiplied by $\det A$, and nobody has divided. Here $\det A = 5$, and

$$5x = 2b_1 - b_2 , \qquad 5y = 3b_2 - b_1 .$$

If there are whole numbers $x$ and $y$, then $5$ divides $2b_1 - b_2$ and $3b_2 - b_1$. Conversely, if $5$ divides both, one can calculate $x$ and $y$, and [they satisfy the equations][^satisfy]. One of the two tests is enough, since $3(2b_1 - b_2) + (3b_2 - b_1) = 5b_1$: if $5$ divides the first number, it divides the second too.

For each $b_1$ the test $5 \mid 2b_1 - b_2$ is passed by every fifth $b_2$. So the share is [one in five][^grid].

:::aloud
$5 \mid 2b_1 - b_2$ | five divides two b one minus b two
:::

::live lin-det/own-lattice show=reach

[^grid]: ![grid]
  The points $(b_1, b_2)$ with whole coordinates. Large: the ones that are reached. The parallelogram has the sides $a_1$ and $a_2$, and the area $5$.

[^satisfy]: $5(3x + y) = 3(2b_1 - b_2) + (3b_2 - b_1) = 5b_1$, and in the same way $5(x + 2y) = 5b_2$.

The first step works for any number of unknowns, over every commutative ring $R$.

:::atom lin.volume.invertible | The right side in the place of a column
Let $A$ be an $n$ by $n$ matrix over $R$ with the columns $a_1, \dots, a_n$. If $Ax = b$, then for each $i$

$$\det A \cdot x_i = \det(a_1, \dots, b, \dots, a_n) ,$$

where $b$ stands in the place of $a_i$.
:::

If $\det A$ has an inverse in $R$, one can solve this for $x_i$. This is *Cramer's rule*. It says what a solution must be. That there really is one, we see next.

::drills column

## All right sides at once

The determinants $\det(a_1, \dots, b, \dots, a_n)$ depend linearly on $b$. So they are the entries of a matrix times $b$. This matrix is called the *adjugate* of $A$, $\operatorname{adj}(A)$: the $i$th entry of $\operatorname{adj}(A)\,b$ is the determinant of $A$ with $b$ in the place of column $i$. For the matrix above

$$\operatorname{adj}\begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix} = \begin{pmatrix} 2 & -1 \\ -1 & 3 \end{pmatrix} .$$

:::aloud
$\operatorname{adj}(A)$ | the adjugate of A
:::

:::pause
Put $b = a_j$, a column of $A$ itself. What is the $i$th entry of $\operatorname{adj}(A)\,a_j$?
+++
It is the determinant of $A$ with $a_j$ in the place of column $i$. For $i = j$ nothing was changed, and it is $\det A$. For $i \ne j$ the column $a_j$ stands there twice, and it is $0$.

So $\operatorname{adj}(A)\,A$ has $\det A$ on the diagonal and $0$ elsewhere.
:::

:::atom lin.exterior.adjugate | The adjugate matrix
The entry of $\operatorname{adj}(A)$ in row $i$ and column $j$ is $(-1)^{i+j}$ times [the determinant of what remains of $A$][^minor] when row $j$ and column $i$ are removed. (For $n = 1$ this is $1$.) And

$$A \operatorname{adj}(A) = \operatorname{adj}(A)\,A = (\det A)\, 1 ,$$

where $1$ is the identity matrix.
:::

[^minor]: Put $e_j$, the column with $1$ in the place $j$ and $0$ elsewhere, into column $i$, and bring this column to the left and row $j$ to the top. This gives the sign, and [a matrix with a block of zeros](/read/dev.lin.det.unique.twenty-seven-terms). The equation for $A\operatorname{adj}(A)$ comes from the other one by exchanging rows and columns.

*Every square matrix almost has an inverse. The only thing that may be missing is an inverse of one element of the ring.*

:::atom lin.volume.invertible | When a square matrix can be inverted
$A$ has an inverse with entries in $R$ if and only if $\det A$ is invertible in $R$. Then $A^{-1} = (\det A)^{-1} \operatorname{adj}(A)$.
:::

One direction we have just seen. For the other, $AB = 1$ gives [$\det A \cdot \det B = 1$](/read/dev.lin.det.maps.same-factor).

Look at our matrix in three worlds. Over the rational numbers $5$ has an inverse, and so has $A$. Over the integers it has none. And if we calculate modulo $7$, then $5 \cdot 3 = 1$, and

$$A^{-1} = 3\begin{pmatrix} 2 & -1 \\ -1 & 3 \end{pmatrix} = \begin{pmatrix} 6 & 4 \\ 4 & 2 \end{pmatrix} .$$

::drills inverse

## What is sent to zero?

Modulo $5$ the determinant of our matrix is $0$. And there $A$ sends the column $(1, 2)$ to $(5, 5) = (0, 0)$. Is this always so? Over a field one would say: $A$ sends a nonzero column to $0$ exactly if $\det A = 0$. Over a commutative ring this can fail. Modulo $6$ the matrix with the one entry $2$ has the determinant $2 \ne 0$. But it sends $3$ to $0$.

:::atom lin.volume.kernel | When a square matrix sends a nonzero column to zero
Let $n \ge 1$, and let $A$ be an $n$ by $n$ matrix over a commutative ring $R$. There is a column $x \ne 0$ with $Ax = 0$ if and only if there is an element $r \ne 0$ of $R$ with $r \det A = 0$.
:::

:::pause
Prove one direction: let $Ax = 0$ and $x \ne 0$. Find $r$.
+++
Put $b = 0$ into the theorem with the right side in the place of a column: $\det A \cdot x_i = 0$ for each $i$. Some $x_i$ is not $0$. Take it for $r$.
:::

The other direction is harder, for now one has to *find* a column. Let $r \ne 0$ and $r \det A = 0$. Begin with two rows and two columns. If $r$ times every entry of $A$ is $0$, then $x = (r, 0)$ does it. Otherwise let $(a, b)$ be a row with $ra \ne 0$ or $rb \ne 0$, and let $(c, d)$ be the other row.

:::pause
Make a column out of $a$ and $b$ that the row $(a, b)$ sends to $0$. Then use $r$.
+++
The row $(a, b)$ sends $(-b, a)$ to $-ab + ba = 0$. The row $(c, d)$ sends it to $-cb + da$, and this is $\pm\det A$. So take $x = r\,(-b, a)$. The first row gives $0$, and the other $\pm r\det A = 0$. And $x \ne 0$ by the choice of the row.
:::

With another number of rows the idea is the same. If $r$ times every entry of $A$ is $0$, then $x = (r, 0, \dots, 0)$ does it. Otherwise remember that the entries of $(-b, a)$ are, up to the sign, determinants of size $1$. Look for the largest square part $B$ of $A$ with $r\det B \ne 0$, where a *part* is what one gets from some rows and equally many columns. Let it have $k$ rows. Then $k < n$, because $r\det A = 0$. Add one more column, and call $B_j$ what remains of these $k$ rows and $k + 1$ columns when the $j$th of the columns is left out. The numbers $\pm r\det B_j$, with signs that alternate, form the column $x$, with $0$ in all other places. It is not $0$, because one of the $B_j$ is $B$. And [each row of $A$ sends it to $0$][^why].

[^why]: Put any row of $A$ under the $k$ rows, with the same $k + 1$ columns. The row times $x$ is, up to the sign, $r$ times the determinant of this square, by the equation for the adjugate. If the row was one of the $k$, the determinant is $0$. If not, it belongs to a part with $k + 1$ rows, and $r$ makes it $0$.

So *one* element of the ring, the determinant, tells whether the map is injective, and whether it is surjective.

| $\det A$ | $x \mapsto Ax$ | $\det A$ over the integers |
|---|---|---|
| has an inverse | is bijective | $1$ or $-1$ |
| $r\det A = 0$ for some $r \ne 0$ | is not injective | $0$ |
| neither | is injective, but not surjective | all others, such as $5$ |

Exactly one of the three holds. Over a field the last line is empty.

::live lin-det/own-lattice show=clock

:::pause
Why is the map not surjective if $\det A$ has no inverse?
+++
Let $e_j$ again have $1$ in the place $j$ and $0$ elsewhere. If the map is surjective, there are columns $b_j$ with $Ab_j = e_j$. They form a matrix $B$ with $AB = 1$. So $\det A \cdot \det B = 1$, and $\det A$ has an inverse.
:::

:::atom lin.exterior.surjective-injective | Surjective maps are injective
Let $R$ be a commutative ring, and $A$ an $n$ by $n$ matrix over $R$. If the map $x \mapsto Ax$ from $R^n$ to $R^n$ is surjective, then it is injective.
:::

:::atom lin.exterior.false-injective-surjective | Are injective maps surjective?
If $x \mapsto Ax$ from $R^n$ to $R^n$ is injective, then it is surjective.
:::

The first is true: such a map is in the first line of the table. It was used [to count the elements of a basis](/read/dev.mod.free.rank.how-many). The second is false in general, although it is true over a field. The opening of this page shows it. Each solution is the only one, but four of five right sides have none.

::drills zero

## When vectors form a basis

Now a question about vectors. Let $V$ be a module over $R$ with a basis $b_1, \dots, b_n$, and $1 \ne 0$ in $R$. When do $n$ other vectors form a basis? We ask [a volume][^volume].

[^volume]: A function of $n$ vectors of $V$ with values in $R$ that is linear in each and $0$ if two of them are equal. [All volumes on $V$ are multiples of one](/read/dev.lin.det.unique.twenty-seven-terms), and exactly one of them is $1$ at a given basis.

:::atom lin.volume.units | Volumes that measure bases
Let $\omega$ be the volume on $V$ with $\omega(b_1, \dots, b_n) = 1$.

(a) Vectors $v_1, \dots, v_n$ form a basis of $V$ if and only if $\omega(v_1, \dots, v_n)$ is invertible in $R$.

(b) If a volume is invertible at one basis with $n$ elements, it is so at all of them. For any two such volumes there is exactly one invertible $u \in R$ that carries the first to the second.
:::

For (a) let $X$ be the matrix of the coordinates of the $v_j$. Then $\omega(v_1, \dots, v_n) = \det X$. If the $v_j$ form a basis, the $b_j$ can be expressed by them, and the coefficients form the inverse of $X$. Conversely, let $X$ have an inverse. Then the $b_j$ can be expressed by the $v_j$. And if $\sum c_jv_j = 0$, then $Xc = 0$, so $c = 0$.

For (b), every volume is $c\,\omega$ with $c \in R$. Its value at a basis is $c$ times an invertible element. So it is invertible at one basis exactly if $c$ is invertible, and then it is so at all of them. From $c\,\omega$ to $c'\omega$ leads the factor $c'c^{-1}$, and no other.

So over the integers $(3, 1)$ and $(1, 2)$ are not a basis of $\mathbb{Z}^2$, although they are independent, and although there are two of them.

Look at (b) once more. Let us call a volume a *unit of volume* if it is invertible at the bases. After one unit was chosen, the others are matched with the invertible elements of $R$. But none is better than another, and only the factor from one to another has a meaning without a choice. Such a set is called [a torsor](/read/dev.grp.actions.torsor.points-without-origin). The points of a line on which nobody has marked a zero are another one: there the difference of two points has a meaning, and here the quotient of two units.

*Over the real numbers* the invertible elements fall into two kinds, positive and negative. Take two bases of a real space of dimension $n \ge 1$, each in a fixed order. They have [the same *orientation*][^hands] if some volume other than $0$ has the same sign on both. Then every volume other than $0$ has the same sign on both. So the bases fall into exactly two classes, and $b_1$ and $-b_1$, with the same other vectors, are in different ones. Mathematics can say whether two bases are of the same kind. It cannot say which kind is "right-handed". For this somebody has to show a hand.

[^hands]: In the plane: is the second vector reached from the first by a turn to the left or to the right, through less than half a circle? A mirror exchanges the two kinds, and a turn does not.

::drills bases

:::write whole-proof proof | One element decides
Let $A$ be an $n$ by $n$ matrix over a commutative ring $R$, $n \ge 1$. Let $C$ be the matrix for which the $i$th entry of $Cb$ is the determinant of $A$ with column $i$ replaced by $b$, for every column $b$. Prove without looking back:

(a) $CA = (\det A)\,1$.

(b) If $\det A$ has an inverse in $R$, then $x \mapsto Ax$ is injective.

(c) If $x \mapsto Ax$ is surjective, then $\det A$ has an inverse. So then the map is injective.
+++ hint
(a) What is $C a_j$ for a column $a_j$ of $A$? (c) Which columns $b$ should one try to reach?
+++
(a) The $j$th column of $CA$ is $Ca_j$. Its $i$th entry is the determinant of $A$ with column $i$ replaced by $a_j$. For $i = j$ this is $\det A$. For $i \ne j$ two columns are equal, and it is $0$.

(b) Let $Ax = 0$. Then $(\det A)\,x = CAx = 0$. Multiply by the inverse of $\det A$: $x = 0$. A linear map that sends only $0$ to $0$ is injective.

(c) Choose $b_j$ with $Ab_j = e_j$, and let $B$ be the matrix with the columns $b_j$. Then $AB = 1$, so $\det A \cdot \det B = 1$. So $\det A$ has an inverse, and (b) applies.
:::

:::recall guess
This was your guess about the share of the right sides:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Put the right side into column $i$. The determinant is then $\det A$ times the $i$th unknown. Nobody has to divide.
- So a square matrix over a commutative ring has an inverse exactly if its determinant has one.
- It sends some nonzero column to $0$ exactly if $r\det A = 0$ for some $r \ne 0$. Over a field one of the two holds. Over the integers there is a third case: injective, but not surjective.
- Choose a volume that is $1$ at one basis. Then vectors, as many as a basis has, form a basis exactly if their volume is invertible. Any two such units of volume differ by exactly one invertible factor.
:::

## Problems

::problem x.lin.volume.neighbours

:::write empty-parallelogram proof | An empty parallelogram
Let $v$ and $w$ be vectors in the plane with whole coordinates, and let $D = \det(v, w) \ne 0$. The parallelogram consists of the points $sv + tw$ with $0 \le s \le 1$ and $0 \le t \le 1$. Call a point *whole* if both its coordinates are whole numbers.

(a) Let $D = \pm1$. Show that the parallelogram contains no whole points except its four corners.

(b) Show the converse: if it contains no other whole points, then $D = \pm1$.

(c) Such a parallelogram can be very long. Find one with $D = 1$ that has a side longer than $1000$.

(d) Let $a$ and $b$ be whole numbers. When is there a parallelogram as in (a) with the side $(a, b)$?
+++ hint
(a) Which $s$ and $t$ belong to a whole point? (b) Take any whole point $sv + tw$, and subtract whole multiples of $v$ and $w$. (d) $\det\big((a, b), (c, d)\big) = ad - bc$.
+++
(a) Let $sv + tw = p$ be whole. As in the opening, $sD = \det(p, w)$ and $tD = \det(v, p)$ are whole numbers. As $D = \pm1$, $s$ and $t$ are whole. In the parallelogram they are $0$ or $1$, and these are the corners.

(b) Since $D \ne 0$, $v$ and $w$ are a basis of the plane. Let $p$ be any whole point, $p = sv + tw$ with real $s$ and $t$. Subtract the whole multiples of $v$ and $w$ with the largest whole numbers $\le s$ and $\le t$. This leaves a whole point $s'v + t'w$ with $0 \le s' < 1$ and $0 \le t' < 1$. It lies in the parallelogram, so it is a corner, and as $s', t' < 1$ it is $0$. So $s$ and $t$ were whole. This means that $v$ and $w$ form a basis of $\mathbb{Z}^2$. So $D$ is invertible in $\mathbb{Z}$, and $D = \pm1$.

(c) For example $v = (1000, 1)$ and $w = (999, 1)$, with $D = 1000 - 999 = 1$. The parallelogram is long and extremely thin.

(d) Exactly if $a$ and $b$ have no common divisor other than $\pm1$. A common divisor of $a$ and $b$ divides $ad - bc$, so it divides $\pm1$. Conversely, if $\pm1$ are the only common divisors, there are whole numbers $c, d$ with $ad - bc = 1$, by [the theorem on sums of multiples](/read/dev.nt.division.linear-equation.reached-from-two).
:::
