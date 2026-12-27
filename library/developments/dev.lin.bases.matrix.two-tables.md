---
id: dev.lin.bases.matrix.two-tables
title: What does a matrix know about a map?
status: draft
commission: the reading "matrix-two-bases" of the inquiry "basis" in docs/proposals/levels (issue 1297)
checks: dev.lin.bases.matrix.two-tables/checks/
mathematics: dev.lin.bases.matrix.two-tables/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Hold a mirror to the plane, along [the line through $(0, 0)$ and $(1, 2)$][^mirror]. Where does the point $(1, 0)$ go?

[^mirror]: ![mirror]
  The mirror, and what it does to three vectors. The light points are sent to the dark ones.

Hardly anybody guesses it: to $(-\tfrac35, \tfrac45)$. And $(0, 1)$ goes to $(\tfrac45, \tfrac35)$. Four strange numbers. The reflection is linear, so with them one can calculate the image of every point.

Now ask for two other vectors. The vector $u = (1, 2)$ lies on the mirror and stays where it is. The vector $w = (2, -1)$ is perpendicular to the mirror and goes to $-w$. That is all: one vector stays, one changes its sign. In terms of $u$ and $w$ the reflection is described by the numbers $1$ and $-1$.

It is the same map both times.

:::write guess line
What do the two descriptions have in common, and what is different? How could one get from the easy one to the other? Guess in one line.
:::

## How to write a map down

Let $V$ and $Y$ have finite [bases](/read/dev.lin.bases.basis.one-name), $b_1, \dots, b_n$ in $V$ and $c_1, \dots, c_m$ in $Y$. A linear map $T : V \to Y$ is decided by [the images of the basis vectors](/read/dev.lin.bases.maps.any-values). And each image $T(b_j)$ is a vector in $Y$, which has coordinates. So finitely many numbers decide the map. Write them in a table.

:::atom lin.bases.matrix | The matrix of a linear map
The *matrix* of $T$ with respect to the bases $b$ and $c$ has in its $j$-th column the coordinates of $T(b_j)$ in the basis $c$. It has $m$ rows and $n$ columns. We write $[T]_{c,b}$ for it, with the basis of the target first, and $[v]_b$ for the column of the coordinates of $v$ in the basis $b$.
:::

:::aloud
$[T]_{c,b}$ | the matrix of T, from b to c
$[v]_b$ | v in the basis b, or: the coordinates of v in b
:::

So for the reflection, with $E$ for the standard basis $(1, 0), (0, 1)$ and $B$ for the basis $u, w$, taken on both sides (a number in front of a table multiplies every entry):

$$\begin{aligned} [T]_{E,E} &= \tfrac15 \begin{pmatrix} -3 & 4 \\ 4 & 3 \end{pmatrix} , \\[4pt] [T]_{B,B} &= \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} . \end{aligned}$$

How does one calculate an image from the table? If $v = \sum a_j b_j$, then $T(v) = \sum a_j T(b_j)$. So take the columns, multiply each by the coordinate that belongs to it, and add. This is what *matrix times column* means:

$$[T(v)]_c = [T]_{c,b}\,[v]_b .$$

For example the point $(5, 0)$ goes to $(-3, 4)$, which is $5$ times the first column.

::drills columns

## Why are matrices multiplied like that?

You may know the rule for the product of two matrices, and you may have found it odd. Let us not take it as given. Let us ask what we *want*.

First apply $T : V \to Y$, and then $S : Y \to Z$. The result $S \circ T$ is linear. What is its matrix? The $j$-th column must hold the coordinates of $S(T(b_j))$. Now $T(b_j)$ has the $j$-th column of the matrix of $T$ for its coordinates. So we have to multiply the matrix of $S$ with this column.

We *call* the result the product: *the $j$-th column of $AB$ is $A$ times the $j$-th column of $B$*. If $a_{ik}$ and $b_{kj}$ are the entries of $A$ and $B$, then the entry of $AB$ in row $i$ and column $j$ is $\sum_k a_{ik} b_{kj}$, and this is [the usual rule][^rows].

[^rows]: One can read it by rows as well: the $i$-th row of $AB$ is a combination of the rows of $B$, with the numbers in the $i$-th row of $A$. This is how [row operations](/read/dev.lin.pivot.unique.same-form) become products.

:::atom lin.bases.matrix-laws | Calculating with matrices is calculating with maps
Let $V$, $Y$, $Z$ have finite bases $b$, $c$, $d$.

- $[T(v)]_c = [T]_{c,b}\,[v]_b$ for every linear $T : V \to Y$ and every $v$.
- Every table of scalars with the right size is the matrix of exactly one linear map, and sums and multiples of maps have the sums and multiples of the matrices.
- $[S \circ T]_{d,b} = [S]_{d,c}\,[T]_{c,b}$ for linear maps $T : V \to Y$ and $S : Y \to Z$.
- $T$ is an isomorphism if and only if its matrix has an *inverse*, a matrix whose products with it on both sides are identity matrices.
:::

The *identity matrix* has $1$ on the diagonal, from the upper left to the lower right, and $0$ elsewhere. It is the matrix of the map that changes nothing. The first and the third law we have just seen. The second holds because one may choose the images of a basis freely, and because one adds and multiplies vectors through their coordinates. The last one follows from the third: a map with an inverse gives matrices with product $1$, and an inverse matrix is the matrix of an inverse map.

Some laws are now free of charge. Is $(AB)C = A(BC)$? Yes, because for maps both sides mean: first $C$, then $B$, then $A$. Is $AB = BA$? Not in general, because for maps the order can matter.

:::pause
The turn by the angle $\alpha$ about $(0, 0)$ is linear, since it carries a parallelogram to a parallelogram, and a multiple of a vector to the same multiple of its image. It sends $(1, 0)$ to $(\cos\alpha, \sin\alpha)$ and $(0, 1)$ to $(-\sin\alpha, \cos\alpha)$. First turn by $\beta$, then by $\alpha$. Write this in two ways, as matrices. What do you find?
+++
The two turns together are the turn by $\alpha + \beta$. Compare the first columns. For the turn by $\alpha + \beta$ it is $(\cos(\alpha + \beta), \sin(\alpha + \beta))$. For the product it is

$$\begin{pmatrix} \cos\alpha & -\sin\alpha \\ \sin\alpha & \cos\alpha \end{pmatrix} \begin{pmatrix} \cos\beta \\ \sin\beta \end{pmatrix} .$$

So $\cos(\alpha + \beta) = \cos\alpha\cos\beta - \sin\alpha\sin\beta$, and $\sin(\alpha + \beta) = \sin\alpha\cos\beta + \cos\alpha\sin\beta$. Two formulas that many learn by heart are one product of matrices.
:::

::drills products

## From one basis to another

Back to the mirror. We know the easy table and want the other. A detour helps:

*Write the vector in the basis $u, w$. There reflect it. Then write the result in the standard basis again.*

We call $u, w$ the new basis and the standard basis the old one. For the way between the two we need a matrix that translates names. Let $P$ have [the *new* basis vectors, written in *old* coordinates][^square], as its columns:

[^square]: ![square]
  Two ways from the lower left to the lower right, with the same result. Here $A$ is the matrix of the map in the old basis.

$$P = \begin{pmatrix} 1 & 2 \\ 2 & -1 \end{pmatrix} .$$

What does $P$ do to a column of coordinates? If $v = a\,u + a'\,w$, then $P$ makes of $(a, a')$ the column $a\,(1, 2) + a'\,(2, -1)$, and this is $v$ in old coordinates. So $P$ turns *new names into old names*. That may be surprising, since its columns are the new vectors. But so it must be, for the new name of $u$ is $(1, 0)$, and $P$ sends it to the old name $(1, 2)$. The way back has a matrix too, the inverse $P^{-1}$. It turns old names into new ones.

:::aloud
$P^{-1}$ | P inverse
$P^{-1}AP$ | P inverse A P
:::

:::atom lin.bases.change | Changing the bases
Let $b$ and $b'$ be finite bases of $V$, and let the columns of $P$ be the coordinates of the $b'_j$ in the basis $b$. In the same way let the columns of $Q$ be the coordinates of the $c'_i$ in $c$, for two finite bases $c$ and $c'$ of $Y$.

- $P$ is invertible, and $[v]_b = P\,[v]_{b'}$ for every $v$.
- $[T]_{c',b'} = Q^{-1}\,[T]_{c,b}\,P$ for every linear $T : V \to Y$.
- If $V = Y$, and the same basis is used on both sides, then $[T]_{b',b'} = P^{-1}\,[T]_{b,b}\,P$.
:::

Read the last formula from the right, like maps: from new names to old names, then the map in old coordinates, then back to new names. For the mirror we want the old table from the new one, so we multiply by $P$ on the left and by $P^{-1}$ on the right: $[T]_{E,E} = P\,[T]_{B,B}\,P^{-1}$. Here $P \cdot P = \begin{pmatrix} 5 & 0 \\ 0 & 5 \end{pmatrix}$, so $P^{-1} = \tfrac15 P$, and

$$\begin{aligned} [T]_{E,E} &= \tfrac15 \begin{pmatrix} 1 & 2 \\ 2 & -1 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} \begin{pmatrix} 1 & 2 \\ 2 & -1 \end{pmatrix} \\[4pt] &= \tfrac15 \begin{pmatrix} -3 & 4 \\ 4 & 3 \end{pmatrix} . \end{aligned}$$

There are the four strange numbers. Nobody had to guess them.

::live lin-bases/own-basis

::drills change

## What belongs to the map?

From now on let the map go from a space to itself, and let us use the same basis on both sides. If two tables describe the same map, then what one reads in a table may say something about the map, or only about the choice of the basis. How can one tell?

That there are zeros off the diagonal belongs to the basis: the mirror has such a table and one without zeros. But who reflects twice is back at the beginning: $T \circ T = 1$, where $1$ is the map that changes nothing. So in *every* basis the square of the matrix must be the identity matrix. Calculate it for the strange numbers, and it is.

In general, let $A' = P^{-1}AP$. Then $A'A' = P^{-1}A\,PP^{-1}\,AP = P^{-1}A^2P$. So if $A^2 = 0$, then $A'^2 = 0$, and if $A^2 = A$, then $A'^2 = A'$. *What can be said with the map alone holds in every basis.*

::live lin-bases/own-basis show=square

We can choose the basis. How simple can the matrix become? For the mirror we found a table with zeros off the diagonal. Perhaps one can always do as well, or better, with only $0$ and $1$ on the diagonal.

:::atom lin.bases.false-one-basis | Is one good basis enough?
Let $V$ have a finite basis, and let $T : V \to V$ be linear. Then there is a basis $b$ of $V$ such that $[T]_{b,b}$ has only the entries $0$ and $1$, and only $0$ off the diagonal.
:::

:::pause
This is false, and already the mirror shows it. A matrix of this kind is equal to its square, and the square of the mirror's matrix is the identity matrix. So the mirror would leave every vector where it is. But suppose that we allow *any* numbers on the diagonal. Can $T(x, y) = (y, 0)$ be written like this in some basis?
+++
No. We have $T \circ T = 0$. So in every basis the square of the matrix is $0$. If the matrix has only zeros off the diagonal, its square has the squares of the diagonal entries on the diagonal. So all of them are $0$, and the matrix is $0$. But $T$ is not the zero map.
:::

If we give up the same basis on both sides and allow [two different ones][^rank], it is easy: for this $T$ take $(0, 1), (1, 0)$ in the source and $(1, 0), (0, 1)$ in the target. Then the first vector goes to the first, and the second goes to $0$. With one basis for both ends the question is deeper, and [much mathematics came from it][^eigen].

[^rank]: With two bases that suit it, every linear map between spaces with finite bases gets a table with some ones on the diagonal, perhaps none, and zeros elsewhere. Then [only the number of the ones](/inquiry/rank) is left.

[^eigen]: One looks for vectors, not $0$, that are only multiplied by a number, like $u$ by $1$ and $w$ by $-1$. [What they tell](/inquiry/invariant) is asked elsewhere.

::drills belongs

## No basis is the first

Let $V$ have a basis $b$ of $n$ vectors. Take an invertible matrix $P$ with $n$ rows. The vectors whose coordinates in $b$ are the columns of $P$ are again a basis, since an isomorphism sends a basis to a basis. And from $b$ to any other basis of $n$ vectors, in a fixed order, there is exactly one such $P$. So [the bases of a space lie among themselves][^torsor] as points do in the plane, or days in time. From each to each there is one step, and in general none of them is marked as the beginning. Let $K$ be the field of the scalars. The space $K^n$ has a standard basis, because its vectors are given as lists. The plane $x + y + z = 0$ in space comes with none.

[^torsor]: The word for this is *torsor*, here [for the group of the invertible matrices](/atom/grp.linear.ordered-bases-are-a-torsor). (There a matrix acts on the vectors of $K^n$ from the left. Here $P$ combines the vectors of a basis.) Compare [points without an origin](/read/dev.grp.actions.torsor.points-without-origin).

This also counts them. The bases of $K^n$ with $n$ vectors in a fixed order are as many as the invertible matrices with $n$ rows, for the columns of such a matrix are a basis, and every basis stands in the columns of one.

::drills count

:::write whole-proof proof | Why the formulas are as they are
Let $V$ and $Y$ have finite bases $b$ and $c$. Prove without looking back that $[T(v)]_c = [T]_{c,b}\,[v]_b$ for every linear map $T : V \to Y$ and every $v$. Conclude that $[S \circ T]_{d,b} = [S]_{d,c}\,[T]_{c,b}$ for a linear map $S$ from $Y$ to a space with the finite basis $d$. Then let $b'$ be another basis of $V$, let $P$ have the coordinates of the $b'_j$ in $b$ as columns, and let $V = Y$. Prove that $[T]_{b',b'} = P^{-1}\,[T]_{b,b}\,P$.
+++ hint
Compare columns. The $j$-th column of a matrix $A$ is $A$ times the column that has $1$ at the place $j$ and $0$ elsewhere.
+++ hint
For the last part: $P$ is the matrix of the map that changes nothing, with $b'$ in the source and $b$ in the target.
+++
Let $v = \sum a_j b_j$. Then $T(v) = \sum a_j T(b_j)$, and since taking coordinates is linear, $[T(v)]_c = \sum a_j\,[T(b_j)]_c$. This is the sum of the columns of $[T]_{c,b}$, each multiplied by the coordinate $a_j$, that is, $[T]_{c,b}\,[v]_b$.

The $j$-th column of $[S \circ T]_{d,b}$ is $[S(T(b_j))]_d$. By the first part this is $[S]_{d,c}\,[T(b_j)]_c$, which is $[S]_{d,c}$ times the $j$-th column of $[T]_{c,b}$. That is the $j$-th column of the product.

Let $1$ be the map of $V$ that changes nothing. Its matrix $[1]_{b,b'}$ has the columns $[b'_j]_b$, so it is $P$. By the second part $[1]_{b',b}\,P = [1]_{b',b'}$ and $P\,[1]_{b',b} = [1]_{b,b}$, and both are identity matrices. So $P^{-1} = [1]_{b',b}$. Now $T = 1 \circ T \circ 1$, and the second part gives $[T]_{b',b'} = [1]_{b',b}\,[T]_{b,b}\,[1]_{b,b'} = P^{-1}\,[T]_{b,b}\,P$.
:::

:::recall guess
This was your guess about the two descriptions:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The columns of a matrix hold the coordinates of the images of the basis vectors.
- Matrices are multiplied as they are because maps are applied one after the other.
- The matrix with the new vectors as columns turns new names into old names.
- A matrix belongs to a map *and* to the bases. For a map of a space to itself, with one basis on both sides, what can be said with the map alone holds in every basis.
- Look for a basis in which the map does something simple, work there, and come back.
:::

## Problems

:::write two-mirrors proof | Two mirrors
Let two mirrors stand along two lines through $0$ in the plane, and let $\alpha$ and $\beta$ be the angles by which one turns the direction of $(1, 0)$ counterclockwise to reach them. First reflect in the second mirror, the one with the angle $\beta$, and then in the first.

(a) Show that the reflection in the first mirror has the matrix $\begin{pmatrix} \cos 2\alpha & \sin 2\alpha \\ \sin 2\alpha & -\cos 2\alpha \end{pmatrix}$ in the standard basis.

(b) What are the two reflections together?

(c) Does it matter which one comes first?
+++ hint
For (a): reflecting in a line is turning the line onto the direction of $(1, 0)$, reflecting there, and turning back.
+++
(a) Let $R_\alpha$ be the matrix of the turn by $\alpha$, and let $D = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ be the reflection in the line in the direction of $(1, 0)$. Turn the mirror into this line, reflect, and turn back: $R_\alpha D R_{-\alpha}$. Now $D R_{-\alpha} = R_\alpha D$, as one sees by multiplying out. So the matrix is $R_\alpha R_\alpha D = R_{2\alpha} D$, which is the matrix in question.

(b) The two together are $R_{2\alpha} D\,R_{2\beta} D = R_{2\alpha} R_{-2\beta}\,D D = R_{2(\alpha - \beta)}$, since $DD$ is the identity matrix. So two reflections are a turn, by twice the angle from the second mirror to the first.

(c) In the other order one gets the turn by $2(\beta - \alpha)$, which goes the other way. The two are the same only if the turn by $4(\alpha - \beta)$ is the identity. This happens if the mirrors are equal or perpendicular, and in no other case.
:::

:::write fibonacci-far proof | Far out in the Fibonacci numbers
Let $F_0 = 0$, $F_1 = 1$ and $F_{n+2} = F_{n+1} + F_n$.

(a) Let $T$ be the map that sends a pair $(F_{n+1}, F_n)$ to the next pair $(F_{n+2}, F_{n+1})$. There is exactly one linear map of the plane that does this, since $(1, 0)$ and $(1, 1)$ are such pairs and form a basis. What is its matrix $A$ in the standard basis? Show that for $n \ge 1$ the matrix $A^n$ has the entries $F_{n+1}, F_n$ in its first row and $F_n, F_{n-1}$ in its second.

(b) Use $A^{m+n} = A^m A^n$ to find a formula for $F_{m+n}$. What does it say for $m = n$?

(c) Show that fewer than twenty multiplications of matrices are enough to find $F_{1000}$.
+++ hint
$A^{1000}$ is the square of $A^{500}$.
+++
(a) $T(x, y) = (x + y, x)$, so $A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$. For $n = 1$ the claim is true, since $F_2 = F_1 = 1$ and $F_0 = 0$. The columns of $A \cdot A^n$ are the images of the columns of $A^n$ under $T$: the pair $(F_{n+1}, F_n)$ goes to $(F_{n+2}, F_{n+1})$, and $(F_n, F_{n-1})$ to $(F_{n+1}, F_n)$. So the claim holds for $n + 1$.

(b) Compare the entry in the first row and the second column. For $m, n \ge 1$ this gives $F_{m+n} = F_{m+1}F_n + F_m F_{n-1}$. For $m = n$ it says $F_{2n} = F_n\,(F_{n+1} + F_{n-1})$. So $F_n$ divides $F_{2n}$.

(c) By squaring one gets $A^2, A^4, A^8, \dots, A^{512}$ with nine multiplications. Now $1000 = 512 + 256 + 128 + 64 + 32 + 8$, so five more give $A^{1000}$, which makes fourteen. With the rule of the Fibonacci numbers one needs almost a thousand additions.
:::
