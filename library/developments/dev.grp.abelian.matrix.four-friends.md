---
id: dev.grp.abelian.matrix.four-friends
title: How does a matrix describe an abelian group?
status: draft
commission: the reading "how-matrix-describe-abelian-group" of the inquiry "fg-abelian" in docs/proposals/levels/designs/fg-abelian.yaml
mathematics: dev.grp.abelian.matrix.four-friends/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Four friends sit at a table and have coins. Debts are allowed. In a move one of them gives one coin to each of the three others, or takes one coin from each of them.

Anna has four coins and the others have none. Can Berta get all four? And if Anna has three coins and the others none, can Berta get all three?

::live grp-abelian/coins

:::write guess short
Which of the two is possible? If you do not succeed, find something about the four numbers that no move changes.
:::

## What no move changes

With four coins it is easy. Anna gives one coin to each, and everybody has one. Then Berta takes one from each.

With three coins one tries for a while. In each move one number changes by three and the others by one, and this leaves a trace.

:::pause
Look at the four changes in a move. What do they have in common modulo $4$?
+++
Whoever gives has three coins less, and the others have one more. The remainders of $-3$ and $1$ modulo $4$ are the same. So a move adds the same number to all four modulo $4$, and the difference of any two of the four numbers keeps its remainder.
:::

At the beginning Anna's number minus Berta's is $3$. At the end it should be $-3$, and $-3$ has the remainder $1$. So Berta cannot get three coins.

:::recall guess
Four coins can be handed over, and three cannot. The total stays the same, and so do the differences modulo $4$.
:::

Have we now found everything that no move changes? This is a different sort of question. So far one obstacle was enough. Now we want to know that where there is no such obstacle there is a way.

Let two positions have the same total and the same differences modulo $4$. In the first one let Anna give as often as is needed for her number to have the remainder that it has in the second one. Then all four numbers agree modulo $4$ with those of the second position. What is missing are packets of four coins, and packets of four can be handed on, as we have seen. So there is a way.

For a given total, how many classes of positions are there? The numbers of Anna, Berta and Carla minus that of Dora have $4 \cdot 4 \cdot 4$ possible remainders. But [their sum is the total modulo $4$][^sixteen]. So two of them can be chosen, and the third is determined. There are $16$ classes.

[^sixteen]: If the numbers are $a, b, c, d$, then $(a - d) + (b - d) + (c - d) = (a + b + c + d) - 4d$. And $16$ is also the number of trees that one can draw on four given points. This is no accident. Draw a line between any two friends who know each other. If everybody is connected with everybody along such lines, the number of classes for a given total is [the number of trees made of these lines that reach all friends](/atom/grp.sums.coins).

## Positions as a quotient

We had luck with this argument. What does one do if some of the friends do not know each other? Let us look for the structure behind it.

A position is a vector in $\mathbb{Z}^4$. A move adds one of the vectors

$$\begin{pmatrix} -3 & 1 & 1 & 1 \\ 1 & -3 & 1 & 1 \\ 1 & 1 & -3 & 1 \\ 1 & 1 & 1 & -3 \end{pmatrix}$$

or subtracts it. Here each row is a move. So the moves together add an arbitrary element of the subgroup $R$ that the rows generate. Two positions can be changed into each other exactly if they lie in the same coset of $R$. The classes that we have counted are the elements of the quotient group $\mathbb{Z}^4 / R$.

:::atom grp.abelian.relation-matrix | Generators and relations
Let $A$ be a matrix of whole numbers with $m$ rows and $n$ columns, and let $R(A)$ be the subgroup of $\mathbb{Z}^n$ that its rows generate. The quotient $\mathbb{Z}^n / R(A)$ is *the abelian group with $n$ generators and the relations given by the rows of $A$*. Its generators are the classes $x_1, \dots, x_n$ of the unit vectors, and a row $(a_1, \dots, a_n)$ stands for the relation $a_1x_1 + \cdots + a_nx_n = 0$.
:::

Every abelian group $G$ with finitely many generators $g_1, \dots, g_n$ arises in this way. The homomorphism that sends $(c_1, \dots, c_n)$ to $c_1g_1 + \cdots + c_ng_n$ maps $\mathbb{Z}^n$ onto $G$, so [$G$ is a quotient of $\mathbb{Z}^n$][^quotient]. And [the kernel has a basis with at most $n$ elements][^lattice]. Write this basis as the rows of a matrix. (If the kernel is $\{0\}$, take one row of zeros.)

[^quotient]: A homomorphism onto $G$ with the kernel $R$ gives an isomorphism from $\mathbb{Z}^n / R$ to $G$. [More about this](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel).

[^lattice]: Every subgroup of $\mathbb{Z}^n$ has a basis with at most $n$ elements. [More about this](/read/dev.grp.abelian.lattices.one-point-in-three).

So whoever can read the matrices knows all these groups.

If the matrix is diagonal, reading is easy. For the rows $(4, 0, 0)$, $(0, 6, 0)$ and three generators the relations are $4x_1 = 0$ and $6x_2 = 0$. One can divide entry by entry, and the group is $C_4 \times C_6 \times \mathbb{Z}$, where $C_n$ is the cyclic group with $n$ elements. So we want to make every matrix diagonal, without changing the group.

## Allowed and forbidden

Which changes leave the group as it is? [As with linear equations](/read/dev.lin.pivot.unique.same-form) one may exchange two rows, change the sign of a row, and add a multiple of one row to another one. The rows then generate the same subgroup $R$. With columns one may do the same. This is a change of the generators. If one adds, for example, twice the first column to the second, the relation $a_1x_1 + a_2x_2 = 0$ becomes $a_1y_1 + (a_2 + 2a_1)y_2 = 0$ with $y_2 = x_2$ and $y_1 = x_1 - 2x_2$. The new elements generate the same group, since $x_1 = y_1 + 2y_2$.

:::pause
In a matrix with real entries one may also multiply a row by $\frac12$. What happens to the group if one does this to the row $(2, 0)$ and the row $(0, 3)$, and then divides the second row by $3$?
+++
The first matrix describes $C_2 \times C_3$ with six elements. At the end there are the rows $(1, 0)$ and $(0, 1)$, and they describe the trivial group. A group with six elements has disappeared.
:::

So we allow only operations that can be undone with whole numbers. All of them together multiply $A$ by matrices from the left and from the right that have an inverse with whole entries. Is this enough to get to a diagonal?

:::pause yes
Take the diagonal matrix with $4$ and $6$. Is there an allowed way from it to an entry that is smaller than $4$ and not $0$?
+++
Yes. Add the second row to the first. Then the first row is $(4, 6)$. Subtract the first column from the second. Now it is $(4, 2)$. This is the first step of the algorithm of Euclid.
:::

So one gets the rows $(4, 2)$ and $(0, 6)$. The $2$ divides all entries, and so it can clear its row and its column. What remains is the diagonal $2, 12$. So $C_4 \times C_6$ is [isomorphic to $C_2 \times C_{12}$][^two-lists]. And a diagonal alone is not the end yet, because two different diagonals can belong to the same group. Each entry should divide the next one.

[^two-lists]: Cut into powers of primes both are $C_4 \times C_2 \times C_3$. In the form in which each number divides the next [the list is determined by the group](/read/dev.grp.abelian.two-lists.counting-solutions).

:::atom grp.abelian.smith-normal-form | Every matrix has a diagonal form
Every matrix of whole numbers can be changed by finitely many allowed operations on rows and columns into a matrix with $d_1, d_2, \dots, d_r \ge 1$ on the diagonal and $0$ everywhere else, where $d_1 \mid d_2 \mid \cdots \mid d_r$ and $r \ge 0$.
:::

:::atom grp.abelian.smith-normal-form.proof-smallest-entry-to-the-corner | The smallest entry
If all entries are $0$, nothing is to be done. Otherwise look at all matrices that can be reached. Choose one that has an entry $\mu \neq 0$ with the smallest absolute value that occurs in any of them. Bring this entry to the upper left corner and make it positive.

Then $\mu$ divides each entry of the first row. For if one subtracts the first column $q$ times from another one, one can bring the remainder of an entry modulo $\mu$ to the first row. If it were not $0$, it would be smaller than $\mu$. In the same way $\mu$ divides the first column. So one can clear the first row and the first column.

Then $\mu$ also divides every other entry $c$. For if one adds the row of $c$ to the first row, $\mu$ stays in the corner, and $c$ stands in the first row. We have just seen that $\mu$ divides it then.

So put $d_1 = \mu$ and go on with the smaller matrix without the first row and the first column. Its entries stay divisible by $d_1$, whatever one does.
:::

::live grp-abelian/reduce

::drills reduce

## The friends once more

For the four friends subtract the first row from the others, and then add all columns to the first one. This leaves

$$\begin{pmatrix} 0 & 1 & 1 & 1 \\ 0 & -4 & 0 & 0 \\ 0 & 0 & -4 & 0 \\ 0 & 0 & 0 & -4 \end{pmatrix} .$$

:::pause
Bring this to the diagonal form. Which group is $\mathbb{Z}^4 / R$?
+++
Subtract the second column from the third and the fourth. The first row is then $(0, 1, 0, 0)$, and the second is $(0, -4, 4, 4)$. Add four times the first row to the second, and then the third and the fourth. Now the second row is $0$. There remain $1$, $-4$ and $-4$, each alone in its row and its column. So the diagonal form is $1, 4, 4, 0$, and the group is isomorphic to $C_4 \times C_4 \times \mathbb{Z}$.
:::

[The factor $\mathbb{Z}$ is the total][^total], and the $16$ elements of $C_4 \times C_4$ are the classes with the total $0$. For a class of finite order has the total $0$, since a multiple of it has. And the total is a homomorphism onto $\mathbb{Z}$, which sends the classes of $C_4 \times C_4$ to $0$. So on the factor $\mathbb{Z}$ it takes every value, each of them once, and no other class has the total $0$. We have found the $16$ classes without any luck.

[^total]: ![table]
  Anna, Berta, Carla and Dora, who all know each other. The classes for a given total are a shifted copy of $C_4 \times C_4$.

:::atom grp.abelian.finitely-generated-structure | All abelian groups with finitely many generators
Let $G$ be an abelian group with finitely many generators. Then
$$G \cong \mathbb{Z}^s \times C_{d_1} \times \cdots \times C_{d_r}$$
with $s, r \ge 0$ and $1 < d_1 \mid d_2 \mid \cdots \mid d_r$. The numbers $s$, $r$ and $d_1, \dots, d_r$ are determined by $G$.
:::

That there are such numbers we have just seen: write $G$ as a quotient of $\mathbb{Z}^n$, make the matrix diagonal, and leave out the entries $1$. For each column without an entry on the diagonal there is a factor $\mathbb{Z}$.

:::atom grp.abelian.finitely-generated-invariants-unique.proof-torsion-and-rank | Why they are determined
An isomorphism carries elements of finite order to elements of finite order. In $\mathbb{Z}^s \times C_{d_1} \times \cdots \times C_{d_r}$ they are the elements whose part in $\mathbb{Z}^s$ is $0$. So the finite group $C_{d_1} \times \cdots \times C_{d_r}$ is determined up to isomorphism, and with it the numbers $d_i$. If one divides by the elements of finite order, $\mathbb{Z}^s$ is left. Modulo the doubles it has $2^s$ classes, so $s$ is determined too.
:::

So there is no other way to the diagonal with a different result. One can choose the steps freely. It also does not matter whether [the relations are written as rows or as columns][^transpose], if there are as many relations as generators.

[^transpose]: The operations on rows of $A$ are operations on columns of the transpose $A^T$, and the other way round. So a square matrix and its transpose have the same diagonal form, and the two quotients are isomorphic.

Where does the description end? At groups for which finitely many generators are not enough. The rational numbers with addition have no element of finite order except $0$. So one could expect something like $\mathbb{Z}^s$. But any two rational numbers $\frac ab$ and $\frac cd$ other than $0$ have a common multiple other than $0$, for $bc \cdot \frac ab = ac = ad \cdot \frac cd$. So a basis could have only one element $q$, and $\frac q2$ is no whole multiple of $q$.

::drills groups

:::write whole-proof proof | The heart of the proof, from memory
Let $A$ be a matrix of whole numbers that is not $0$. Among all matrices that can be reached from $A$ by the allowed operations choose one that has an entry $\mu > 0$ in the upper left corner, such that no reachable matrix has an entry other than $0$ with a smaller absolute value. Prove that $\mu$ divides all entries of this matrix.
+++
*First row.* Let $b$ stand in the first row, in another column. Write $b = q\mu + \rho$ with $0 \le \rho < \mu$. If one subtracts the first column $q$ times from the column of $b$, then $\rho$ stands in the place of $b$. By the choice of $\mu$ we get $\rho = 0$. So $\mu$ divides $b$.

*First column.* The same with rows in place of columns.

*Other entries.* Let $c$ stand in the row $i \ge 2$ and the column $j \ge 2$. As $\mu$ divides the first entry of the row $i$, one can subtract a multiple of the first row from it, so that the first entry becomes $0$. In the place of $c$ there is then $c' = c - k b$, where $b$ is the entry of the first row in the column $j$. Add this new row to the first row. In the corner there is still $\mu$, and in the column $j$ there is $b + c'$. By the first part, applied to this matrix, $\mu$ divides $b + c'$. As $\mu$ divides $b$, it divides $c'$ and so $c$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An abelian group with $n$ generators is $\mathbb{Z}^n$ divided by a subgroup, and the rows of a matrix generate this subgroup.
- One may add multiples of rows and columns to others, exchange them and change signs. One may not divide.
- The smallest entry that can be reached divides everything. So one gets a diagonal in which each entry divides the next.
- From it one reads the group: a cyclic factor for each entry, where $1$ gives nothing, and a factor $\mathbb{Z}$ for each column without an entry.
:::

## Problems

:::write missing-edge proof | Two friends who do not know each other
Four friends $1, 2, 3, 4$ have coins. All know each other, except that $1$ and $2$ do not. In a move one of them gives one coin to everybody they know, or takes one coin from each of these.

(a) Find the group $\mathbb{Z}^4$ divided by the moves.

(b) One friend has $c \ge 1$ coins and the others have none. For which $c$ can another friend get all of them? The answer depends on the two friends.
+++ hint
In (a) both the rows and the columns add up to $0$. So the last row and the last column can be cleared at once.
+++ hint
In (b) look for whole numbers $f_1, f_2, f_3$ and $f_4 = 0$ such that $f_1c_1 + f_2c_2 + f_3c_3 + f_4c_4$ does not change modulo $8$.
+++
(a) If each friend takes, the rows are
$$\begin{pmatrix} 2 & 0 & -1 & -1 \\ 0 & 2 & -1 & -1 \\ -1 & -1 & 3 & -1 \\ -1 & -1 & -1 & 3 \end{pmatrix} .$$
Add all rows to the last one and all columns to the last one. Then both are $0$. In the remaining matrix with three rows subtract the first row from the second, and add it three times to the third. The rows are now $(2, 0, -1)$, $(-2, 2, 0)$ and $(5, -1, 0)$. The $-1$ in the first row clears this row. In the other two rows add the third one twice to the second. This gives $(8, 0)$ and $(5, -1)$, and the $-1$ clears its row. So the diagonal form is $1, 1, 8, 0$, and the group is isomorphic to $C_8 \times \mathbb{Z}$.

(b) Let $f = c_1 + 5c_2 + 2c_3$. On the four rows it has the values $0$, $8$, $0$ and $-8$. So a move changes neither $f$ modulo $8$ nor the total. The vector $(1, 0, 0, -1)$ has the total $0$ and $f = 1$. In $C_8 \times \mathbb{Z}$ the classes with the total $0$ are the eight elements of finite order. So the multiples of the class of $(1, 0, 0, -1)$, which have eight different values of $f$, are all of them. So two positions can be changed into each other exactly if they have the same total and the same $f$ modulo $8$.

One coin of the friends $1, 2, 3, 4$ counts $1, 5, 2, 0$ in $f$. So $c$ coins can go from one friend to another exactly if $8$ divides $c$ times the difference. For the friends $1$ and $2$ the difference is $4$, and $c$ must be even. For $3$ and $4$ it is $2$, and $c$ must be divisible by $4$. For the other four pairs it is odd, and $c$ must be divisible by $8$.
:::

:::write ring proof | Friends in a ring
Now $n \ge 3$ friends sit in a ring, and in a move one of them gives one coin to each of the two neighbours, or takes one from each. One friend has $c$ coins and the others have none. Show that all coins can come to the friend $s$ seats further on, where $1 \le s < n$, if and only if $n$ divides $cs$. You may use that the number of classes for a given total is the number of trees that connect all friends along the ring.
+++ hint
Number the seats and multiply the coins of the friend $i$ by $i$. This is a lever.
+++
Let $f = 1 \cdot c_1 + 2 \cdot c_2 + \cdots + n \cdot c_n$ modulo $n$. If the friend $i$ gives, $f$ changes by $(i - 1) + (i + 1) - 2i = 0$. Between the seats $n$ and $1$ this is true as well, because the numbers of the seats count only modulo $n$. So $f$ and the total do not change. If all coins go $s$ seats further, $f$ changes by $cs$. So $n$ must divide $cs$.

For the other direction look at the classes with the total $0$. They form a group, and $f$ is a homomorphism from it to $\mathbb{Z}/n$. It is onto, because $-1$ at the seat $1$ and $1$ at the seat $2$ give the value $1$. A tree that connects all is the ring without one of its $n$ edges. So there are $n$ classes with the total $0$, and $f$ is an isomorphism. The difference of the two positions has the total $0$, and if $n$ divides $cs$, its value is $0$. So it lies in the trivial class.
:::

:::write three-relations short | Three relations
An abelian group has the generators $x, y$ and the relations $4x + 6y = 0$, $6x + 4y = 0$ and $2x - 8y = 0$. Which group is it?
+++
The rows are $(4, 6)$, $(6, 4)$ and $(2, -8)$. Subtract the third row twice from the first and three times from the second. This gives $(0, 22)$, $(0, 28)$ and $(2, -8)$. The $2$ clears its row. The numbers $22$ and $28$ in one column can be reduced to their greatest common divisor $2$. So the diagonal form is $2, 2$, and the group is $C_2 \times C_2$.
:::
