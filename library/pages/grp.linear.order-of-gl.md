---
id: grp.linear.order-of-gl
status: draft
reading:
  - id: dev.grp.linear.count.coin-tosses
    says: From tossed coins to the count, and why a large random matrix is invertible with a chance that does not tend to zero.
  - id: dev.grp.linear.commuting.three-lamps
    says: Counting the matrices that commute with a given one by counting vectors.
says: |-
  Let $F$ be a field with $q$ elements and $n \ge 1$. The number of invertible $n \times n$ matrices over $F$ is

  $$(q^n - 1)(q^n - q)(q^n - q^2) \cdots (q^n - q^{n-1}) .$$

  If one takes the factor $q^i$ out of $q^n - q^i$ each time, this becomes $q^{n(n-1)/2}(q^n - 1)(q^{n-1} - 1) \cdots (q - 1)$. If $q$ is a power of the prime $p$, then $q^{n(n-1)/2}$ is the largest power of $p$ that divides the number.
needs: 'What a *basis* is, and that a square matrix is invertible exactly if its columns are a basis. A field with $q$ elements exists exactly if $q$ is a power of a prime. If $q$ is itself a prime, the field consists of the remainders modulo $q$. The second proof uses that the size of an orbit times the number of elements that fix a point is the order of the group.'
techniques:
  - name: Choose one after the other, and ask what is forbidden
    says: 'Build the thing step by step. If the number of choices at each step does not depend on the earlier choices, the numbers are multiplied. Here the forbidden vectors form a span, and its size depends only on the number of vectors in it.'
  - name: Count something that the group moves in exactly one way
    says: 'If for every two things exactly one element of the group carries the first to the second, there are as many things as elements. For matrices the things are the ordered bases.'
  - name: Count one orbit, and go on with what fixes a point
    says: 'The order of the group is the size of an orbit times the number of elements that fix a point of it. What fixes the point is often a smaller group of the same kind.'
neighbours:
  same:
    items:
      - atom: grp.linear.ordered-bases-are-a-torsor
        name: Between two ordered bases there is exactly one matrix
        says: 'Together with the count of the ordered bases this is the theorem. It holds over every field, finite or not.'
  stronger:
    items:
      - atom: grp.linear.count-independent-tuples
        name: Independent lists of any length
        says: 'For lists of $k$ vectors one stops after $k$ factors. For $k = n$ the lists are the bases.'
      - atom: grp.invertible.share
        name: The share of the invertible matrices
        says: 'Divided by the number $q^{n^2}$ of all matrices, the count becomes $\bigl(1 - \frac1q\bigr) \cdots \bigl(1 - \frac1{q^n}\bigr)$. For a given $q$ it stays above a positive bound for all $n$.'
  weaker:
    items:
      - atom: grp.linear.order-of-sl
        name: Matrices of determinant one
        says: 'Every determinant other than $0$ belongs to equally many matrices. So one divides by $q - 1$.'
  elsewhere:
    items:
      - atom: grp.linear.aut-of-elementary-abelian
        name: Automorphisms of a group in which $p$ times every element is zero
        how: a case of this
        says: 'The finite abelian groups in which every element satisfies $px = 0$ are the spaces over the field with $p$ elements, and their automorphisms are the invertible matrices.'
      - name: The $n!$ orders of $n$ things
        how: only alike
        says: 'There one chooses one after the other, too, and each new thing has to avoid the $k$ old ones. Here each new vector has to avoid the $q^k$ vectors of a span.'
  confused:
    items:
      - atom: grp.linear.false-order-of-gl-without-the-power-of-q
        name: $(q^n - 1)(q^{n-1} - 1) \cdots (q - 1)$
        says: 'This leaves out the factor $q^{n(n-1)/2}$. For $n = q = 2$ it gives $3$, and there are $6$ matrices.'
      - name: The number of bases as sets
        says: 'If the order of the basis vectors does not count, one divides by $n!$. The matrices belong to *ordered* bases.'
  next:
    items:
      - atom: grp.linear.counting-subspaces
        name: How many subspaces there are
        says: 'Count the independent lists in the whole space, and divide by the number of ordered bases of one subspace.'
      - atom: grp.linear.conjugacy-classes-of-gl2
        name: The kinds of matrices of size two
        says: 'The size of each conjugacy class is the order of the group, divided by the number of matrices that commute with a matrix of the class.'
---

## How many frames of reference has a small world?

:::note
![nine]
*Nine places.* One way to give them names: the dark arrow is $(1, 0)$, the light one is $(0, 1)$.
:::

Think of a world with nine places, in rows of three. If you walk over the edge to the right, you come in again on the left, and the same up and down. One place is the origin. You want to give every place a pair of coordinates, each of them $0$, $1$ or $2$, such that walks are added by adding coordinates modulo $3$. In how many ways can this be done?

You decide where $(1, 0)$ is, and where $(0, 1)$ is. Then the rest follows. For $(1, 0)$ any of the eight other places will do. For $(0, 1)$ not the origin, not the place of $(1, 0)$, and also not the place that you reach by the double walk. So there are $8 \cdot 6 = 48$ ways.

Everyone who has chosen a way sees the same world in other coordinates, and to translate from one to another is to multiply by an invertible matrix modulo $3$. *So there are $48$ invertible $2 \times 2$ matrices modulo $3$, because there are $48$ ways to look at a world with nine places.*

| | $n = 1$ | $n = 2$ | $n = 3$ |
|---|---|---|---|
| $q = 2$ | $1$ | $6$ | $168$ |
| $q = 3$ | $2$ | $48$ | $11\,232$ |
| $q = 4$ | $3$ | $180$ | $181\,440$ |
| $q = 5$ | $4$ | $480$ | $1\,488\,000$ |

::drills count

## Two proofs

**Column by column.** The columns of an invertible matrix are a basis, written in some order, and each ordered basis is the list of columns of exactly one invertible matrix. If the first $i$ columns are chosen, and are independent, they span a space with $q^i$ vectors. The next column may be any vector outside. So there are $q^n - q^i$ choices for it, for $i = 0, 1, \dots, n - 1$.

**One vector and the rest.** Let the group of the invertible matrices move the vectors. It carries $e_1$ to each of the $q^n - 1$ vectors other than $0$. Which matrices fix $e_1$? Those with $e_1$ as the first column,

$$\begin{pmatrix} 1 & b \\ 0 & A \end{pmatrix},$$

where $A$ is an invertible matrix with $n - 1$ rows, and $b$ is any row of $n - 1$ numbers. So if $\gamma_n$ is the number of invertible matrices of size $n$, then

$$\gamma_n = (q^n - 1) \cdot q^{n-1} \cdot \gamma_{n-1} .$$

For $n = 1$ there are $q - 1$. Going down from $n$ to $1$ collects the factors $q^i - 1$ and the powers $q^{n-1}, q^{n-2}, \dots, q$.

:::pause
The first proof gives the factors $q^n - q^i$, and the second gives $q^{n-1}(q^n - 1)$ at the first step. Where is the row $b$ of the second proof in the first?
+++
The first proof chooses the second column outside the line of the first. Such a column has any entry in the first row, and the rest of it is not zero, if the first column is $e_1$. The free entries in the first row, one for each later column, are $b$. The first proof counts a column at a time, and the second first the whole top row.
:::

| | Column by column | One vector and the rest |
|---|---|---|
| What it counts | things that correspond to the matrices | an orbit, and then a smaller group |
| What it gives in addition | the number of independent lists of every length | which matrices fix a vector |
| Where it goes on | counting subspaces and flags | symmetry groups that are not given by a list of columns |

::proofs count-matrices

## What the number says

*The powers of $p$.* The matrices with ones on the diagonal, zeros below it and anything above it form a group. There are $n(n - 1)/2$ places above the diagonal, so it has $q^{n(n-1)/2}$ elements. The count says that this is the full power of $p$ in the order of all invertible matrices. So this group is a [Sylow $p$-subgroup](/atom/grp.sylow.counting).

:::claim parity | Every size gives an even number of matrices, with one exception
The number of invertible $n \times n$ matrices over a field with $q$ elements is odd only for $n = 1$ and even $q$.
+++
For $n = 1$ the number is $q - 1$, which is odd exactly for even $q$. Let $n \ge 2$. If $q$ is odd, $q^n - 1$ is even. If $q$ is even, $q^{n(n-1)/2}$ is even, for $n(n - 1)/2 \ge 1$.
:::

*Large fields.* For large $q$ nearly every matrix is invertible. The number of matrices that are not is about $q^{n^2 - 1}$, one factor $q$ less than the number of all. It is one condition on $n^2$ numbers, $\det = 0$.

:::claim one-condition | How many matrices are not invertible
Let $n \ge 1$, and let $N(q)$ be the number of $n \times n$ matrices over a field with $q$ elements that are not invertible. Then $\dfrac{N(q)}{q^{n^2 - 1}}$ tends to $1$ as $q$ runs through larger and larger powers of primes.
+++
The number of invertible matrices is $q^{n^2}\bigl(1 - \frac1q\bigr) \cdots \bigl(1 - \frac1{q^n}\bigr)$. Multiply out: the product is $1 - \frac1q$ plus finitely many terms $\pm q^{-k}$ with $k \ge 2$, and their number depends only on $n$. So $N(q) = q^{n^2}\bigl(\frac1q + r\bigr)$ with $q\,r \to 0$.
:::

::drills use

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write bases-as-sets proof | Without an order
Let $F$ be a field with $q$ elements.

(a) How many *sets* $\lbrace v, w \rbrace$ are a basis of $F^2$? Check your answer for $q = 2$ by a list.

(b) Show that for every prime power $q$ and every $n$ the number $n!$ divides $(q^n - 1)(q^n - q) \cdots (q^n - q^{n-1})$.
+++ hint
Each basis with $n$ elements can be put in order in $n!$ ways.
+++
(a) There are $(q^2 - 1)(q^2 - q)$ ordered bases, and each set belongs to two of them. So there are $\frac12 q(q - 1)^2(q + 1)$. For $q = 2$ these are $3$: any two of the three vectors $10, 01, 11$.

(b) The number of ordered bases of $F^n$ is the product. Put two of them into one class if they have the same vectors. Every class has $n!$ elements, because the vectors of a basis are different and any order of them is again a basis. So $n!$ divides the product. *No calculation with $q$ was needed. One can also read it like this: the matrices that permute the basis vectors form a subgroup with $n!$ elements.*
:::

:::write fixing-a-plane proof | What keeps a subspace
Let $0 < k < n$, and let $U$ be the span of $e_1, \dots, e_k$ in $F^n$, where $F$ has $q$ elements.

(a) How many invertible matrices map $U$ into itself?

(b) Use this to find the number of subspaces of dimension $k$ of $F^n$. Show that it is the same for $k$ and for $n - k$.
+++ hint
In blocks such a matrix has a zero block below the first $k$ columns.
+++
(a) The matrix is $\begin{pmatrix} A & B \\ 0 & D \end{pmatrix}$ with blocks of the sizes $k$ and $n - k$. It is invertible exactly if $A$ and $D$ are, for its determinant is $\det A \cdot \det D$. The block $B$ is free. With $\gamma_m$ for the number of invertible matrices of size $m$ there are $\gamma_k\,\gamma_{n-k}\,q^{k(n-k)}$ of them.

(b) The invertible matrices move the subspaces of dimension $k$. They carry $U$ to each of them, since a basis of $U$ and a basis of the other one can both be completed to a basis of $F^n$. An invertible matrix that maps $U$ into itself maps it onto itself. So there are

$$\frac{\gamma_n}{\gamma_k\,\gamma_{n-k}\,q^{k(n-k)}}$$

subspaces of dimension $k$. This does not change if $k$ and $n - k$ change places. For $n = 4$, $k = 2$ and $q = 2$ it is $\frac{20160}{6 \cdot 6 \cdot 16} = 35$.
:::
