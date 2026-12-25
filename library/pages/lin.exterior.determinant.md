---
id: lin.exterior.determinant
status: draft
reading:
  - id: dev.lin.det.sign.two-squares
    says: Why an area must have a sign if areas are to add up.
  - id: dev.lin.det.unique.twenty-seven-terms
    says: Why the formula has one term for each permutation, and why there is only one such function up to a factor.
  - id: dev.lin.det.maps.same-factor
    says: Why a linear map multiplies all volumes by the same number, and why the rule for products follows.
  - id: dev.lin.det.division.one-in-five
    says: What the determinant says when the entries are whole numbers, or come from another ring in which one cannot divide.
  - id: dev.lin.det.clever.seventy-seven-years
    says: How one calculates a determinant without the long sum.
says: |-
  Let $A = (a_{ij})$ be an $n$ by $n$ matrix with entries in a commutative ring. Its *determinant* is
  $$\det A = \sum_{\sigma} \operatorname{sgn}(\sigma)\; a_{\sigma(1)1}\, a_{\sigma(2)2} \cdots a_{\sigma(n)n} .$$
  There is one term for each permutation $\sigma$ of $1, \dots, n$, that is, for each way to choose one entry from each column so that no two stand in the same row. The sign is $+$ if $\sigma$ is made of an even number of exchanges, and $-$ if it is made of an odd number.

  For $n = 2$ this is $a_{11} a_{22} - a_{21} a_{12}$.
needs: 'What a *matrix* is and how matrices are multiplied. What a *permutation* is, and that the number of exchanges of two things from which it can be made is always even or always odd. A *commutative ring* is a set of numbers in which one
  can add, subtract and multiply, such as the whole numbers. Every field is one. The unit columns $e_1, \dots, e_n$ are the columns of the matrix $I$ with $1$ on the diagonal and $0$ elsewhere.'
techniques:
  - name: Do not use the sum
    says: 'Adding a multiple of one column to another changes nothing, and the same holds for rows. Make zeros until the matrix is triangular. Then the determinant is the product of the diagonal.'
  - atom: lin.exterior.characterised
    name: Check three properties
    says: 'To show that some expression in the columns is the determinant, show that it is linear in each column, that it is $0$ when two columns are equal, and that it is $1$ for the unit columns.'
  - name: Read it as a polynomial
    says: 'With letters as entries the determinant is a polynomial with whole numbers as coefficients. An identity between such polynomials that holds for all real numbers holds in every commutative ring.'
neighbours:
  same:
    items:
      - atom: lin.exterior.characterised
        name: The function of $n$ columns with the three properties
        says: 'Linear in each column, $0$ for two equal columns, and $1$ for the unit columns. There is exactly one.'
      - atom: lin.volume.scaling
        name: The factor by which a map multiplies volumes
        says: 'Here no basis and no matrix is needed. So matrices of the same map in different bases have the same determinant.'
  stronger:
    items:
      - atom: lin.exterior.cauchy-binet
        name: Products of matrices that are not square
        says: '$\det(AB)$ is a sum of products of smaller determinants. For square matrices one term is left.'
  weaker:
    items:
      - name: Triangular matrices
        says: 'Every term but one contains a $0$. The product of the diagonal remains.'
  elsewhere:
    items:
      - name: Volume in $\mathbb{R}^n$
        how: the absolute value, over the real numbers
        says: 'The linear map with the matrix $A$ multiplies all volumes by $|\det A|$. The sign tells whether the map turns a right hand into a left hand.'
      - name: Substitution in an integral
        how: a linear map in place of a curved one, near each point
        says: 'If the variables of an integral are changed, the absolute value of the determinant of the derivative appears as a factor.'
  confused:
    items:
      - atom: lin.exterior.permanent
        name: The permanent
        says: 'The same sum with all signs $+$. It counts, but it is not $0$ for equal columns, and it does not respect products.'
      - name: A linear function of the matrix
        says: 'It is linear in each *column*, not in the whole matrix. $\det(2A) = 2^n \det A$, and $\det(A + B)$ is in general not $\det A + \det B$.'
      - name: A number that says how close a matrix is to one without an inverse
        says: 'It does not. $\tfrac{1}{10} I$ of size $100$ has the determinant $10^{-100}$, and its inverse is simply $10\,I$.'
  next:
    items:
      - atom: lin.exterior.multiplicative
        name: $\det(AB) = \det A \cdot \det B$
        says: Volumes are multiplied when one map follows another.
      - atom: lin.volume.invertible
        name: When a matrix can be inverted
        says: 'Exactly when its determinant can be inverted in the ring. Over a field: when it is not $0$.'
      - atom: lin.invariant.roots
        name: Eigenvalues
        says: 'They are the numbers $\lambda$ with $\det(\lambda I - A) = 0$.'
---

## How large is the field?

:::note
![fieldwalk]
*Walking round.* The marks have the coordinates $(1, 1)$, $(5, 2)$, $(4, 5)$ and $(2, 4)$. The origin $O$ lies outside the field. The triangles that $O$ forms with the two light sides are counted with $-$, the other two with $+$.
:::

You walk once round a field with straight sides and note the coordinates of each corner: $(1, 1)$, $(5, 2)$, $(4, 5)$, $(2, 4)$, and back to $(1, 1)$. You have not measured a single length or angle. What is the area?

For each side, from $(x, y)$ to $(x', y')$, calculate $x y' - x' y$:

$$\begin{aligned} 1 \cdot 2 - 5 \cdot 1 &= -3 , \\ 5 \cdot 5 - 4 \cdot 2 &= 17 , \\ 4 \cdot 4 - 2 \cdot 5 &= 6 , \\ 2 \cdot 1 - 1 \cdot 4 &= -2 . \end{aligned}$$

The sum is $18$, and the area is half of it, $9$. This works for every field with straight sides, however crooked, if its border does not cross itself and one walks with the field on the left.

Why? $x y' - x' y$ is, up to its sign, the area of the parallelogram with the sides $(x, y)$ and $(x', y')$. So half of it is the triangle between $O$ and one side of the field. The sign is $+$ if $O$ lies on the left of the side as one walks, and $-$ if it lies on the right. Sides on the far side of the field add too much, and the near sides take away what was too much. If $O$ is moved, all four numbers change, but not their sum.

:::claim walk | The origin does not matter
For points $P = (x, y)$ and $Q = (x', y')$ let $[P, Q] = x y' - x' y$. For any points $P_1, \dots, P_n$ and any shift $c$, the sum $[P_1, P_2] + [P_2, P_3] + \dots + [P_n, P_1]$ is the same as for $P_1 + c, \dots, P_n + c$. If a path round $P_1, \dots, P_n$ is cut in two by a line from $P_1$ to $P_k$, the sums for the two parts add up to the sum for the whole.
+++
$[P + c, Q + c] = [P, Q] + [P, c] + [c, Q] + [c, c]$. Here $[c, c] = 0$ and $[c, Q] = -[Q, c]$. So each corner $P_i$ gives $[P_i, c]$ once with $+$, for the side that begins there, and once with $-$, for the side that ends there.

In the two parts the cut is walked once in each direction, and $[P_1, P_k] + [P_k, P_1] = 0$.
:::

So one may cut the field into triangles, and move $O$ into a corner of each. Then the sum is twice the area of the triangle.

The proof used very little: $[P, Q]$ is linear in $P$ and in $Q$, and $[c, c] = 0$. These two properties are what one wants in space too, and in $n$ dimensions. The long sum in the definition is what they lead to.

::drills see

## How one uses it

Nobody adds up the $n!$ terms if it can be avoided. One uses the properties.

| What one does to the matrix | What happens to the determinant |
| --- | --- |
| add a multiple of a column to another column | nothing |
| exchange two columns | it changes its sign |
| multiply one column by $c$ | it is multiplied by $c$ |
| multiply the whole $n$ by $n$ matrix by $c$ | it is multiplied by $c^n$ |
| mirror the matrix in its diagonal | nothing. So all this holds for rows as well |
| one matrix times another | the determinants are multiplied |

*Is there an answer?* For a system of $n$ linear equations with $n$ unknowns over a field, the determinant of the coefficients decides whether there is exactly one solution for every right side.

*Is it a whole number?* The formula uses no division. So a matrix with whole entries has a whole determinant. If it is $1$ or $-1$, the inverse has whole entries too, and in no other case.

*Is it zero?* The terms show it at a glance if the matrix has many zeros. Can one choose an entry that is not $0$ from each column, no two in the same row? If not, the determinant is $0$.

:::pause
Every entry of a $3$ by $3$ matrix is $1$ or $-1$. Which values can the determinant have?
+++
There are six terms, each $1$ or $-1$. So the determinant is an even number between $-6$ and $6$. Add the first column to the second and to the third. In these two columns all entries are now $0$, $2$ or $-2$. So the determinant can be divided by $4$, and only $-4$, $0$ and $4$ are left. All three occur: $0$ for equal columns, $4$ for $\begin{pmatrix} 1 & 1 & 1 \\ -1 & 1 & 1 \\ -1 & -1 & 1 \end{pmatrix}$, and $-4$ if two columns of it are exchanged.
:::

::drills use

## Why this is the right definition

:::write guess-sign line
The sum with all signs $+$ looks simpler. What would be lost? Guess in one line.
:::

The formula looks as if somebody had invented it. But nobody has a choice. Suppose that $f$ is a function of $n$ columns, linear in each of them, and $0$ if two columns are equal. Write each column as a combination of the unit columns, and multiply out. All terms in which a unit column occurs twice are $0$. In the others the unit columns stand in some order $e_{\sigma(1)}, \dots, e_{\sigma(n)}$. Exchanges bring them into the usual order, and each exchange changes the sign. So [$f(A) = \det A \cdot f(I)$](/atom/lin.exterior.characterised).

The signs are not decoration. They are what makes the function $0$ for equal columns.

:::claim one-rule | One function cannot do it with other signs
Let $K$ be a field, $n \ge 1$, and let $c$ give a number $c(\sigma) \in K$ to each permutation of $1, \dots, n$. Suppose that $F(A) = \sum_\sigma c(\sigma)\, a_{\sigma(1)1} \cdots a_{\sigma(n)n}$ satisfies $F(AB) = F(A)\,F(B)$ for all $n$ by $n$ matrices. Then $F$ is $0$ everywhere, or $F = \det$.
+++
$F(I)F(A) = F(A)$. So if $F$ is not $0$ everywhere, $F(I) = 1$.

Let $A$ have two equal columns, the $i$-th and the $j$-th. Let $E$ be $I$ with an additional $-1$ in row $i$ and column $j$. Then $AE$ is $A$ with the $i$-th column taken away from the $j$-th. It has a column of zeros, so $F(A)F(E) = F(AE) = 0$. And $F(E) = F(I) = 1$, because in the sum for $E$ only the diagonal gives a term that is not $0$. So $F(A) = 0$.

So $F$ is linear in each column, $0$ for equal columns, and $1$ for $I$. There is only one such function.
:::

Now change the words of the definition, one at a time.

| If … | then |
| --- | --- |
| all signs are $+$ | one gets the [permanent](/atom/lin.exterior.permanent). It counts, but it does not respect products for $n \ge 2$, unless $1 + 1 = 0$ |
| only the diagonal and the slanting lines parallel to it, in both directions, are used for $n = 4$ | one has $8$ of the $24$ terms, and not the determinant. The trick works for $n = 3$, where these are all $6$ terms |
| the ring is not commutative | the product depends on the order of the factors, and the rules above fail |
| the matrix is not square | there is no such sum. One can take the determinants of its square parts |

::drills rules

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write lattice-triangle proof | No triangle with equal sides on squared paper
The corners of a triangle lie on the crossings of squared paper, so all their coordinates are whole numbers. Show that its area is a whole number or half of one. Conclude that its three sides cannot all be equal. You may use that a triangle with equal sides $s$ has the area $\tfrac{\sqrt 3}{4} s^2$, and that $\sqrt 3$ is not a fraction.
+++ hint
Move one corner to $(0, 0)$.
+++ hint
What do you know about $s^2$?
+++
Move the triangle by a whole number of squares in both directions, so that one corner is $(0, 0)$. The others are $(a, b)$ and $(c, d)$ with whole numbers. The area is $\tfrac12 |ad - bc|$, half of a whole number.

Suppose that all sides are equal to $s$. Then $s^2 = a^2 + b^2$ is a whole number, and it is not $0$. So $\sqrt 3 = 4 \cdot \text{area} / s^2$ would be a fraction.
:::

:::write zeros-block proof | Too many zeros
In a $5$ by $5$ matrix all entries in the places where one of the rows $1, 2, 3$ meets one of the columns $1, 2, 3$ are $0$. Show that the determinant is $0$, whatever the other entries are. For which $r, s \ge 1$ is this true for an $n$ by $n$ matrix with $r$ rows and $s$ columns that meet only in zeros?
+++ hint
Look at one term of the sum. Where can its entries from the first three columns stand?
+++
A term takes one entry from each column, no two in the same row. For it to be different from $0$, the entries from the columns $1, 2, 3$ must stand in the rows $4$ and $5$. These are three entries in two rows, so two would stand in the same row. So every term is $0$.

In general the $s$ columns need $s$ different rows among the other $n - r$. If $s > n - r$, that is, if $r + s > n$, the determinant is always $0$. If $r + s \le n$, it need not be. Let the zeros stand in the first $r$ rows and the last $s$ columns, which one can reach by exchanging rows and columns. The matrix $I$ has zeros there, because row $i \le r$ and column $j > n - s \ge r$ are never equal. And its determinant is $1$.
:::

::problem x.lin.volume.neighbours
