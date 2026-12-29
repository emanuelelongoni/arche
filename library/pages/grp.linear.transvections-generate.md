---
id: grp.linear.transvections-generate
status: draft
reading:
  - id: dev.grp.linear.slides.turned-square
    says: Two arrows, and the only move is to add a multiple of one to the other. What can be reached, and which abelian groups can see a matrix.
says: |-
  Let $F$ be a field and $n \ge 1$. For $i \ne j$ let $E_{ij}(c)$ be the $n \times n$ matrix with ones on the diagonal, the number $c$ in row $i$ and column $j$, and zeros elsewhere.

  *Every $n \times n$ matrix of determinant $1$ over $F$ is a product of matrices $E_{ij}(c)$.*

  Conversely, every such product has the determinant $1$. For $n = 1$ there is no $E_{ij}(c)$, and the only matrix of determinant $1$ is the empty product.

  For every invertible matrix $A$ there are such products $P$ and $Q$ with $PAQ = \operatorname{diag}(1, \dots, 1, \det A)$.
needs: 'What a determinant is, and that $\det(AB) = \det A \cdot \det B$. From the left, $E_{ij}(c)$ adds $c$ times row $j$ to row $i$. From the right it adds $c$ times column $i$ to column $j$. The matrices $E_{ij}(c)$ are also called *elementary transvections*, and in the plane they are the *shears* along an axis.'
techniques:
  - name: Make a one, then clear with it
    says: 'If some entry is $1$, one can clear its row and its column by adding multiples. So the only question is how to get a $1$. Here one gets it with the help of a second row, and not by multiplying a row by a number.'
  - name: Bring it back to a fixed place, and go on with less
    says: 'If the moves are enough to carry any vector to any other, then one corrects a matrix until it fixes one chosen vector. What is left is a matrix of a smaller size.'
  - name: Check it for the generators only
    says: 'A property that is kept by products and holds for the $E_{ij}(c)$ holds for all matrices of determinant $1$. And two homomorphisms that agree on them agree everywhere.'
neighbours:
  same:
    items:
      - name: The determinant tells which bases are joined
        says: 'Two invertible matrices $X$ and $Y$ of size at least two have the same determinant exactly if $Y$ arises from $X$ by adding multiples of columns to other columns.'
  weaker:
    items:
      - atom: grp.linear.row-reduction-in-gl
        name: Row reduction
        says: 'If one may also multiply a row by a number, one gets all invertible matrices.'
      - atom: grp.linear.transvection-properties
        name: Each of them has determinant one
        says: 'This is the easy direction.'
  elsewhere:
    items:
      - atom: grp.linear.sl2-over-the-integers
        name: Whole numbers
        how: the same statement, with another proof
        says: 'For matrices of size two with entries in $\mathbb{Z}$ it remains true. One may not divide, so the $1$ is found by Euclid''s algorithm.'
      - atom: grp.permutations.sign
        name: Exchanges and permutations
        how: only alike
        says: 'Every permutation is a product of exchanges of two things. There the generators are not all in the smaller group of the even permutations, but here they are.'
  confused:
    items:
      - atom: grp.linear.false-transvections-generate-gl
        name: Every invertible matrix is such a product
        says: 'No. The determinant of a product is $1$. The exchange of two columns has determinant $-1$. Over the field with two elements the statement is right, because every invertible matrix has determinant $1$ there.'
      - atom: grp.linear.false-product-of-transvections-is-a-transvection
        name: A product of two of them is again one of them
        says: 'No. For real numbers $E_{12}(1)E_{21}(1)$ fixes no vector other than $0$.'
  next:
    items:
      - atom: grp.linear.psl-simple
        name: Hardly any normal subgroups
        says: 'Up to the scalars in it, the group of the matrices of determinant one has no normal subgroup other than the two trivial ones, except for size two over the fields with two and three elements. In its proof these generators are the main tool.'
      - atom: grp.linear.sl-perfect
        name: Commutators
        says: 'Apart from two small cases each $E_{ij}(c)$ is a product of commutators. So every matrix of determinant one is.'
      - atom: grp.linear.transvections-conjugate
        name: They all look alike
        says: 'In another basis every $E_{ij}(c)$ with $c \ne 0$ looks like $E_{12}(1)$.'
---

## To turn a picture without losing a point

:::note
![threeshears]
*Three shears, one turn.* The rows are shifted, then the columns, then the rows once more. Every picture has the same number of small squares.
:::

A picture on a screen consists of small squares in rows and columns. You want to turn it by $30$ degrees. If you turn each square and round its place to the nearest square of the screen, some places get two squares, and others get none. The turned picture has holes.

But it is easy to *shift a row* by a whole number of squares. Nothing gets lost, and you can shift it back. The same holds for a column. Can one turn a picture by shifting rows and columns only?

If every row is shifted in proportion to its height, the plane is sheared. So the question is whether a turn is a product of shears along the two axes. Shears keep areas and the orientation, and so does a turn. The theorem says that nothing else is needed. And here it takes only three:

:::claim turn | A turn is three shears
For $-180^\circ < \alpha < 180^\circ$ let $t = \tan\frac{\alpha}{2}$. Then

$$\begin{pmatrix} \cos\alpha & -\sin\alpha \\ \sin\alpha & \cos\alpha \end{pmatrix} = \begin{pmatrix} 1 & -t \\ 0 & 1 \end{pmatrix}\begin{pmatrix} 1 & 0 \\ \sin\alpha & 1 \end{pmatrix}\begin{pmatrix} 1 & -t \\ 0 & 1 \end{pmatrix} .$$
+++
Write $s = \sin\alpha = 2\sin\frac{\alpha}{2}\cos\frac{\alpha}{2}$. Then $ts = 2\sin^2\frac{\alpha}{2} = 1 - \cos\alpha$. The product on the right is

$$\begin{pmatrix} 1 - ts & -t(2 - ts) \\ s & 1 - ts \end{pmatrix} .$$

On the diagonal stands $\cos\alpha$. And $t(2 - ts) = t(1 + \cos\alpha) = t \cdot 2\cos^2\frac{\alpha}{2} = \sin\alpha$.
:::

Now round in each of the three steps: shift every row by the nearest whole number. Each step moves the squares of the screen among themselves, and so does the whole. No hole is left. The places are not quite right, but they are nearly so.

:::claim round | Nearly right, and nothing lost
Let $|\alpha| \le 90^\circ$. If in each of the three shears the shift of every row or column is rounded to a nearest whole number, one gets a bijection of $\mathbb{Z}^2$ onto itself. It carries each point to a place that is at most $1$ too high or too low, and at most $\frac32$ too far to the left or right, compared with the true turn.
+++
A step has the form $(x, y) \mapsto (x + r(y),\ y)$ or $(x, y) \mapsto (x,\ y + r(x))$ with whole numbers $r$. The first is undone by $(x, y) \mapsto (x - r(y),\ y)$, and the second in the same way.

Let the three rounding errors be $\delta_1, \delta_2, \delta_3$, each of size at most $\frac12$. After the first step the error is $(\delta_1, 0)$. After the second it is $(\delta_1,\ s\delta_1 + \delta_2)$, and after the third $\bigl(\delta_1 - t(s\delta_1 + \delta_2) + \delta_3,\ s\delta_1 + \delta_2\bigr)$. Here $|s| \le 1$ and $|t| \le 1$. So the second entry has size at most $1$. The first is $\delta_1\cos\alpha - t\delta_2 + \delta_3$, because $1 - ts = \cos\alpha$. Its size is at most $\frac32$.
:::

:::pause
For $\alpha = 180^\circ$ the formula has no meaning, since $\tan 90^\circ$ does not exist. Is the half turn a product of shears nevertheless? How many do you need?
+++
Yes, by the theorem, because its determinant is $1$. For example, make two quarter turns with three shears each. Four shears are enough, and three are not. This is proved [further down](#how-many).
:::

::drills reach

## Two proofs

**Row by row.** Let $A$ be invertible, with at least two rows. The first column is not zero. If all its entries below the corner are zero, add the first row to the second. So there is an entry $b \ne 0$ in the first column and in some row $i \ge 2$. If $a$ stands in the corner, add $\frac{1 - a}{b}$ times row $i$ to the first row. Now $1$ stands in the corner. With it one clears the rest of the first column by rows, and the rest of the first row by columns:

$$\begin{pmatrix} 1 & 0 \\ 0 & A' \end{pmatrix} .$$

Go on with $A'$, as long as it has at least two rows. In the end $\operatorname{diag}(1, \dots, 1, d)$ is left. No step has changed the determinant, so $d = \det A$. If $\det A = 1$, then $PAQ = 1$ and $A = P^{-1}Q^{-1}$. The inverse of $E_{ij}(c)$ is $E_{ij}(-c)$, so this is a product of the kind we want.

**Vector by vector.** This proof uses shears in all directions. A *transvection* is a map $v \mapsto v + f(v)u$, where $u \ne 0$ is a vector and $f \ne 0$ a linear form with $f(u) = 0$. It adds multiples of the one vector $u$, and leaves the vectors with $f(v) = 0$ where they are.

Take two independent vectors $v$ and $w$. There is a linear form $f$ with $f(v) = 1$ and $f(w - v) = 0$. The transvection with $u = w - v$ sends $v$ to $v + (w - v) = w$. If $v$ and $w$ are not zero and dependent, go by a third vector outside their line. So at most two transvections send $v$ to $w$.

Let $g$ have determinant $1$. After at most two transvections, $ge_1$ is back at $e_1$. Then the matrix is

$$h = \begin{pmatrix} 1 & r \\ 0 & h' \end{pmatrix}, \qquad \det h' = 1 .$$

By induction $h'$ is a product of transvections, and the row $r$ can be removed by $E_{12}(c_2), \dots, E_{1n}(c_n)$. So $g$ is a product of transvections. To come to the matrices $E_{ij}(c)$, one shows that every transvection is a product of them. This is [the last step of the proof](/atom/grp.linear.transvections-generate.proof-move-a-vector-and-induct-on-dimension).

| | Row by row | Vector by vector |
|---|---|---|
| What is made simple | the matrix | the image of one vector |
| What it gives in addition | a normal form for all invertible matrices, and a method for calculating | any vector other than $0$ goes to any other, in at most two steps |
| What it needs of the basis | everything happens in coordinates | nothing, up to the last step |
| Where the same idea works | whole numbers, polynomials | groups that keep a product, where there are no free coordinates |

::proofs shears-generate

::drills walk

## How many?

For size two one can see exactly how long the products are. Write $E(c) = \begin{pmatrix} 1 & c \\ 0 & 1 \end{pmatrix}$ and $E'(c) = \begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix}$.

:::claim four | Four are enough, and three are not
Over a field $F$, every matrix of size two and determinant $1$ is a product of at most four matrices of the form $E(c)$ or $E'(c)$. If it is not diagonal, three are enough. A matrix $\begin{pmatrix} d & 0 \\ 0 & d^{-1} \end{pmatrix}$ with $d \ne 1$ is not a product of three.
+++
Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $ad - bc = 1$. If $c \ne 0$, then

$$A = E\Bigl(\frac{a - 1}{c}\Bigr)\,E'(c)\,E\Bigl(\frac{d - 1}{c}\Bigr) .$$

For the entries of the product are $1 + \frac{a - 1}{c}c = a$ and $c$ in the first column, $\frac{d - 1}{c}c + 1 = d$ below on the right, and the last entry is then right because the determinant is $1$. If $b \ne 0$, the same holds with the roles of rows and columns exchanged.

If $A$ is diagonal, $E'(1)A$ has the entry $a \ne 0$ below on the left. So it is a product of three, and $A$ of four.

Three are too few for a diagonal matrix with $d \ne 1$. Two neighbours of the same kind can be put together, so a product of at most three has the form $E(x)E'(y)E(z)$ or $E'(x)E(y)E'(z)$, where some of the numbers may be $0$. In the first the entry below on the left is $y$. If it is $0$, the product is $E(x + z)$, with ones on the diagonal. The second is the same with rows and columns exchanged.
:::

So a half turn takes four, since $-1 \ne 1$ for real numbers. And a turn by nearly $180$ degrees takes three, but two of them are very long, with $|t|$ as large as you like.

## What one gets for it

*It is enough to look at shears.* Do you want to know that all matrices of determinant $1$ keep the volume? It is enough to see it for a shear, and that is a matter of shifting layers. Do you want to lead a real matrix of determinant $1$ to the identity without leaving these matrices? Let the number $c$ in each factor $E_{ij}(c)$ go to $0$.

*A homomorphism from the group of the matrices of determinant $1$ is known by its values at shears.* And a homomorphism from the group of *all* invertible matrices to an abelian group sends every shear to the identity, if there are more than two numbers in the field. For $E_{ij}((d - 1)a)$ is the [commutator](/read/dev.grp.linear.slides.turned-square) of a diagonal matrix with the entry $d$ in place $i$ and ones elsewhere, and $E_{ij}(a)$.

:::pause
In the last sentence the diagonal matrix has the determinant $d$. So it does not lie in the group of the matrices of determinant $1$. What would you take instead, if you want to stay in this group? How many elements must the field have?
+++
For size two take $\operatorname{diag}(d, d^{-1})$. The commutator with $E(a)$ is $E((d^2 - 1)a)$. So one needs a $d$ other than $0$ with $d^2 \ne 1$. In the fields with two and three elements there is none. In every larger field there is one, since $d^2 = 1$ has at most two solutions. For larger sizes, a third row helps, and all fields will do.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.grp.linear.transvections.05

:::write volume proof | Volume without a determinant
Suppose somebody has a rule $\operatorname{vol}$ that gives a number $\operatorname{vol}(v_1, \dots, v_n)$ in a field $F$ for any $n$ vectors in $F^n$, where $n \ge 2$. It does not change if one adds a multiple of one of the vectors to another one. It is multiplied by $c$ if one of the vectors is multiplied by $c$. And $\operatorname{vol}(e_1, \dots, e_n) = 1$.

Show that $\operatorname{vol}(v_1, \dots, v_n)$ is the determinant of the matrix with the columns $v_1, \dots, v_n$.
+++ hint
If the matrix is invertible, bring it to the form $\operatorname{diag}(1, \dots, 1, d)$ by column moves only. If it is not, one column is a combination of the others.
+++
*The columns are independent.* Let $A$ be the matrix, $d = \det A$ and $D = \operatorname{diag}(1, \dots, 1, d)$. Then $D^{-1}A$ has determinant $1$, so it is a product $E$ of matrices $E_{ij}(c)$, and $A = DE$. So $A$ arises from $D$ by adding multiples of columns to other columns, which does not change $\operatorname{vol}$. The columns of $D$ are $e_1, \dots, e_{n-1}, de_n$. So $\operatorname{vol}(v_1, \dots, v_n) = d \cdot \operatorname{vol}(e_1, \dots, e_n) = d$.

*They are dependent.* Then some $v_j$ is a combination of the others. Subtract these multiples of the other vectors from $v_j$, one after the other. This does not change $\operatorname{vol}$, and now $0$ stands in place $j$. Since $0 = 0 \cdot 0$, the value is $0$ times itself, that is, $0$. The determinant is $0$, too.

*So the three rules leave only one possibility. That there is such a rule at all is a different matter, and it is what one proves when one constructs the determinant.*
:::

:::write two-steps proof | One step or two
Let $n \ge 2$ and let $v, w$ be different non-zero vectors of $F^n$. Show that a single transvection sends $v$ to $w$ if and only if $v$ and $w$ are linearly independent.
+++ hint
A transvection adds to $v$ a multiple of a vector $u$ with $f(u) = 0$. If $w = cv$, what is $u$ up to a factor?
+++
If they are independent, choose $f$ with $f(v) = 1$ and $f(w - v) = 0$, which is possible because $v$ and $w - v$ are independent, too. Then $x \mapsto x + f(x)(w - v)$ is a transvection that sends $v$ to $w$.

Let $w = cv$ with $c \ne 1$, and suppose that $v + f(v)u = cv$ with $f(u) = 0$. Then $f(v)u = (c - 1)v$ is not zero. So $f(v) \ne 0$, and $v$ is a multiple of $u$. Then $f(v)$ is a multiple of $f(u) = 0$, a contradiction. *A transvection moves nothing along its own line. This is why the vectors on one line need a detour.*
:::
