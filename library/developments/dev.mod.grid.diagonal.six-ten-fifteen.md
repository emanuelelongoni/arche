---
id: dev.mod.grid.diagonal.six-ten-fifteen
title: How far does elimination get if it may not divide?
status: draft
commission: the reading "which-matrices-equivalent-over-integers" of the inquiry "pid-modules" in docs/proposals/levels/designs/pid-modules.yaml
mathematics: dev.mod.grid.diagonal.six-ten-fifteen/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the row

$$(6,\ 10,\ 15) .$$

You may add a whole multiple of one entry to another one, as often as you like, and nothing else. In particular you may not divide.

Look at the entries two at a time. $6$ and $10$ are even, $6$ and $15$ are multiples of $3$, and $10$ and $15$ are multiples of $5$. So as long as you work with two of them only, these two stay multiples of $2$, of $3$ or of $5$.

:::write guess line
Can a $1$ or a $-1$ ever appear in the row? Try it with a pencil.
:::

## Make what you cannot find

Subtract $6$ from the last entry, and then $10$. The row becomes $(6, 10, -1)$. Now the last entry clears the others. Add it six times to the first and ten times to the second, and

$$(0,\ 0,\ -1)$$

is left. [All three entries were needed][^needed] for this.

[^needed]: ![needed]
  Each two of the numbers share a prime number, and no prime is shared by all three.

In linear algebra elimination begins with any entry other than $0$, because every other entry is a multiple of it. Here we began with three entries of which none divides another one. *We did not find an entry that divides the others. We made one.*

Can one always do that, also in a matrix with many rows? And how simple does the matrix become?

## Rows and columns

A matrix $A$ writes down the system $Ax = b$. Operations on rows replace the equations by combinations of them, and operations on columns replace the unknowns. Over a field, if one may do both, [only the rank of $A$ is left](/read/dev.lin.rank.normal.sixteen-matrices). We want to know what is left over the integers.

There we may add a multiple of one row to another one, exchange two rows, and change the sign of a row, and the same with columns. We may not double a row, for this could not be undone. In general let $R$ be a commutative ring. A square matrix $P$ over $R$ is [*invertible over $R$*][^invertible] if it has an inverse whose entries lie in $R$. Two matrices $A$ and $B$ over $R$ of the same shape are called *equivalent* if

$$PAQ = B$$

with $P$ and $Q$ invertible over $R$. The matrix $P$ works on the rows of $A$ and $Q$ on the columns.

[^invertible]: This holds exactly if the determinant is a unit of $R$. For the integers the units are $1$ and $-1$, for the polynomials over a field they are the constants other than $0$. If $\det P$ is a unit, [the adjugate matrix](/atom/lin.exterior.adjugate), divided by it, is the inverse. Conversely $\det P \cdot \det P^{-1} = 1$.

## A matrix in the place of division

If a matrix is not $0$, exchange rows and columns until an entry $a \ne 0$ stands in the corner. Let $b$ be another entry of the first column. If $a$ divides $b$, then subtract $\frac ba$ times the first row, and $b$ is gone. What if it does not?

For integers one can divide with remainder, exchange the two rows, divide again, and so on, until the greatest common divisor stands in the corner. But this works in more rings. Let $R$ be a [principal ideal domain][^pid]. Then $a$ and $b$ have a greatest common divisor $d$, and it is a combination of them,

$$d = ua + vb$$

with $u$ and $v$ in $R$. Now do all in one step:

$$\begin{pmatrix} u & v \\ -\frac bd & \frac ad \end{pmatrix} \begin{pmatrix} a \\ b \end{pmatrix} = \begin{pmatrix} d \\ 0 \end{pmatrix} .$$

The two fractions are no fractions, for $d$ divides $a$ and $b$.

[^pid]: A commutative ring with $1 \ne 0$, without zero divisors, in which every ideal has one generator. The generator $d$ of the ideal of all $xa + yb$ divides $a$ and $b$ and is itself such a combination. [Why does one generator for every ideal make factorisation unique?](/read/dev.ring.factors.pid-unique.two-halves) In some of these rings [there is no division with remainder](/read/dev.ring.euclid.nineteen-principal.double-the-quotient), and then the matrix is all we have.

:::pause
Why is this matrix invertible over $R$? Write it down for $a = 6$ and $b = 10$.
+++
Its determinant is $\frac{ua + vb}d = 1$. For $6$ and $10$ take $2 = 2 \cdot 6 - 1 \cdot 10$. The matrix is $\begin{pmatrix} 2 & -1 \\ -5 & 3 \end{pmatrix}$, with the determinant $6 - 5 = 1$, and it sends the column $(6, 10)$ to $(2, 0)$.
:::

For an entry of the first row multiply in the same way from the right.

Does this come to an end? When we clear the first row, new entries may appear in the first column. But they cannot come back for ever. Every element of $R$ other than $0$ [has a number of prime factors][^factors], where a unit has none. If $a$ does not divide $b$, then $d$ is a divisor of $a$ that differs from $a$ by more than a unit. *So the corner loses a prime factor.* This can happen only finitely often. After that the corner divides all entries of its row and its column. Subtract, and they become $0$.

[^factors]: ![factors]
  The corner $60$ meets a $24$, then an $18$, then a $4$. Each time a greatest common divisor takes its place.

::drills one-step

## Diagonal is not enough

Cut off the first row and the first column, and go on with the rest. In the end the matrix is *diagonal*: only at the places $(1, 1), (2, 2), \dots$ may something other than $0$ stand. Is this the simplest form?

:::pause
The diagonal matrix with the entries $2$ and $3$ can be simplified further. How? (Add one row to the other.)
+++
$$\begin{aligned} \begin{pmatrix} 2 & 0 \\ 0 & 3 \end{pmatrix} &\to \begin{pmatrix} 2 & 3 \\ 0 & 3 \end{pmatrix} \to \begin{pmatrix} 2 & 1 \\ 0 & 3 \end{pmatrix} \\ &\to \begin{pmatrix} 0 & 1 \\ -6 & 3 \end{pmatrix} \to \begin{pmatrix} 0 & 1 \\ -6 & 0 \end{pmatrix} . \end{aligned}$$
Exchange the columns, and change the sign of the second row. The diagonal has the entries $1$ and $6$.
:::

So before we cut off the corner we ask for more. It should divide *every* entry of the matrix. Let its row and its column be cleared, and let $c$ be an entry of the rest that $a$ does not divide. Add the row of $c$ to the first row. Now $c$ is a neighbour of $a$, and the step with the greatest common divisor takes another prime factor from the corner. So this ends too.

When the corner divides everything, we may cut it off. The entries of the rest stay multiples of it, whatever we do with them afterwards, because all new entries are combinations of the old ones.

:::atom mod.pid.smith | A diagonal in which each entry divides the next
Let $R$ be a principal ideal domain. For every $m \times n$ matrix $A$ over $R$ there are matrices $P$ and $Q$, invertible over $R$, such that $PAQ$ is diagonal with entries $a_1, a_2, \dots$, and $a_i$ divides $a_{i+1}$ for all $i$.
:::

This is *Smith's normal form*. Over a field an entry other than $0$ divides everything, and with rows multiplied by suitable numbers nothing but ones and zeros is left. Over $R$ some entries may be $0$ as well, and then they are the last ones, because $0$ divides only $0$.

## What no operation can change

Now take two diagonals, $2, 2$ and $1, 4$. The two matrices have the same determinant. Can one be turned into the other?

:::pause
Look at both matrices modulo $2$.
+++
The first is $0$ modulo $2$. Then $PAQ$ is $0$ modulo $2$ too, for all $P$ and $Q$. The other matrix is not. So they are not equivalent.
:::

What we have used is this. The entries of $PAQ$ are combinations of the entries of $A$. So whatever divides all entries of $A$ divides all entries of $PAQ$, and since one can go back with $P^{-1}$ and $Q^{-1}$, also the other way round. *The greatest common divisor of all entries does not change.* In our example it is $2$ for one matrix and $1$ for the other. In the row $(6, 10, 15)$ it was $1$ from the beginning.

One number is not enough to know the whole diagonal. But the same idea works for determinants. A *$k \times k$ minor* of $A$ is the determinant of the matrix that one gets by choosing $k$ rows and $k$ columns. The rows of $PA$ are combinations of the rows of $A$, and [a determinant is linear in each row](/read/dev.lin.det.unique.twenty-seven-terms). So each $k \times k$ minor of $PA$ is a combination of $k \times k$ minors of $A$. For $AQ$ use the columns. So for each $k$ the greatest common divisor of all $k \times k$ minors stays the same, up to a unit.

:::pause
What is the greatest common divisor of the $k \times k$ minors of a diagonal matrix in which each entry $a_i$ divides the next?
+++
A $k \times k$ minor is $0$ or a product of $k$ entries of the diagonal with different places. The product $a_1a_2\cdots a_k$ is one of them, and it divides all others. So it is $a_1a_2\cdots a_k$.
:::

:::atom mod.pid.smith-unique | The minors know the diagonal
Let $R$ be a principal ideal domain and $A$ an $m \times n$ matrix over $R$. Let $PAQ$, with $P$ and $Q$ invertible over $R$, be diagonal with entries $a_1, a_2, \dots$, where $a_i$ divides $a_{i+1}$. For $1 \le k \le \min(m, n)$ the product $a_1a_2\cdots a_k$ is a greatest common divisor of all $k \times k$ minors of $A$.

So $A$ determines each $a_i$ up to a unit.
:::

For the last sentence divide the product for $k$ by the one for $k - 1$. This gives $a_k$, as long as the product for $k - 1$ is not $0$. If it is $0$, some entry before $a_k$ is $0$, and so is $a_k$.

One can now find the diagonal without a single operation. Take

$$A = \begin{pmatrix} 1 & 2 & 3 \\ 3 & 2 & 1 \end{pmatrix} .$$

The entries have the greatest common divisor $1$, and the three $2 \times 2$ minors are $-4$, $-8$, $-4$. So $a_1 = 1$ and $a_1a_2 = 4$. The diagonal is $1, 4$.

:::atom mod.grid.equivalent | Minors decide
Let $R$ be a principal ideal domain, and let $A$ and $B$ be two $m \times n$ matrices over $R$ with $m, n \ge 1$. They are equivalent if and only if, for every $k$ with $1 \le k \le \min(m, n)$, the $k \times k$ minors of $A$ and those of $B$ have the same greatest common divisor, up to a unit.
:::

For if these divisors agree, both matrices have the same diagonal, up to units. Units can be absorbed in $P$. So each of the matrices can be turned into the diagonal, and from there into the other one.

Below you can work on a matrix yourself. The greatest common divisors of its entries and of its $2 \times 2$ minors, if it has any, stand beside it, and nothing you do will move them.

::live mod-grid/moves

::drills minors

## Polynomials

All this holds for the ring $K[t]$ of the polynomials over a field $K$ as well. The operations may use polynomials as factors, and the units are the constants other than $0$. Compare

$$\begin{pmatrix} t & 0 \\ 0 & t \end{pmatrix} \qquad\text{and}\qquad \begin{pmatrix} t & 1 \\ 0 & t \end{pmatrix} .$$

:::pause
Find the diagonals of both. Are the matrices equivalent over $K[t]$?
+++
The first is already diagonal with $t, t$. In the second the entries have the greatest common divisor $1$, and the determinant is $t^2$. So its diagonal is $1, t^2$. They are not equivalent.
:::

Someone who knows operators will recognise the difference between two chains of length one and one chain of length two. [It is no accident][^leads].

[^leads]: The matrices are $tI - N$ for the operators $N = 0$ and, up to a sign, $N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. [When do two matrices describe the same operator?](/read/dev.mod.grid.similar.one-basis-or-two)

## Back to the row

Over a field every row other than $0$ is the first row of an invertible matrix. Over the integers $(2, 0)$ is not, for a matrix with this first row has an even determinant. And $(6, 10, 15)$?

:::pause
Let a row over a principal ideal domain be the first row of a matrix that is invertible over $R$. Show that its entries have no common divisors except units.
+++
Expand the determinant along the first row. A common divisor of the entries divides the determinant, and this is a unit.
:::

Conversely let $a = (a_1, \dots, a_n)$ have no common divisors except units. By the theorem on the diagonal $aQ = (c, 0, \dots, 0)$ with some $Q$ that is invertible over $R$. ([The matrix $P$][^absorbed] has size one here and is a unit, which we put into $c$.) The greatest common divisor has not changed, so $c$ is a unit. And $a = (c, 0, \dots, 0)\,Q^{-1}$ is $c$ times the first row of $Q^{-1}$. Multiply this row of $Q^{-1}$ by $c$, and the matrix that we wanted is found.

[^absorbed]: $PaQ = (a_1', 0, \dots, 0)$ with a unit $P$. So $aQ = (P^{-1}a_1', 0, \dots, 0)$.

:::atom x.mod.pid.extend-to-basis | Which rows can be completed?
A row $(a_1, \dots, a_n) \ne 0$ of integers is the first row of an integer matrix with the determinant $1$ or $-1$ if and only if the greatest common divisor of its entries is $1$. For example

$$\det \begin{pmatrix} 6 & 10 & 15 \\ 1 & 0 & 1 \\ 1 & -1 & 0 \end{pmatrix} = 1 .$$
:::

:::recall guess
The row began with three numbers of which any two are kept apart from $1$ by a prime number. All three together are not, and this alone counts.
:::

:::write whole-proof proof | The corner and the minors
Let $R$ be a principal ideal domain. Prove without looking back:

(a) Let $A \ne 0$ be a matrix over $R$. Among all entries other than $0$ of all matrices that are equivalent to $A$ choose one with the fewest prime factors, and bring it into the corner. It divides all other entries of its matrix.

(b) If $A$ and $B$ are equivalent, then whatever divides all $k \times k$ minors of $A$ divides all $k \times k$ minors of $B$.
+++ hint
(a) Begin with an entry of the first column, then of the first row. For any other entry use a row that has been added.
+++
(a) Let $a$ be the corner and $b$ another entry of the first column. Let $d = ua + vb$ be a greatest common divisor. The matrix with the rows $(u, v)$ and $(-\frac bd, \frac ad)$ has the determinant $1$. Applied to the two rows it brings $d$ into the corner of an equivalent matrix. As $a$ has the fewest prime factors, $d$ has not fewer. But $d$ divides $a$, so the two differ by a unit, and $a$ divides $b$. For the first row multiply from the right. Now clear the first column by subtracting multiples of the first row. The corner is still $a$. Let $c$ be an entry in another row. Add this row to the first one. The corner is still $a$, because the row begins with $0$, and in the first row there is now an entry $c + ra$, where $ra$ stood there before, since $a$ divides the first row. By what we have shown $a$ divides $c + ra$, and so $c$. So $a$ divides all entries of the matrix with the cleared column. Those of the matrix before are combinations of these, so $a$ divides them too.

(b) Let $B = PAQ$. The rows of $PA$ are combinations of the rows of $A$. A determinant is linear in each row, so a $k \times k$ minor of $PA$ is a combination of determinants whose rows are taken from $k$ rows of $A$, in the same $k$ columns. If two of these rows are equal, the determinant is $0$, and otherwise it is a $k \times k$ minor of $A$ up to the sign. So what divides all minors of $A$ of this size divides those of $PA$. In the same way, with columns, it divides those of $PAQ$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If no entry divides the others, make one that does. A greatest common divisor is a combination, and a matrix of determinant $1$ puts it into the corner.
- Such a process ends because something becomes smaller each time, here the number of prime factors.
- A diagonal can still be simplified, until each entry divides the next.
- To see that something is impossible, look for what no operation changes. Here these are the greatest common divisors of the minors of each size, and they decide everything.
:::

## Problems

:::write complete-a-row proof | A row with a given determinant
(a) Complete $(10, 14, 35)$ to an integer matrix with the determinant $1$.

(b) Let $n \ge 2$, and let $a$ be a row of $n$ integers, not all $0$, with the greatest common divisor $g$. Which integers $m$ are the determinant of an integer matrix with the first row $a$?
+++ hint
(a) Write $1$ as a combination of the three numbers. Then look for two rows whose $2 \times 2$ minors, with the right signs, are the coefficients.
+++
(a) $1 = -2 \cdot 10 - 1 \cdot 14 + 1 \cdot 35$. The rows $(1, -2, 0)$ and $(0, 1, 1)$ will do:
$$\begin{aligned} \det &\begin{pmatrix} 10 & 14 & 35 \\ 1 & -2 & 0 \\ 0 & 1 & 1 \end{pmatrix} \\ &= 10 \cdot (-2) - 14 \cdot 1 + 35 \cdot 1 = 1 . \end{aligned}$$

(b) Exactly the multiples of $g$. If one expands along the first row, one sees that $g$ divides the determinant. Conversely the row $\frac1ga$ has entries without a common divisor larger than $1$. So it is the first row of an integer matrix with the determinant $1$ or $-1$. Multiply its first row by $g$ and its second row by $\frac mg$ or by $-\frac mg$.
:::

:::write determinant-decides proof | When is the determinant enough?
For which integers $d \ge 1$ are any two integer matrices of size $2 \times 2$ with the determinant $d$ equivalent?
+++
The diagonal has entries $a_1, a_2$ with $a_1 \mid a_2$, which we may take positive, and $a_1a_2 = d$. So $a_1^2$ divides $d$. If $1$ is the only square that divides $d$, then $a_1 = 1$ and $a_2 = d$, and all these matrices are equivalent.

If $e^2$ divides $d$ with $e \ge 2$, then the diagonal matrices with $e, \frac de$ and with $1, d$ both have the determinant $d$. The entry $e$ divides $\frac de$, so the greatest common divisors of the entries are $e$ and $1$, and the matrices are not equivalent. So the answer is: exactly for the $d$ that no square larger than $1$ divides.
:::

:::write two-numbers proof | Two numbers on the diagonal
Let $K$ be a field, and let $\alpha$ and $\beta$ be in $K$. For which $\alpha$ and $\beta$ are the matrices
$$\begin{pmatrix} t - \alpha & 0 \\ 0 & t - \beta \end{pmatrix}, \qquad \begin{pmatrix} t - \alpha & 1 \\ 0 & t - \beta \end{pmatrix}$$
equivalent over $K[t]$?
+++
The determinants are equal. In the second matrix the entries have the greatest common divisor $1$. In the first it is a greatest common divisor of $t - \alpha$ and $t - \beta$. If $\alpha \ne \beta$, their difference $\beta - \alpha$ is a constant other than $0$, so it is $1$. If $\alpha = \beta$, it is $t - \alpha$. So the matrices are equivalent exactly if $\alpha \ne \beta$.
:::
