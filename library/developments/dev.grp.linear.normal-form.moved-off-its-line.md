---
id: dev.grp.linear.normal-form.moved-off-its-line
title: When are two matrices of size two the same up to a change of basis?
status: draft
commission: the reading "how-elements-mathrmgl-2-over" of the inquiry "gl" in docs/proposals/levels (issue 3234)
mathematics: dev.grp.linear.normal-form.moved-off-its-line/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Here are two matrices of whole numbers (here and below negative numbers and zero count as whole numbers, too):

$$A = \begin{pmatrix} 0 & -5 \\ 1 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & -3 \\ 2 & -1 \end{pmatrix} .$$

They look unlike each other. But calculate their squares. Both times you get $-5$ times the identity. Perhaps they are one and the same movement of the plane, written down in two different bases?

If somebody describes a movement in their own basis, and you use another one, there is an invertible matrix $P$ that translates. The same movement then has the matrix $g$ for you and $PgP^{-1}$ for them. Such matrices are called [*conjugate*](/read/dev.grp.actions.class-equation.conjugating-itself), or *similar*.

:::write guess line | Write your guess
Is there a matrix $P$ of rational numbers with $PAP^{-1} = B$? And is there one of whole numbers, whose inverse has whole numbers, too?
:::

## What does not change

Two numbers can be read off from a matrix in any basis: the trace and the determinant. [The determinant is multiplicative](/read/dev.lin.det.maps.same-factor), so $\det(PgP^{-1}) = \det g$. And for square matrices $X, Y$ of the same size $\operatorname{tr}(XY) = \operatorname{tr}(YX)$, because both are the sum of all $X_{ij}Y_{ji}$. So $\operatorname{tr}(P \cdot gP^{-1}) = \operatorname{tr}(gP^{-1} \cdot P) = \operatorname{tr} g$.

Our matrices pass this test. Both have the trace $0$ and the determinant $5$. Is that enough?

:::atom grp.linear.false-same-characteristic-polynomial-means-conjugate | Too much to hope for
Two invertible $2 \times 2$ matrices with the same trace and the same determinant are conjugate.
:::

:::pause
Look for a counterexample. Which matrix is conjugate only to itself?
+++
The identity is: $P \cdot 1 \cdot P^{-1} = 1$. It has the trace $2$ and the determinant $1$. So has the slide $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, and it is not the identity.
:::

So something else is needed. The multiples of the identity, which are called *scalar* matrices, stand apart. Each of them looks the same in every basis. What about all the others?

## A vector that leaves its line

Let $F$ be a field and $g$ a $2 \times 2$ matrix over $F$ that is not scalar. We look for a basis that suits $g$. It should not be chosen by us but come from $g$ itself. *Take one vector $v$, and let $g$ make the second:* $gv$.

This is a basis unless $gv$ is a multiple of $v$. Could that happen for every $v$?

:::pause
Suppose that $gv$ is a multiple of $v$ for every vector $v$. What is $g$?
+++
Then $g$ maps every line into itself. Let $ge_1 = \lambda e_1$, $ge_2 = \mu e_2$ and $g(e_1 + e_2) = \nu(e_1 + e_2)$. Compare the coordinates: $\lambda = \nu = \mu$. So $g$ is scalar. [Three lines of the plane are enough for this.](/read/dev.grp.linear.lines.fourth-line)
:::

So a matrix that is not scalar moves some vector $v$ off its line, and $v, gv$ is a basis. What is the matrix of $g$ in this basis? The first basis vector $v$ goes to the second one, $gv$. The second goes to $g^2v$, and [this is some combination of the two][^square]:

$$g^2v = a\,v + b\,gv .$$

[^square]: ![square]
  The vector $v$, its image, and the image of the image. In the basis $v, gv$ the matrix of $g$ has only two numbers that are not settled beforehand.

So the matrix is $\begin{pmatrix} 0 & a \\ 1 & b \end{pmatrix}$. There are two unknown numbers, and we know two numbers that are the same in every basis. The trace is $b$, and the determinant is $-a$.

*So $a$ and $b$ do not depend on $v$.* Whichever vector we take, if only it leaves its line, in the basis $v, gv$ the matrix is

$$\begin{pmatrix} 0 & -\delta \\ 1 & s \end{pmatrix} \qquad \text{with } s = \operatorname{tr} g,\ \delta = \det g .$$

Nothing is left in it but the trace and the determinant.

::live grp-linear/own-vector

:::atom grp.zoo.two-by-two-normal-form | A matrix that is not scalar
Let $F$ be a field and $g$ a $2 \times 2$ matrix over $F$ that is not scalar, with the trace $s$ and the determinant $\delta$. There is a vector $v$ such that $v, gv$ is a basis of $F^2$. In every such basis the matrix of $g$ is $\begin{pmatrix} 0 & -\delta \\ 1 & s \end{pmatrix}$.

So two $2 \times 2$ matrices that are not scalar are conjugate exactly if they have the same trace and the same determinant.
:::

::drills same

## All the ways to translate

Let $g$ and $g'$ be two matrices that are not scalar, with the same trace and the same determinant. Which $P$ satisfy $PgP^{-1} = g'$?

Fix a vector $v$ that $g$ moves off its line. A translation $P$ sends $v$ somewhere, to $v'$. And then $P(gv) = g'(Pv) = g'v'$. So $P$ carries the basis $v, gv$ to the basis $v', g'v'$, and in particular $g'$ moves $v'$ off its line.

:::pause
Conversely, let $v'$ be any vector that $g'$ moves off its line. How many $P$ with $PgP^{-1} = g'$ send $v$ to $v'$?
+++
Exactly one. [Between two ordered bases there is exactly one invertible matrix](/read/dev.grp.linear.count.coin-tosses), so there is exactly one $P$ with $v \mapsto v'$ and $gv \mapsto g'v'$. And it does conjugate: in the basis $v', g'v'$ both $PgP^{-1}$ and $g'$ have the matrix $\begin{pmatrix} 0 & -\delta \\ 1 & s \end{pmatrix}$.
:::

*So there are as many translations as there are vectors that leave their line.* For $A$ and $B$ this gives a translation without any equations. Take $v = e_1$ for $A$. Take $v' = e_1$ for $B$. Then $P$ sends $e_1$ to $e_1$, and $Ae_1 = (0, 1)$ to $Be_1 = (1, 2)$. So the first question is answered: with rational numbers the two matrices are the same movement.

## How many kinds are there?

Let $F$ have $q$ elements. How many conjugacy classes has the group $GL_2(F)$ of the [$(q^2 - 1)(q^2 - q)$ invertible matrices](/read/dev.grp.linear.count.coin-tosses)? One might begin with a list of types. The normal form makes it short.

:::pause
Count the classes.
+++
A class of matrices that are not scalar is a pair of a trace and a determinant. The trace may be any of the $q$ elements, and the determinant any but $0$. Every pair occurs, namely for $\begin{pmatrix} 0 & -\delta \\ 1 & s \end{pmatrix}$, and this matrix is not scalar. So there are $q(q - 1)$ such classes. Each of the $q - 1$ scalar matrices is a class by itself. Together

$$q(q - 1) + (q - 1) = (q - 1)(q + 1) = q^2 - 1 .$$
:::

For $q = 2$ these are the $3$ classes of the group with six elements. The types come in afterwards, if one asks how many lines the matrix keeps. A line through $0$ is kept exactly if a vector on it other than $0$ is multiplied by a number $\lambda$, and then [$\lambda^2 - s\lambda + \delta = 0$](/read/dev.lin.invariant.lines.ten-times).

:::atom grp.linear.conjugacy-classes-of-gl2 | The classes of invertible matrices of size two
Let $F$ be a field with $q$ elements. The group $GL_2(F)$ has $q^2 - 1$ conjugacy classes.

| the matrix is | lines that it keeps | classes | size of each |
|---|---|---|---|
| scalar | all $q + 1$ | $q - 1$ | $1$ |
| not scalar, conjugate to $\begin{pmatrix} a & 1 \\ 0 & a \end{pmatrix}$ | $1$ | $q - 1$ | $q^2 - 1$ |
| conjugate to $\begin{pmatrix} a & 0 \\ 0 & b \end{pmatrix}$, $a \ne b$ | $2$ | $\frac{(q - 1)(q - 2)}2$ | $q(q + 1)$ |
| without an eigenvalue in $F$ | $0$ | $\frac{q(q - 1)}2$ | $q(q - 1)$ |
:::

The last column is not explained yet. [It comes from one more look at the vectors that leave their line](/read/dev.grp.linear.commuting.three-lamps).

::drills count

## With whole numbers

Now to the second question. Are $A$ and $B$ conjugate by a matrix of whole numbers whose inverse has whole numbers? Trace and determinant agree, neither is scalar, and the proof made no use of the size of numbers.

:::pause
Go through the proof with whole numbers in mind. Where does one need a field?
+++
At the word *basis*. If $v$ and $gv$ are not multiples of each other, they are a basis over the rational numbers. But with whole-number coefficients they need not reach every vector of whole numbers. For $B$ and $v = e_1$ the vectors are $(1, 0)$ and $(1, 2)$. Their whole combinations have an even second coordinate, and $(0, 1)$ is not reached.
:::

The matrix that we found for $A$ and $B$ is $P = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$, and $P^{-1}$ contains $\frac12$. Perhaps another vector $v'$ is better? One would need that $v'$ and $Bv'$ reach all vectors of whole numbers. The determinant of these two vectors depends on $v'$, and it decides everything. Follow it yourself:

::problem x.grp.invertible.only-with-fractions

*A theorem about a field tells you what is true when fractions are allowed. What remains different without them is not a mistake of the theorem. It is arithmetic.* The question which whole matrices are the same leads to quadratic forms.

:::write whole-proof proof | The normal form, from memory
Let $F$ be a field, and let $g$ and $g'$ be $2 \times 2$ matrices over $F$ that are not scalar, with the same trace and the same determinant. Prove without looking back that there is an invertible $P$ with $PgP^{-1} = g'$.
+++ hint
Choose a vector that does not stay on its line.
+++
*There is a vector $v$ such that $v, gv$ is a basis.* Otherwise $e_1$, $e_2$ and $e_1 + e_2$ would be multiplied by numbers $\lambda, \mu, \nu$. From $\lambda e_1 + \mu e_2 = \nu(e_1 + e_2)$ follows $\lambda = \nu = \mu$, and $g$ would be scalar.

*The matrix in this basis.* $g$ sends $v$ to $gv$, and $gv$ to $g^2v = av + b\,gv$ for some $a, b \in F$. So its matrix is $\begin{pmatrix} 0 & a \\ 1 & b \end{pmatrix}$, with the trace $b$ and the determinant $-a$. These do not depend on the basis. So $b = \operatorname{tr} g$ and $a = -\det g$.

*The translation.* Choose $v'$ for $g'$ in the same way. Then $g'(g'v') = av' + b\,g'v'$ with the same $a$ and $b$. Let $P$ be the invertible matrix with $Pv = v'$ and $P(gv) = g'v'$. Then $PgP^{-1}$ sends $v'$ to $g'v'$, and it sends $g'v'$ to $P(av + b\,gv) = av' + b\,g'v'$. So it agrees with $g'$ on a basis, and the two are equal.
:::

:::recall guess
With rational numbers there is such a matrix $P$, because trace and determinant agree and neither matrix is scalar. With whole numbers there is none. This was your guess about the two matrices:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A $2 \times 2$ matrix over a field that is not scalar moves some vector $v$ off its line. In the basis $v, gv$ nothing is left of it but the trace and the determinant.
- So for matrices of size two that are not scalar, trace and determinant decide whether two are conjugate. Scalar matrices are conjugate only to themselves.
- Let the object choose the basis. What comes out can depend only on the object.
- When a proof divides, ask what happens where one cannot. With whole numbers two matrices may be different that become the same with fractions.
:::

## Problems

:::write third-roots proof | Three times, and back again
Let $F$ be a field. We look for all $2 \times 2$ matrices $g$ over $F$ with $g^3 = 1$, up to conjugation.

(a) Let $g$ not be scalar, with the trace $s$ and the determinant $\delta$. Show that $g^2 - sg + \delta = 0$, and that $g^3 = 1$ holds exactly if the polynomial $x^2 - sx + \delta$ divides $x^3 - 1$.

(b) How many conjugacy classes of matrices with $g^3 = 1$ are there over the rational numbers? Over the field with $7$ elements? Over the field with $3$ elements?

(c) Why is there no rational $2 \times 2$ matrix with $g^5 = 1$ other than the identity? You may use that $x^4 + x^3 + x^2 + x + 1$ is not a product of two rational polynomials of degree at least $1$.
+++ hint
(a) Divide $x^3 - 1$ by $x^2 - sx + \delta$ with a remainder $cx + d$, and put in $g$.
+++
(a) In the basis $v, gv$ we have $g^2v = -\delta v + s\,gv$. So $N = g^2 - sg + \delta$ sends $v$ to $0$. It commutes with $g$, so it also sends $gv$ to $0$. Hence $N = 0$. Now write $x^3 - 1 = (x^2 - sx + \delta)\,u(x) + cx + d$. Put in $g$: $g^3 - 1 = cg + d$. If this is $0$, then $c = 0$, because otherwise $g$ would be scalar, and then $d = 0$. So $x^2 - sx + \delta$ divides $x^3 - 1$. The converse is clear.

(b) The classes of matrices that are not scalar correspond to the divisors $x^2 - sx + \delta$ of $x^3 - 1$. To them come the scalar matrices $c \cdot 1$ with $c^3 = 1$.

Over the rational numbers $x^3 - 1 = (x - 1)(x^2 + x + 1)$, and $x^2 + x + 1$ has no rational root. So there is one divisor of degree two, and one scalar matrix. This makes $2$ classes, the identity and $\begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$.

Modulo $7$ the cubes of $1, 2, 4$ are $1$, and $x^3 - 1 = (x - 1)(x - 2)(x - 4)$. So there are $3$ divisors of degree two and $3$ scalar matrices, $6$ classes together.

Modulo $3$ we have $x^3 - 1 = (x - 1)^3$. There is one divisor of degree two, $(x - 1)^2$, and one scalar matrix. This makes $2$ classes, the identity and the slide.

(c) As in (a), if $g$ is not scalar, $x^2 - sx + \delta$ divides $x^5 - 1 = (x - 1)(x^4 + x^3 + x^2 + x + 1)$. The second factor cannot be split, so the only divisors of $x^5 - 1$ with leading coefficient $1$ have the degrees $0, 1, 4, 5$. None has the degree $2$. If $g$ is scalar, $c^5 = 1$ gives $c = 1$ for rational $c$.
:::

:::write size-three proof | What goes wrong in size three
(a) Find two $3 \times 3$ matrices over the rational numbers that are not scalar and not conjugate, but have the same trace, the same determinant, and even the same characteristic polynomial.

(b) Let $g$ be a $3 \times 3$ matrix over a field, and suppose that there is a vector $v$ for which $v, gv, g^2v$ is a basis. Which numbers are left in the matrix of $g$ in this basis? Which statement in place of the theorem can you now prove?
+++ hint
(a) In size two only the scalar matrices were in the way. In size three something can be scalar on a plane.
+++
(a) $D = \operatorname{diag}(1, 1, 2)$ and $D' = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 2 \end{pmatrix}$ both have the characteristic polynomial $(x - 1)^2(x - 2)$. But $D - 1$ has the rank $1$ and $D' - 1$ has the rank $2$. Since $P(D - 1)P^{-1} = PDP^{-1} - 1$, conjugate matrices would give the same rank.

(b) $g^3v = av + b\,gv + c\,g^2v$, and the matrix is $\begin{pmatrix} 0 & 0 & a \\ 1 & 0 & b \\ 0 & 1 & c \end{pmatrix}$. Its characteristic polynomial is $x^3 - cx^2 - bx - a$, and it is the same in every basis. So $a, b, c$ are determined by it. As before one shows: *two matrices of size three that both have such a vector are conjugate exactly if they have the same characteristic polynomial.* What is missing is only that not every matrix that is not scalar has such a vector. $D$ has none, [for $D$ satisfies an equation of degree two](/read/dev.lin.annihilate.cyclic.move-the-list), $(D - 1)(D - 2) = 0$, and so $D^2v$ is always a combination of $v$ and $Dv$.
:::
