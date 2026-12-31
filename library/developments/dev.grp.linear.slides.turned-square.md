---
id: dev.grp.linear.slides.turned-square
title: What can be done with slides alone?
status: draft
commission: the reading "what-transvections-generate" of the inquiry "gl" in docs/proposals/levels (issue 3234)
mathematics: dev.grp.linear.slides.turned-square/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Mark the two sides at one corner of a square as arrows, $u$ to the right and $v$ upwards. You may do one thing: add a multiple of one arrow to the other. If the multiple is not zero, the square leans over and becomes a parallelogram. Take the arrow that has not changed as the base. The tip of the other one moves parallel to it, so the height stays the same, and so does the area.

*Can you turn the square by a quarter in this way?* At the end the first arrow should be $v$ and the second $-u$. And can you exchange the two arrows, so that the first is $v$ and the second $u$?

:::write guess line | Write your guess
Which of the two is possible: the quarter turn, the exchange, both, or neither?
:::

::live grp-linear/own-slides

:::pause
Find three moves that lead from $(u, v)$ to $(v, -u)$.
+++
Add the second to the first, subtract the first from the second, add the second to the first:

$$(u, v) \to (u + v,\ v) \to (u + v,\ -u) \to (v,\ -u) .$$
:::

:::note
![four]
*From the square to the turned square.* The first arrow is dark, the second light. All four have the same area.
:::

Two quarter turns make a half turn, and so slides also lead to $(-u, -v)$. That looks like a lot of freedom. The exchange seems no harder than the quarter turn, and yet you will not find it. The area has a [sign](/read/dev.lin.det.sign.two-squares). It is positive if the shorter way from the first arrow to the second goes to the left. A slide keeps the area *with* its sign, and an exchange changes the sign.

So the sign is one obstacle. Are there others?

## A slide is a matrix

Let $F$ be a field and $n \ge 2$. A *slide* adds $c$ times one vector of an ordered basis of $F^n$ to another one, for some $c$ in $F$. All other vectors stay.

Write the vectors as the columns of a matrix $X$. Let $E_{ij}(c)$ be the matrix with ones on the diagonal and one more entry, $c$, in row $i$ and column $j$, where $i \ne j$. Then $XE_{ij}(c)$ is $X$ with [$c$ times column $i$ added to column $j$][^sides]. So a slide multiplies $X$ from the right by one of the matrices $E_{ij}(c)$. We call these matrices slides, too. (For $c \ne 0$ the usual names are *shear* or *transvection* for the movement and *elementary matrix* for $E_{ij}(c)$. For $c = 0$ the slide does nothing.)

[^sides]: From the left the same matrix acts on the rows: $E_{ij}(c)X$ is $X$ with $c$ times row $j$ added to row $i$. On the right a slide with $c \ne 0$ changes the basis. On the left it changes the coordinates.
  The usual name of $E_{ij}(c)$ with $c \ne 0$ is *elementary transvection*. There is also [a definition without coordinates](/atom/grp.linear.transvection).

What a slide does, a slide undoes: $E_{ij}(c)E_{ij}(-c) = 1$. And $\det E_{ij}(c) = 1$, since the matrix has zeros on one side of the diagonal and ones on it. So a chain of slides from the basis $X$ to the basis $Y$ is an equation $Y = XE$ with a product $E$ of slides, and then $\det Y = \det X$.

Our question is now a question about matrices. $E = X^{-1}Y$ has determinant $1$ if the two bases have the same determinant. *Is every matrix of determinant $1$ a product of slides?*

## Sliding down to the identity

Try it with numbers. Take

$$X = \begin{pmatrix} 2 & 3 \\ 3 & 5 \end{pmatrix}, \qquad \det X = 10 - 9 = 1 ,$$

and make it smaller by sliding its columns.

:::pause
Reach the identity matrix by slides of the columns. What is $X$, as a product of slides?
+++
Subtract the first column from the second, then the second from the first, and do both once more:

$$\begin{aligned} \begin{pmatrix} 2 & 3 \\ 3 & 5 \end{pmatrix} &\to \begin{pmatrix} 2 & 1 \\ 3 & 2 \end{pmatrix} \to \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} \\ &\to \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \to \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} . \end{aligned}$$

So $X \cdot E_{12}(-1)E_{21}(-1)E_{12}(-1)E_{21}(-1) = 1$. Undo the slides, the last one first: $X = E_{21}(1)E_{12}(1)E_{21}(1)E_{12}(1)$.
:::

This went well because the numbers were kind. Stay with the real numbers for one more example. What if the matrix is $\begin{pmatrix} 2 & 0 \\ 0 & \frac12 \end{pmatrix}$? When one [solves equations with row operations](/read/dev.lin.pivot.unique.same-form), one divides the first row by $2$. Here this is not allowed, for it changes the determinant. One may only add.

:::pause
How does one make the entry $2$ in the corner a $1$, with slides of rows only?
+++
Get help from another row. Add the first row to the second, which gives $\begin{pmatrix} 2 & 0 \\ 2 & \frac12 \end{pmatrix}$. Now the second row has a $2$ in the first place. Subtract half of it from the first: $\begin{pmatrix} 1 & -\frac14 \\ 2 & \frac12 \end{pmatrix}$.
:::

The same trick always works. Let $X$ be an invertible matrix with $n \ge 2$ rows. Its first column is not zero.

1. If only the corner entry of the first column is not zero, add the first row to the second. Now some entry $a \ne 0$ stands *below* the corner. If the corner entry is $x$, add $\frac{1 - x}{a}$ times the row of $a$ to the first row. The corner is now $1$.
2. Subtract multiples of the first row from the others until the rest of the first column is zero. Subtract multiples of the first column from the others until the rest of the first row is zero.
3. Now there is a $1$ in the corner, zeros beside it and below it, and a smaller invertible matrix in the rest. Go on with that.

At the end there are ones on the diagonal, but the last entry $d$ has no row below it that could help. No slide has changed the determinant, so $d = \det X$. [With slides on both sides][^one-side] we have reached

$$PXQ = \begin{pmatrix} 1 & & & \\ & \ddots & & \\ & & 1 & \\ & & & \det X \end{pmatrix},$$

where $P$ and $Q$ are products of slides. *Everything in the matrix can be cleared away by sliding, except its determinant.*

[^one-side]: If $\det X = 1$, then $PXQ = 1$ and $X = P^{-1}Q^{-1}$. So then slides on one side alone are enough.

:::atom grp.linear.transvections-generate | Slides make every matrix of determinant one
Let $F$ be a field and $n \ge 2$. The matrices of determinant $1$ are exactly the products of slides $E_{ij}(c)$.
:::

Now the question from the beginning has its answer, for any two ordered bases of $F^n$.

:::pause
When do slides lead from one ordered basis to another? For which fields can slides exchange two arrows, that is, lead from $(u, v)$ to $(v, u)$?
+++
Let $X$ and $Y$ have the vectors of the two bases as columns. Exactly one matrix $E$ satisfies $Y = XE$, and it is a product of slides exactly if $\det E = 1$. So slides lead from one to the other *exactly if the two bases have the same determinant*.

The exchange changes the determinant from $d$ to $-d$, with $d \ne 0$. So it is possible exactly if $-1 = 1$ in $F$, as in the field with two elements. Then the quarter turn does it already, because $-u = u$.
:::

:::atom grp.linear.false-transvections-generate-gl | Too much to hope for
Every invertible matrix over a field $F$ is a product of slides.
:::

This is false as soon as $F$ has an element $d$ other than $0$ and $1$: the diagonal matrix with $d$ and ones is invertible, and its determinant is not $1$. "Row operations generate all invertible matrices" is true, but there one may also multiply a row by any number of the field except $0$.

::drills reach

## Who cannot see a slide?

Suppose somebody gives you a rule that turns every invertible matrix into an element of an *abelian* group $A$, such that products go to products. The determinant is one such rule, with $A = F^\ast$. So is $\det(g)^2$, or, for real matrices, the sign of the determinant. Are there rules that see something else in a matrix?

In an abelian group the order of a product does not matter. So $\varphi(xyx^{-1}y^{-1}) = 1$ for all invertible matrices $x$ and $y$. Such a product $xyx^{-1}y^{-1}$ is called a *commutator*, and $\varphi$ is blind to it. The question becomes: *which matrices are commutators?* Slides are the first candidates.

:::pause
Let $D$ be the diagonal matrix with the entries $d, 1$, and $d \ne 0$. Calculate $D\,E_{12}(a)\,D^{-1}$, and then $D\,E_{12}(a)\,D^{-1}E_{12}(a)^{-1}$. Which slides $E_{12}(c)$ does one get?
+++
$$\begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}\begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix}\begin{pmatrix} d^{-1} & 0 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & da \\ 0 & 1 \end{pmatrix} .$$

So the commutator is $E_{12}(da - a) = E_{12}((d - 1)a)$. If $d \ne 1$, take $a = \frac{c}{d - 1}$: every slide $E_{12}(c)$ is a commutator.
:::

This needs an element $d$ other than $0$ and $1$. The field with two elements has none. If the matrices are larger, there is another way:

:::atom grp.linear.elementary-matrix-relations | Two slides that do not commute
Let $i, j, k$ be three different places. Then

$$E_{ij}(a)\,E_{jk}(b)\,E_{ij}(a)^{-1}E_{jk}(b)^{-1} = E_{ik}(ab) .$$

So these two slides fail to commute exactly if $ab \ne 0$.
:::

So every slide is a commutator, unless $n = 2$ and $F$ has only two elements. Leave this case aside for a moment. Then $\varphi$ sends every slide to $1$, and in $PgQ = \operatorname{diag}(1, \dots, 1, \det g)$ it does not notice $P$ and $Q$:

$$\varphi(g) = \varphi\bigl(\operatorname{diag}(1, \dots, 1, \det g)\bigr) .$$

The right side knows nothing of $g$ but its determinant.

:::atom grp.invertible.abelian-image | An abelian group sees only the determinant
Let $F$ be a field, $n \ge 1$, and $A$ an abelian group. Suppose that $n \ne 2$ or that $F$ has more than two elements. Then for every homomorphism $\varphi : GL_n(F) \to A$ there is exactly one homomorphism $\psi : F^\ast \to A$ with $\varphi(g) = \psi(\det g)$ for all $g$.
:::

*So the determinant is not one useful number among many. For products, it is the only one.* Apart from the case that we left aside, whatever multiplies along with invertible matrices and has its values in an abelian group is made from it.

::drills blind

## The one exception

For two rows and the field with two elements the proof finds no $d$ and no third place. Perhaps another proof would do it?

There are [six invertible matrices](/read/dev.grp.linear.count.coin-tosses), and each has the determinant $1$, for there is no other non-zero number. If the theorem held, every homomorphism to an abelian group would be constant.

:::pause
The plane over this field has three vectors other than $0$. What does an invertible matrix do with them? Find a homomorphism to $\lbrace 1, -1 \rbrace$ that is not constant.
+++
It permutes them. A matrix that leaves all three where they are is the identity. So the six matrices are [all six permutations of three things][^three]. And a permutation has a [sign](/read/dev.grp.permutations.sign.twenty-five-exchanges), $1$ or $-1$, which is multiplicative. There are two slides other than the identity, $E_{12}(1)$ and $E_{21}(1)$. Each fixes one of the three vectors and exchanges the other two. *So its sign is $-1$.*
:::

[^three]: ![three]
  The slide that adds $e_1$ to $e_2$. It leaves $e_1$ alone and exchanges $e_2$ with $e_1 + e_2$.

So here is a rule that sees slides. The theorem fails, and it fails exactly where the proof had neither a number to divide by nor a third place.

:::write whole-proof proof | Slides, from memory
Let $F$ be a field with more than two elements, and let $A$ be an abelian group. Prove for $2 \times 2$ matrices, without looking back: if $\varphi : GL_2(F) \to A$ is a homomorphism and $\det g = 1$, then $\varphi(g) = 1$.
+++ hint
First show that slides go to $1$. Then clear $g$ away by slides.
+++
*Slides go to $1$.* Let $d \in F$ be neither $0$ nor $1$, and $D = \operatorname{diag}(d, 1)$. Then $D E_{12}(a) D^{-1} E_{12}(a)^{-1} = E_{12}((d - 1)a)$. As $A$ is abelian, $\varphi$ sends the left side to $1$. For $a = \frac c{d-1}$ the right side is $E_{12}(c)$. For $E_{21}(c)$ take $D = \operatorname{diag}(1, d)$ in the same way.

*Clearing away.* Let $g$ have the first column $(x, y)$. If $y = 0$, then $x \ne 0$, and we add the first row to the second. So let $y \ne 0$. Add $\frac{1 - x}y$ times the second row to the first. Now the corner is $1$. A slide of rows and a slide of columns make zeros beside it and below it. The matrix is now diagonal with the entries $1$ and $d'$. Slides do not change the determinant, so $d' = \det g = 1$. So $PgQ = 1$, where $P$ and $Q$ are products of slides. Then $\varphi(P)\varphi(g)\varphi(Q) = 1$ with $\varphi(P) = \varphi(Q) = 1$, and so $\varphi(g) = 1$.
:::

:::recall guess
The quarter turn is possible, with three slides. The exchange is not, because it changes the sign of the determinant. This was your guess about the quarter turn and the exchange:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To add a multiple of one basis vector to another keeps the determinant, and nothing else is kept. Between two bases with the same determinant there is always a chain of slides.
- Slides can turn every invertible matrix $X$ into $\operatorname{diag}(1, \dots, 1, \det X)$. If a corner entry is wrong, do not divide. Get help from another row.
- To find all homomorphisms to abelian groups, look for commutators. What is a product of commutators is invisible.
- Every homomorphism from the invertible matrices to an abelian group depends only on the determinant, except for two rows over the field with two elements. There one also sees the sign of a permutation.
:::

## Problems

::problem x.grp.invertible.counting-homomorphisms

:::write whole-numbers proof | Slides with whole numbers
Now all entries are integers, and a slide may add only integer multiples. Negative integers and zero are allowed, too.

(a) Go by slides of the columns from $\begin{pmatrix} 7 & 5 \\ 4 & 3 \end{pmatrix}$ to the identity.

(b) Show that every $2 \times 2$ matrix of integers with determinant $1$ is a product of such slides.

(c) A parallelogram has its corners at points with integer coordinates, one of them at $0$, and its area is $1$. Show that such slides lead from its sides to the sides of the unit square, if the sides are taken in the right order.
+++ hint
Look only at the first row. What does one do with two integers when one subtracts one from the other again and again?
+++ hint
Along the way the three slides may help that turned the square at the beginning. What do they do with any two columns?
+++
(a) Subtract the second column from the first: $\begin{pmatrix} 2 & 5 \\ 1 & 3 \end{pmatrix}$. Subtract twice the first from the second: $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$. Subtract the second from the first: $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. Subtract the first from the second.

(b) Let the first row be $(a, b)$. As $ad - bc = 1$, the two numbers have no common divisor other than $1$ and $-1$. While both are different from $0$, choose one with the greatest absolute value (either of them, if there is a tie). Subtract from it the integer multiple of the other one that leaves a remainder of smaller absolute value than the other one. This is a slide of columns. As in Euclid's algorithm one entry becomes $0$ in the end, because the sum of the absolute values gets smaller each time. The common divisors of the row stay the same all the time, so the other entry is $1$ or $-1$. The three slides that turned the square send any two columns $(x, y)$ to $(y, -x)$. If one does this at most three times, the row becomes $(1, 0)$. The determinant is still $1$, so the matrix is $\begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix}$, and one more slide gives the identity. All steps were slides with integer multiples, and such slides also undo them.

(c) The sides are the columns of a matrix of integers with determinant $1$ or $-1$. In the second case take them in the other order. By (b) the matrix is a product of slides, and undoing them leads to the identity, whose columns are the sides of the unit square.
:::

:::write by-and-by proof | Without a jump
Let $g$ be a real $n \times n$ matrix of determinant $1$. Show that there are real matrices $g(t)$ of determinant $1$ for $0 \le t \le 1$, whose entries are polynomials in $t$, with $g(0) = 1$ and $g(1) = g$. Is there such a path of *invertible* real matrices from $1$ to a matrix of determinant $-1$?
+++ hint
How would you do a single slide little by little?
+++
Write $g$ as a product of slides $E_{ij}(c)$, one for each of finitely many triples $(i, j, c)$. For $n = 1$ there is nothing to do. Replace each $c$ by $tc$. The product $g(t)$ of the slides $E_{ij}(tc)$ has determinant $1$ for each $t$, its entries are polynomials in $t$, it is $1$ for $t = 0$, and it is $g$ for $t = 1$.

To a matrix of determinant $-1$ there is no such path, even if we ask only that the entries are continuous in $t$. The determinant is a polynomial in the entries, so along the path it would be a continuous function of $t$ that is $1$ for $t = 0$ and $-1$ for $t = 1$. So it would be $0$ somewhere between, [because a continuous function skips no value](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran), and there the matrix is not invertible.
:::
