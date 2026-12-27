---
id: dev.lin.invariant.lines.ten-times
title: Which lines does a map keep?
status: draft
commission: the reading "which-lines-map-keep" of the inquiry "invariant" in docs/proposals/levels (issue 1297)
checks: dev.lin.invariant.lines.ten-times/checks/
mathematics: dev.lin.invariant.lines.ten-times/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A linear map $T$ of the plane doubles the vector $(1, -2)$, and it multiplies the vector $(1, 1)$ by $5$. This is all that we know.

Now take the vector $(1, 0)$, apply $T$, apply $T$ again to the result, and so on, ten times.

:::write guess line
In which direction, roughly, does the vector point at the end? And would another vector at the beginning lead to another direction?
:::

## Two lines are enough

The two given vectors form a basis of the plane. So we write $(1, 0)$ with them:

$$(1, 0) = \tfrac23\,(1, 1) + \tfrac13\,(1, -2) .$$

:::pause
Where does $T$ send $(1, 0)$? And where is it after ten times?
+++
$T$ multiplies the first part by $5$ and the second by $2$:

$$T(1, 0) = \tfrac{10}{3}(1, 1) + \tfrac23(1, -2) = (4, 2) .$$

Each further time the parts are multiplied by $5$ and by $2$ again. So $T^{10}(1, 0) = \frac23\,5^{10}\,(1, 1) + \frac13\,2^{10}\,(1, -2)$. Here $5^{10} = 9\,765\,625$ and $2^{10} = 1024$, and the result is $(6\,510\,758,\; 6\,509\,734)$.
:::

This points almost exactly along $(1, 1)$. The part along $(1, 1)$ has grown much faster than [the other one][^parts]. For every vector with a part along $(1, 1)$ the *direction* comes as near to that of this line as one likes, on one side of $0$ or the other, if $T$ is applied often enough. (The distance from the line need not become small. Here it doubles each time, but the length grows much faster.) Of the two special lines, the one with the larger factor wins in the end. Only the multiples of $(1, -2)$ have no part along $(1, 1)$, and they stay on their own line.

[^parts]: ![parts]
  The vector $(1, 0)$ and its image $(4, 2)$. The dots show the parts: each vector is the sum of a part along $(1, 1)$ and a part along $(1, -2)$. The map multiplies the first part by $5$ and the second by $2$.

::live lin-invariant/own-walk

In the basis $(1, 0), (0, 1)$ the map has the matrix $\begin{pmatrix} 4 & 1 \\ 2 & 3 \end{pmatrix}$. If somebody had given us only this matrix, we should hardly have seen all that. In the basis of the two special vectors it is $\begin{pmatrix} 5 & 0 \\ 0 & 2 \end{pmatrix}$. So it is worth while to look for such vectors.

:::atom lin.turn.eigen | Eigenvalues and eigenvectors
Let $V$ be a vector space over a field $K$, and let $T : V \to V$ be linear. Such a map from a space to itself is called an *operator*. An *eigenvector* of $T$ is a vector $v \ne 0$ in $V$ for which there is a $\lambda \in K$ with

$$Tv = \lambda v .$$

This $\lambda$ is called an *eigenvalue* of $T$.
:::

:::aloud
$Tv = \lambda v$ | T v is lambda v
:::

If $v$ is an eigenvector, all its multiples are sent to multiples of $v$. So $T$ maps the line through $0$ and $v$ into itself. We say that the line is *invariant*. No point leaves the line, but [the points may move along it][^zero].

[^zero]: The vector $0$ is never called an eigenvector, because $T0 = \lambda 0$ holds for every $\lambda$. But the *number* $0$ may be an eigenvalue. Then a whole line is sent to $0$.

::drills lines

## First the numbers

Let now a matrix $A$ be given. How does one find its eigenvectors? One has to solve $Av = \lambda v$, where neither $v$ nor $\lambda$ is known. The trick is to look for $\lambda$ first.

Write the equation as $(A - \lambda I)\,v = 0$, with the identity matrix $I$. For a fixed $\lambda$ this is a system of linear equations for $v$. We need a solution other than $0$. *So we ask: for which $\lambda$ is $A - \lambda I$ not invertible?*

:::pause
Use a determinant to find these $\lambda$ for $A = \begin{pmatrix} 4 & 1 \\ 2 & 3 \end{pmatrix}$. Then find the eigenvectors.
+++
$\det(A - \lambda I) = (4 - \lambda)(3 - \lambda) - 2 = \lambda^2 - 7\lambda + 10 = (\lambda - 5)(\lambda - 2)$. So $\lambda$ is $5$ or $2$.

For $\lambda = 5$ the equations are $-x + y = 0$ and $2x - 2y = 0$, with the solutions $(x, x)$. For $\lambda = 2$ they are $2x + y = 0$, twice, with the solutions $(x, -2x)$. The eigenvectors are the solutions with $x \ne 0$.
:::

This works for every size. Think of $\lambda$ as a variable $t$. Then the determinant is a polynomial. One usually takes $tI - A$ in place of $A - tI$. This changes at most the sign, and then the highest term is $t^n$.

:::atom lin.charpoly.polynomials | The characteristic polynomial
Let $A$ be an $n$ by $n$ matrix over a commutative ring $R$. Its *characteristic polynomial* is

$$\chi_A(t) = \det(tI - A) \in R[t] .$$

Its highest term is $t^n$. Its coefficient at $t^{n-1}$ is $-\operatorname{tr} A$ for $n \ge 1$, and its constant term is $(-1)^n \det A$.
:::

:::aloud
$\chi_A(t)$ | chi A of t
$\operatorname{tr} A$ | the trace of A
$R[t]$ | R t, or: the polynomials in t over R
:::

(In the sum for the determinant only the product of the diagonal contributes to $t^n$ and to $t^{n-1}$. For the constant term put $t = 0$. The entries of $tI - A$ are polynomials, and polynomials form a commutative ring. So [the rules for determinants over rings][^rules] hold.)

[^rules]: See [Why are all volumes multiples of one?](/read/dev.lin.det.unique.twenty-seven-terms) and, for products, [the reading on maps](/read/dev.lin.det.maps.same-factor). The *trace* $\operatorname{tr} A$ is the sum of the diagonal.

:::atom lin.invariant.roots | Four ways to recognise an eigenvalue
Let $T$ be an operator on a vector space $V$ of finite dimension $n$ over a field $K$.

(a) The matrices of $T$ in any two bases have the same characteristic polynomial. It is written $\chi_T$.

(b) For $\lambda \in K$ the following are equivalent:
$\lambda$ is an eigenvalue of $T$; $T - \lambda$ is not injective; $T - \lambda$ is not surjective; $\chi_T(\lambda) = 0$.

(c) $T$ has at most $n$ different eigenvalues.
:::

Here $T - \lambda$ is the operator $v \mapsto Tv - \lambda v$.

For (a), the two matrices are $A$ and $P^{-1}AP$. Then $tI - P^{-1}AP = P^{-1}(tI - A)P$, and the determinants of $P^{-1}$ and $P$ cancel.

:::pause
Prove (b) and (c). Where do you use that the dimension is finite?
+++
(b) $\lambda$ is an eigenvalue exactly if $(T - \lambda)v = 0$ for some $v \ne 0$, that is, if $T - \lambda$ is not injective. In finite dimension [an operator is injective exactly if it is surjective](/read/dev.lin.dimension.equal.two-for-one), and exactly if [its determinant is not $0$](/read/dev.lin.det.division.one-in-five). And $\chi_T(\lambda)$ is $\pm\det(T - \lambda)$. All of this uses the finite dimension, except for the first step.

(c) $\chi_T$ has the degree $n$, and over a field such a polynomial has at most $n$ roots.
:::

In infinite dimension there is no determinant, and "not surjective" says something else:

:::atom lin.invariant.false-surjective | Are the eigenvalues the numbers that spoil invertibility?
Let $T$ be an operator on a vector space $V$ over a field $K$, of any dimension, and let $\lambda \in K$. If $T - \lambda$ is not bijective, then $\lambda$ is an eigenvalue of $T$.
:::

This is false. On the polynomials $K[t]$ let $T$ multiply by $t$. The polynomial $1$ is not reached, so $T - 0$ is not bijective. But $tf = 0$ only for $f = 0$, so $0$ is not an eigenvalue. In fact this map has no eigenvector at all, since $tf = \lambda f$ is impossible for $f \ne 0$: the degrees are different.

::live lin-invariant/own-numbers

::drills numbers

## Different numbers, independent vectors

Let $v$ and $w$ be eigenvectors for different eigenvalues, $Tv = \lambda v$ and $Tw = \mu w$. Can one be a multiple of the other? No, for the multiples of $v$ are all multiplied by $\lambda$. And with three or more?

:::pause
Let $u, v, w$ be eigenvectors for three different eigenvalues $\kappa, \lambda, \mu$, and suppose that $au + bv + cw = 0$. Apply $T$ to this relation. How can you get rid of $w$?
+++
$T$ gives $a\kappa u + b\lambda v + c\mu w = 0$. Subtract $\mu$ times the first relation:

$$a(\kappa - \mu)\,u + b(\lambda - \mu)\,v = 0 .$$

This is a relation between two eigenvectors for different eigenvalues, so both coefficients are $0$: otherwise one vector would be a multiple of the other. As $\kappa \ne \mu$ and $\lambda \ne \mu$, we get $a = b = 0$. Then $cw = 0$, and $c = 0$.
:::

In the same way one goes from three to four, and so on.

:::atom lin.turn.independent | Eigenvectors for different eigenvalues are independent
Let $T$ be an operator on a vector space $V$ over a field, of any dimension. Let $v_1, \dots, v_m$ be eigenvectors of $T$ for the eigenvalues $\lambda_1, \dots, \lambda_m$, and let these be different from each other. Then $v_1, \dots, v_m$ are linearly independent.
:::

This gives (c) once more. More than $n$ independent vectors have no room in a space of dimension $n$. So we have two proofs that there are at most $n$ eigenvalues, and they do not touch each other:

::proofs two-ways

The second proof says more: *if there are $n$ different eigenvalues, one eigenvector for each of them gives a basis*, and in this basis the operator only multiplies each coordinate by a number. The first proof says where to look for the eigenvalues.

::drills independent

## Two maps at once

One would like to calculate with eigenvalues as with numbers.

:::atom lin.invariant.false-sum | Can eigenvalues be added?
Let $S$ and $T$ be operators on a vector space over a field. If $\lambda$ is an eigenvalue of $S$ and $\mu$ is an eigenvalue of $T$, then $\lambda + \mu$ is an eigenvalue of $S + T$.
:::

:::pause
"$Sv = \lambda v$ and $Tv = \mu v$. Add the two equations." What is wrong? Test it on the plane with $S(x, y) = (y, 0)$ and $T(x, y) = (0, x)$.
+++
Both equations use the same letter $v$. But an eigenvector of $S$ need not be one of $T$.

In the example $S(1, 0) = 0$ and $T(0, 1) = 0$, so $0$ is an eigenvalue of both. But $(S + T)(x, y) = (y, x)$ is injective, so $0 + 0$ is not an eigenvalue of the sum.
:::

An eigenvalue is a number, but it comes with its eigenvectors. The addition is justified if the two numbers have a common eigenvector. Otherwise the sum may be an eigenvalue by chance, but it need not be. For *one* operator there is no such trouble: if $Tv = \lambda v$, then $T^2v = \lambda^2v$ and $(T + 3)v = (\lambda + 3)v$, with the same $v$.

::drills two-maps

:::write whole-proof proof | Different eigenvalues, independent eigenvectors
Let $T$ be an operator on a vector space over a field, and let $v_1, \dots, v_m$ be eigenvectors for different eigenvalues $\lambda_1, \dots, \lambda_m$. Prove without looking back:

(a) $v_1, \dots, v_m$ are independent.

(b) If the space has the finite dimension $n$, then $T$ has at most $n$ different eigenvalues. If it has exactly $n$, there is a basis of eigenvectors.
+++ hint
(a) Go from $m - 1$ vectors to $m$. Apply $T$ to a relation, and compare the result with a multiple of the relation.
+++
(a) For $m = 1$ it holds, because $v_1 \ne 0$. Suppose that it holds for $m - 1$ vectors, and let $a_1v_1 + \dots + a_mv_m = 0$. Apply $T$, and subtract $\lambda_m$ times the relation. The last term disappears:

$$\sum_{i < m} a_i(\lambda_i - \lambda_m)\,v_i = 0 .$$

By assumption $v_1, \dots, v_{m-1}$ are independent, so $a_i(\lambda_i - \lambda_m) = 0$ for $i < m$. As $\lambda_i \ne \lambda_m$, all these $a_i$ are $0$. Then $a_mv_m = 0$, and so $a_m = 0$.

(b) Choose one eigenvector for each eigenvalue. By (a) they are independent, so there are at most $n$. If there are exactly $n$, they are $n$ independent vectors in a space of dimension $n$, and so a basis.
:::

:::recall guess
This was your guess about the direction after ten times:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An eigenvector is a vector other than $0$ that the operator only multiplies by a number. It spans a line that the operator maps into itself.
- If there is a basis of eigenvectors, one can apply the operator a hundred times without effort.
- Look for the numbers first. In finite dimension $\lambda$ is an eigenvalue exactly if $\det(\lambda I - A) = 0$, where $A$ is the matrix of the operator in any basis.
- Eigenvectors for different eigenvalues are independent. So in dimension $n$ there are at most $n$ eigenvalues.
- An eigenvalue comes with its eigenvectors. Eigenvalues of two operators can be added safely only on a common eigenvector.
:::

## Problems

:::write two-tanks proof | Two tanks
Two tanks contain together $90$ litres of water. Every hour one fifth of the water in the first tank flows into the second, and at the same time two fifths of the water in the second flow into the first.

(a) Write the step from the amounts $(x, y)$ to the amounts one hour later as an operator on $\mathbb{R}^2$, and find its eigenvalues and eigenvectors.

(b) At the beginning all the water is in the first tank. How much is in each tank after $n$ hours? What happens after a long time?

(c) What changes if the $90$ litres are divided differently at the beginning? What do the two eigenvectors mean for the water?
+++ hint
(a) The amount $x + y$ does not change. What does this say about the image of $(1, -1)$?
+++
(a) $(x, y)$ becomes $\left(\frac45x + \frac25y,\; \frac15x + \frac35y\right)$. The characteristic polynomial is $t^2 - \frac75t + \frac{12}{25} - \frac{2}{25} = (t - 1)\left(t - \frac25\right)$. For $1$ an eigenvector is $(2, 1)$, and for $\frac25$ it is $(1, -1)$.

(b) $(90, 0) = 30\,(2, 1) + 30\,(1, -1)$. So after $n$ hours there are $60 + 30\left(\frac25\right)^n$ litres in the first tank and $30 - 30\left(\frac25\right)^n$ in the second. The second part tends to $0$, and the amounts tend to $60$ and $30$.

(c) Every beginning $(x, y)$ with $x + y = 90$ is $30\,(2, 1) + c\,(1, -1)$ with some $c$. So the amounts tend to $60$ and $30$ again. The eigenvector $(2, 1)$ is the state that does not change any more. The eigenvector $(1, -1)$ describes a difference between two states with the same total. Its entries must add up to $0$: the step keeps the total, but it multiplies this vector by $\frac25$.
:::

:::write derivative proof | Functions that the derivative keeps
Let $V$ be the space of all functions from $\mathbb{R}$ to $\mathbb{R}$ that can be differentiated as often as one likes. The derivative $D$ is an operator on $V$.

(a) Find an eigenvector of $D$ for every real number $\lambda$. Find all of them.

(b) Show that the functions $e^{x}, e^{2x}, e^{3x}, \dots, e^{mx}$ are linearly independent. What does this say about the dimension of $V$?

(c) Show that $\sin x, \sin 2x, \dots, \sin mx$ are linearly independent. Which operator helps here?
+++ hint
(a) If $f' = \lambda f$, what is the derivative of $f(x)e^{-\lambda x}$? (c) Differentiate twice.
+++
(a) $e^{\lambda x}$ has the derivative $\lambda e^{\lambda x}$, and it is not $0$. If $f' = \lambda f$, the function $f(x)e^{-\lambda x}$ has the derivative $(f'(x) - \lambda f(x))\,e^{-\lambda x} = 0$. So it is a constant $c$, and $f(x) = c\,e^{\lambda x}$. The eigenvectors for $\lambda$ are these functions with $c \ne 0$.

(b) They are eigenvectors of $D$ for the different eigenvalues $1, 2, \dots, m$. So they are independent. This holds for every $m$, so $V$ has infinite dimension.

(c) The second derivative of $\sin kx$ is $-k^2\sin kx$. So these functions are eigenvectors of $D^2$ for the eigenvalues $-1, -4, \dots, -m^2$, which are different from each other. (They are not eigenvectors of $D$, since the derivative of $\sin kx$ is $k\cos kx$.)
:::

:::write commuting proof | Operators that respect each other
Let $S$ and $T$ be operators on $V$ with $ST = TS$. Let $v$ be an eigenvector of $T$ for $\lambda$.

(a) Show that $Sv$ is $0$ or again an eigenvector of $T$ for $\lambda$.

(b) Suppose that all eigenvectors of $T$ for $\lambda$ lie on one line. Show that $v$ is an eigenvector of $S$ too.

(c) A real $2$ by $2$ matrix $A$ does not change if one exchanges its two rows and then its two columns. Find two eigenvectors of $A$ without calculating.
+++ hint
(c) Let $S$ exchange the two coordinates. What does the condition say about $S$ and $A$? What are the eigenvectors of $S$?
+++
(a) $T(Sv) = S(Tv) = S(\lambda v) = \lambda\,Sv$. So $Sv$ is an eigenvector for $\lambda$, unless it is $0$.

(b) $Sv$ is $0$ or an eigenvector of $T$ for $\lambda$. In both cases it lies on the line of $v$, so $Sv = \mu v$ for some $\mu$.

(c) Let $S(x, y) = (y, x)$. The condition says $SAS = A$, and as $S^2 = 1$, this is $SA = AS$. The eigenvectors of $S$ are the multiples other than $0$ of $(1, 1)$, for $1$, and of $(1, -1)$, for $-1$: one line for each. By (b), with $S$ and $A$ in exchanged roles, $(1, 1)$ and $(1, -1)$ are eigenvectors of $A$. Indeed $A = \begin{pmatrix} a & b \\ b & a \end{pmatrix}$, with the eigenvalues $a + b$ and $a - b$. *A symmetry finds the eigenvectors.*
:::
