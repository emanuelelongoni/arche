---
id: dev.lin.invariant.field.quarter-turn
title: What does an eigenvalue depend on?
status: draft
commission: the reading "what-eigenvalue-depend-on" of the inquiry "invariant" in docs/proposals/levels (issue 1297)
checks: dev.lin.invariant.field.quarter-turn/checks/
mathematics: dev.lin.invariant.field.quarter-turn/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Turn the plane around $0$ by a right angle, clockwise. The vector $(x, y)$ goes to $(y, -x)$. No line through $0$ stays where it was. So this map $J$ has no [eigenvector][^recall].

Now read the same formula with complex numbers: $J(1, i) = (i, -1)$. This is $i$ times $(1, i)$.

[^recall]: An eigenvector of $T$ is a vector $v \ne 0$ with $Tv = \lambda v$ for some number $\lambda$ of the field, the eigenvalue. See [Which lines does a map keep?](/read/dev.lin.invariant.lines.ten-times)

:::write guess line | Write your guess
The formula did not change, but suddenly there is an eigenvector. Is there a number system in which every linear map of a space to itself has one, if the space has a finite dimension of at least $1$? And is there a real space of finite dimension, larger than a line, where every such map keeps a line?
:::

## One matrix, many fields

An eigenvalue does not depend on a basis, for the equation $Tv = \lambda v$ does not speak of one. But it speaks of numbers.

:::pause
Find all eigenvalues of $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, first over the real and then over the complex numbers.
+++
The [characteristic polynomial][^char] is $t^2 + 1$. It has no real root. Over the complex numbers it is $(t - i)(t + i)$, so the eigenvalues are $i$ and $-i$.
:::

[^char]: For a square matrix $A$ this is $\chi_A(t) = \det(tI - A)$. Its roots in the field are the eigenvalues. For an *operator* $T$, that is, a linear map of a space to itself, one takes its matrix in any basis and writes $\chi_T$.

:::atom lin.turn.spectrum | The eigenvalues of the quarter turn depend on the field
Let $J(x, y) = (y, -x)$. On $\mathbb{R}^2$ the operator $J$ has no eigenvalue. On $\mathbb{C}^2$ its eigenvalues are exactly $i$ and $-i$.
:::

A matrix with entries in a field $K$ can also be read over any larger field $L$. Then it acts on columns with entries in $L$. The polynomial stays the same, but it may have more roots in $L$ than in $K$.

:::atom lin.turn.extension | Eigenvalues in a larger field
Let $A$ be a square matrix with entries in a field $K$, and let $L$ be a field that contains $K$. The *spectrum of $A$ over $L$* is the set of eigenvalues in $L$ of the operator $x \mapsto Ax$ on columns with entries in $L$. It contains the spectrum over $K$ and may be larger.
:::

The entries $0$, $1$ and $-1$ exist in every field. So the quarter turn can be read over every field, and the equation $t^2 + 1 = 0$ does not need complex numbers. Calculate [modulo $5$][^five]: there $2^2 = 4 = -1$. So $2$ is an eigenvalue of the quarter turn, and $J(1, 2) = (2, -1) = (2, 4) = 2 \cdot (1, 2)$.

[^five]: ![five]
  The plane over the numbers modulo $5$ has $25$ points, with $0$ at the lower left. The large dots are the line $y = 2x$: it leaves at one edge and comes back at the other. The quarter turn keeps it, and leads its four other points around.

*Whether a map keeps a line is a question about the map and about the numbers.*

::live lin-invariant/own-field

::drills fields

## Where there is always one

For an eigenvalue one needs a root of a polynomial. Over the complex numbers every polynomial of degree at least $1$ [has a root][^fta]. So every operator on a complex space of finite dimension $n \ge 1$ has an eigenvalue, for its characteristic polynomial has the degree $n$.

[^fta]: This is the fundamental theorem of algebra. We use it here and do not prove it.

That was quick, because the determinant did the work. Here is a proof that does without it. It shows more clearly where the finite dimension is needed.

:::pause
Take any vector $v \ne 0$ in a space of dimension $n$, and look at $v, Tv, T^2v, \dots, T^nv$. What do you know about these vectors?
+++
They are $n + 1$ vectors in a space of dimension $n$. So there is a relation

$$a_0v + a_1Tv + \dots + a_nT^nv = 0,$$

in which not all $a_i$ are $0$. With the polynomial $f(t) = a_0 + a_1t + \dots + a_nt^n$ one writes it as $f(T)v = 0$.
:::

The polynomial $f$ is not a constant, since a constant $a_0 \ne 0$ would give $a_0v \ne 0$. Over the complex numbers it has a root. Split off a factor $t - \lambda$, then one from the quotient, and so on. So $f$ is a product of factors of degree $1$ and a constant, and

$$c\,(T - \lambda_1)\cdots(T - \lambda_m)\,v = 0$$

with $c \ne 0$ and $m \ge 1$.

:::pause
Where in this line is an eigenvector hidden?
+++
Apply the factors to $v$ one after the other, from the right. At the beginning the vector is $v \ne 0$, and at the end it is $0$. Let $w$ be the last vector that is not $0$. The next factor $T - \lambda$ sends it to $0$. So $Tw = \lambda w$.
:::

The proof used only one property of the complex numbers: every polynomial of degree at least $1$ has a root.

:::atom grp.linear.eigenvalue-over-algebraically-closed-field | A field with enough roots gives an eigenvalue
Let $K$ be an algebraically closed field, that is, a field in which every polynomial of degree at least $1$ has a root. Let $V \ne \{0\}$ be a vector space of finite dimension over $K$. Then every operator on $V$ has an eigenvalue in $K$.
:::

:::atom lin.invariant.false-everywhere | Has every operator on a complex space an eigenvector?
Every operator on a vector space $V \ne \{0\}$ over $\mathbb{C}$ has an eigenvector.
:::

This is false, because the word "finite" is missing. Multiply the complex polynomials by $t$. The vectors $1, t, t^2, \dots$ are independent, so there is no relation between them, and the proof does not even begin. In fact $tf = \lambda f$ is impossible for $f \ne 0$, because $tf$ has a larger degree. This holds for the polynomials over any other field too.

::drills always

## What a real operator keeps

Over the real numbers not every polynomial has a root. But every real polynomial of degree at least $1$ is a constant times a product of real factors of degree $1$ and [degree $2$][^pairs]. How far does the same proof go?

[^pairs]: If $z$ is a complex root that is not real, then $\bar z$ is a root too, because the coefficients are real. The product $(t - z)(t - \bar z)$ has real coefficients.

:::pause
Go through the factors as before. The last vector $w \ne 0$ may now meet a factor $T^2 + bT + c$ that sends it to $0$. What does $T$ do with $w$ and $Tw$?
+++
$T$ sends $w$ to $Tw$, and $Tw$ to $T^2w = -b\,Tw - c\,w$. Both images lie in the span of $w$ and $Tw$. So $T$ maps this span into itself. It is a plane, or a line if $Tw$ is a multiple of $w$.
:::

If the dimension $n$ is odd, there is more. The characteristic polynomial $t^n + \cdots$ is then negative for $t$ far to the left and positive for $t$ far to the right. In between [it is $0$][^between] somewhere.

[^between]: This is the intermediate value theorem for continuous functions.

A subspace that $T$ maps into itself is called *invariant*.

:::atom lin.invariant.real | Invariant lines and planes over the real numbers
Let $V$ be a real vector space of finite dimension $n \ge 1$, and let $T$ be an operator on $V$.

(a) $V$ has a subspace of dimension $1$ or $2$ that is invariant under $T$.

(b) If $n$ is odd, $T$ has a real eigenvalue, so there is an invariant line.
:::

So one relation leads to two theorems, and a polynomial of odd degree leads to a third:

::proofs three-goals

A complex eigenvector shows the real plane directly. Let $A$ be a real matrix, and let $u + iw$ be an eigenvector for $a + bi$, where $u, w$ are real columns and $a, b$ real numbers with $b \ne 0$. Compare the real and the imaginary parts of $A(u + iw) = (a + bi)(u + iw)$:

$$Au = au - bw, \qquad Aw = bu + aw .$$

So $A$ maps the real span of $u$ and $w$ into itself. This span is a plane. For otherwise $u + iw$ would be a complex multiple of one real column $r \ne 0$, and then $Ar = (a + bi)\,r$. But $Ar$ is real, and $b \ne 0$. For the quarter turn $u = (1, 0)$, $w = (0, 1)$ and $a + bi = i$.

Here is a second example. Let $P(x, y, z) = (z, x, y)$ on $\mathbb{R}^3$. It keeps the line of $(1, 1, 1)$, with the eigenvalue $1$. It also keeps the plane $x + y + z = 0$, and turns it by [a third of a full turn][^third]. The eigenvalues over $\mathbb{C}$ are the three solutions of $t^3 = 1$. The line has the eigenvalue $1$. The other two are the roots of $t^2 + t + 1$, the characteristic polynomial of $P$ on the plane.

[^third]: ![third]
  Look from $(1, 1, 1)$ towards $0$. The line is the dot in the middle, and one sees the plane $x + y + z = 0$ from the front. The three axes appear at equal angles, and $P$ sends each to the next.

::drills real

## Two products

Let $A$ and $B$ be square matrices of the same size over a field. In general $AB \ne BA$. What do the two products have in common?

:::pause
Let $ABv = \lambda v$ with $v \ne 0$ and $\lambda \ne 0$. Find an eigenvector of $BA$.
+++
Take $Bv$. Indeed $BA(Bv) = B(ABv) = \lambda Bv$. And $Bv \ne 0$, for otherwise $\lambda v = A(Bv) = 0$.
:::

For $\lambda = 0$ use determinants: $\det(AB) = \det(BA)$, so if one of the products has the eigenvalue $0$, the other has it too. So for matrices the eigenvalues are the [same][^infinite]. Even more is true:

[^infinite]: In infinite dimension the value $0$ can belong to one product only. Integrate a real polynomial from $0$ and then differentiate it: nothing has changed. In the other order the constants go to $0$.

:::atom lin.charpoly.ab-ba | AB and BA have the same characteristic polynomial
Let $A$ and $B$ be $n$ by $n$ matrices over a commutative ring $R$. Then $\chi_{AB} = \chi_{BA}$ in $R[t]$. In particular $AB$ and $BA$ have the same trace and the same determinant.
:::

:::aloud
$\chi_{AB}$ | chi A B
:::

The rows can be handled in the same way if the entries are polynomials. So for the proof put both products into one matrix of twice the size, $M = \begin{pmatrix} tI & A \\ B & I \end{pmatrix}$. Subtract from the upper rows $A$ times the lower rows:

$$\begin{pmatrix} tI - AB & 0 \\ B & I \end{pmatrix}.$$

This does not change the determinant, so $\det M = \chi_{AB}(t)$.

Now take $M$ again, multiply the lower rows by $t$, and subtract $B$ times the upper rows:

$$\begin{pmatrix} tI & A \\ 0 & tI - BA \end{pmatrix}.$$

The first step multiplies the determinant by $t^n$, so $t^n\det M = t^n\chi_{BA}(t)$. Cancel $t^n$, which only shifts the coefficients. So $\chi_{AB} = \chi_{BA}$. The trace is minus the coefficient of $t^{n-1}$ (for $n \ge 1$), and the determinant comes from $t = 0$.

:::pause
Must $AB$ and $BA$ then be matrices of one operator in two bases? Try $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$.
+++
No. Here $AB = B$ and $BA = 0$. In every basis the zero operator has the matrix $0$. Both products have the characteristic polynomial $t^2$, but they do not belong to one operator.
:::

So the characteristic polynomial does not know everything about an operator. If $A$ can be inverted, there is no such difference: then $BA = A^{-1}(AB)A$.

::live lin-invariant/own-products

::drills products

:::write whole-proof proof | An eigenvector without determinants
Let $V$ be a complex vector space of finite dimension $n \ge 1$, and let $T$ be an operator on $V$. Use that every complex polynomial of degree at least $1$ is a constant times a product of factors $t - \lambda$. Prove without looking back, and without determinants:

(a) $T$ has an eigenvector.

(b) Where do you use that the dimension is finite? Give an operator on a complex space $V \ne \{0\}$ that has no eigenvector.
+++ hint
(a) Take $v \ne 0$ and the vectors $v, Tv, \dots, T^nv$.
+++
(a) Choose $v \ne 0$. The $n + 1$ vectors $v, Tv, \dots, T^nv$ are dependent, so $f(T)v = 0$ for a polynomial $f \ne 0$. It is not constant, because $v \ne 0$. So $f = c\,(t - \lambda_1)\cdots(t - \lambda_m)$ with $c \ne 0$ and $m \ge 1$, and

$$(T - \lambda_1)\cdots(T - \lambda_m)\,v = 0 .$$

Apply the factors one after the other, beginning on the right. The first vector is $v \ne 0$ and the last is $0$. Let $w$ be the last one that is not $0$, and $T - \lambda$ the factor that is applied to it. Then $Tw = \lambda w$ and $w \ne 0$.

(b) It is used for the relation. On the complex polynomials let $T(f) = tf$. If $f \ne 0$, then $tf$ has a larger degree than every $\lambda f$. So $T$ has no eigenvector.
:::

:::recall guess
This was your guess about number systems and spaces:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Eigenvalues do not depend on the basis, but they depend on the field. A larger field can only add some.
- On a complex space of finite dimension at least $1$ every operator has an eigenvector. The reasons are a relation between $v, Tv, T^2v, \dots$, and that a complex polynomial can be taken apart into factors of degree $1$.
- A real operator in finite dimension at least $1$ keeps a line or a plane, and always a line if the dimension is odd.
- In infinite dimension there may be no eigenvector, whatever the field.
- $AB$ and $BA$ have the same characteristic polynomial. They need not be matrices of the same operator.
:::

## Problems

:::write ball proof | The ball in the middle
A ball lies in the middle of a football field. During the first half it is kicked around, and before the second half it is put back to the middle, turned in some way. Show that there are two opposite points on its surface that are again at the same places as at the beginning.

You may use: the change is a linear map of $\mathbb{R}^3$ with a matrix $A$ for which $A^TA = I$ and $\det A = 1$.

(a) Show that $\det(A - I) = \det(I - A^T)$. (Take $A$ out of $A - I = A - AA^T$.)

(b) Show that $\det(I - A) = -\det(A - I)$. Where do you use the number three?

(c) Finish the proof. Does the same hold in the plane? And in dimension $5$, if the change has the same two properties?
+++ hint
(a) $A^TA = I$ gives $AA^T = I$ too. (b) What does a factor $-1$ in every row do to a determinant? (c) A matrix and its transpose have the same determinant.
+++
(a) A square matrix with $A^TA = I$ is invertible with the inverse $A^T$, so $AA^T = I$. Then $A - I = A - AA^T = A(I - A^T)$, and $\det A = 1$.

(b) $I - A = -(A - I)$. Each of the three rows gives a factor $-1$, so $\det(I - A) = (-1)^3\det(A - I)$.

(c) $I - A^T$ is the transpose of $I - A$. So by (a) and (b)

$$\det(A - I) = \det(I - A) = -\det(A - I) .$$

Hence $\det(A - I) = 0$, and $1$ is an eigenvalue of $A$. An eigenvector $v$ is fixed, and so are the two points of the ball's surface on the line of $v$. In the plane it fails: the quarter turn has both properties and fixes only $0$. In dimension $5$ it holds, because $(-1)^5 = -1$.
:::

:::write three-numbers proof | Numbers in three dimensions
The complex numbers give a multiplication on the real plane. Is there one on $\mathbb{R}^3$? We ask for very little: a product $x \cdot y$ of vectors in $\mathbb{R}^n$ that is linear in $x$ and linear in $y$, and for which $x \cdot y = 0$ only if $x = 0$ or $y = 0$.

(a) Let $a \ne 0$. Show that $L_a(y) = a \cdot y$ is an invertible operator.

(b) Let $a, b$ be independent. Show that $L_a^{-1}L_b$ has no eigenvector.

(c) For which $n$ does (b) show that there is no such product? What do you get for $\mathbb{C}$ in place of $\mathbb{R}$?
+++ hint
(b) If $L_bv = \lambda L_av$, bring everything to one side and use that the product is linear in the first factor.
+++
(a) $L_a$ is linear. If $a \cdot y = 0$, then $y = 0$, because $a \ne 0$. So $L_a$ is injective, and in finite dimension it is then invertible.

(b) Suppose $L_a^{-1}L_bv = \lambda v$ with $v \ne 0$. Then $b \cdot v = \lambda\,(a \cdot v)$, so $(b - \lambda a) \cdot v = 0$. Hence $b = \lambda a$. But $a$ and $b$ are independent.

(c) If $n$ is odd, each operator on $\mathbb{R}^n$ has an eigenvector. If also $n \ge 3$, there are independent $a, b$, and this contradicts (b). So there is no such product for $n = 3, 5, 7, \dots$ For even $n$ this argument says nothing, and for $n = 2$ there is a product. Over $\mathbb{C}$ every operator has an eigenvector, so there is none for any $n \ge 2$, if it has to be linear over $\mathbb{C}$ in both factors.
:::

:::write commute proof | Operators that commute
Let $S$ and $T$ be operators on a complex vector space $V$ of finite dimension at least $1$, with $ST = TS$.

(a) Let $\lambda$ be an eigenvalue of $T$, and let $E$ be the set of all $v$ with $Tv = \lambda v$. Show that $S$ maps the subspace $E$ into itself.

(b) Show that $S$ and $T$ have a common eigenvector.

(c) Show the same for any finite list of operators that commute with each other. What does it say about a finite commutative group of linear maps?

(d) Find two operators on $\mathbb{C}^2$ without a common eigenvector.
+++ hint
(b) The operator $S$ on the space $E$ alone is again an operator on a complex space. (c) Go from $k$ operators to $k + 1$. What must be shown about the common eigenvectors of the first $k$?
+++
(a) If $Tv = \lambda v$, then $T(Sv) = S(Tv) = \lambda\,Sv$. So $Sv \in E$.

(b) $T$ has an eigenvalue $\lambda$. Its space $E$ is not $\{0\}$ and has finite dimension. So $S$, taken as an operator on $E$, has an eigenvector $v \in E$. It is also an eigenvector of $T$, since $v \ne 0$ and $Tv = \lambda v$.

(c) For one operator this is the theorem. Suppose that $T_1, \dots, T_k$ have a common eigenvector, for the eigenvalues $\lambda_1, \dots, \lambda_k$. Let $E$ be the space of all $v$ with $T_iv = \lambda_iv$ for $i = 1, \dots, k$. It is not $\{0\}$, and as in (a) the next operator $T_{k + 1}$ maps it into itself. So it has an eigenvector in $E$. For a finite commutative group of linear maps this means: there is a line that all of them keep.

(d) $S(x, y) = (x, 2y)$ and $T(x, y) = (y, x)$. The eigenvectors of $S$ lie on the two axes, and $T$ exchanges the axes.
:::
