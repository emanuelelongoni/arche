---
id: dev.lin.forms.inertia.no-more-plus
title: What do the signs of a real form mean?
status: draft
commission: the reading "what-signs-real-form-mean" of the inquiry "quadratic" in docs/proposals/levels (issue 1651)
checks: dev.lin.forms.inertia.no-more-plus/checks/
mathematics: dev.lin.forms.inertia.no-more-plus/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Two people complete the squares in the same form.

$$\begin{aligned} x^2 + 6xy + y^2 &= (x + 3y)^2 - 8y^2, \\ x^2 + 6xy + y^2 &= 2(x + y)^2 - (x - y)^2 . \end{aligned}$$

Both are right, and their coefficients are different. But both have one plus and one minus. Is this an accident? Could a third person, with more skill, get two plus signs?

Here one sees at once that this is impossible. With two plus signs the form would have only positive values away from $0$. But at $(1, -1)$ its value is $-4$.

Now take three variables. Somebody has found one plus and two minus signs, as [for $xy + yz + zx$](/read/dev.lin.forms.diagonal.table-of-squares). Could somebody else get two plus signs and one minus? Such a form has positive and negative values in either case.

:::write guess line | Write your guess
Can $u^2 - v^2 - w^2$ become $x^2 + y^2 - z^2$ in other coordinates over the real numbers? If not, what is it that the one has and the other has not?
:::

## A line inside, a plane outside

Look at the places where $u^2 - v^2 - w^2$ is zero. They form [a double cone][^cone] around the $u$-axis. Inside the cone the form is positive, and outside it is negative.

[^cone]: ![cone]
  Inside the double cone $u^2 > v^2 + w^2$. Apart from the point $0$, the $u$-axis lies inside. The plane $u = 0$ touches the cone only in the point $0$.

A line through $0$ can lie inside the cone, except for the point $0$ itself. Can a whole plane, except the point $0$, lie inside?

:::pause
Let $W$ be the plane $u = 0$, and $U$ any plane through $0$. What do you know about $U$ and $W$ in a space of dimension three? What does this say about the values on $U$?
+++
Two planes through $0$ in a space of dimension three [have a line in common][^meet]. On $W$ the form is $-v^2 - w^2 \le 0$. So on $U$ there is a vector $\ne 0$ whose value is not positive. No plane lies inside.
:::

[^meet]: In a space of dimension $n$ two subspaces $U$ and $W$ with $\dim U + \dim W > n$ have a vector $\ne 0$ in common. [How much must two subspaces share?](/read/dev.lin.dimension.meeting.forced-to-share)

But the form $x^2 + y^2 - z^2$ is positive on the plane $z = 0$, away from $0$. *Whether there is such a plane has nothing to do with coordinates.* So the two forms are not the same.

:::recall guess
The one is positive on a plane, and the other is not:
:::

We have not used much: a positive part and a part that is not positive, which together fill the space.

:::atom lin.forms.inertia | Sylvester's law of inertia
Let $q$ be a quadratic form on a real vector space $V$ of finite dimension. In every basis in which $q$ is diagonal, the numbers of positive, negative and zero coefficients are the same. The number of positive coefficients is the largest dimension of a subspace on which $q(v) > 0$ for all $v \ne 0$.
:::

:::write inertia proof | Subspaces that cannot meet
Let $q$ be diagonal in the basis $e_1, \dots, e_n$ with $p$ positive, $m$ negative and $z$ zero coefficients. Prove both sentences of the theorem.
+++ hint
Which subspace of dimension $p$ do you know? Which one of dimension $n - p$? For the negative coefficients look at $-q$.
+++
On the span of the $e_i$ with positive coefficients $q$ is positive away from $0$. Its dimension is $p$. Let $U$ be any subspace on which $q$ is positive away from $0$, and let $W$ be the span of the other $e_i$. On $W$ we have $q \le 0$. So $U$ and $W$ have only $0$ in common, and $\dim U + (n - p) \le n$. So $\dim U \le p$. This proves the second sentence.

The largest dimension of such a subspace does not depend on a basis, so $p$ does not either. For $m$ use the same with $-q$. And $z = n - p - m$.
:::

For each coefficient $a \ne 0$ take the new coordinate $x^\prime = \sqrt{|a|}\,x$. Then $ax^2$ is $x^{\prime2}$ or $-x^{\prime2}$, so every coefficient that is not $0$ becomes $1$ or $-1$. So for real forms on spaces of the same finite dimension the question of this inquiry has an answer: *two forms are the same in different coordinates exactly if they have equally many plus signs and equally many minus signs.*

This also gives freedom. To count the signs one may choose the way that is easiest for this form, and one need not even complete squares. It is enough to find large subspaces.

::drills signs

::live lin-forms/own-form show=signs

## A trap on the diagonal

The matrix of $x^2 + 6xy + y^2$ is $\begin{pmatrix} 1 & 3 \\ 3 & 1 \end{pmatrix}$. On its diagonal are two positive numbers, and still there is a minus sign. The entries on the diagonal are only the values at the vectors of the basis. *They do not know what happens between them.*

When has a form only plus signs? Then it is *positive definite*: $q(v) > 0$ for all $v \ne 0$. For size two, completing the square gives the answer. If $a \ne 0$,

$$\begin{aligned} &ax^2 + 2bxy + cy^2 \\ &\quad= a\Bigl(x + \frac bay\Bigr)^2 + \frac{ac - b^2}ay^2 . \end{aligned}$$

Both signs are plus exactly if $a > 0$ and $ac - b^2 > 0$. (If $a = 0$, the value at $(1, 0)$ is $0$, and the form is not positive definite.) These are two determinants: the first entry, and the whole matrix.

:::atom lin.forms.definite-minors | Sylvester's criterion
Let $A$ be a real symmetric matrix of size $n$, and let $d_k$ be the determinant of the $k$ by $k$ matrix in its upper left corner, for $1 \le k \le n$. Then $x^{\mathsf T}Ax > 0$ for all $x \ne 0$ if and only if $d_1, \dots, d_n$ are all positive.
:::

One direction is short. If the form is positive definite, it is so on the first $k$ coordinates. There it has a basis with positive coefficients, and [a new basis changes the determinant by the square of a number that is not $0$](/read/dev.lin.forms.diagonal.table-of-squares). So $d_k > 0$.

For the other direction [add one dimension at a time][^interlace]. Suppose that the form is already positive definite on the span $U$ of the first $n - 1$ vectors of the basis. Then we can write the last one as $e_n = u + w$, with $u$ in $U$ and $w$ perpendicular to $U$. Replace $e_n$ by $w$.

[^interlace]: There is a second proof, with eigenvalues. If one adds a row and a column to a symmetric matrix, the old eigenvalues lie between the new ones. So if all the old ones are positive, at most the smallest of the new ones can fail. The determinant is the product of all of them, and it shows the sign.

:::pause
What does the matrix of the form look like in the basis $e_1, \dots, e_{n - 1}, w$? What is its determinant, compared with $d_n$? Conclude.
+++
In the corner stands the matrix of the form on $U$, then come zeros, and in the last place $q(w)$. We added to $e_n$ a vector of $U$, so the change of basis has the determinant $1$. So

$$d_n = d_{n - 1}\,q(w) .$$

If $d_{n - 1}$ and $d_n$ are positive, then $q(w) > 0$. A vector is $u^\prime + cw$ with $u^\prime$ in $U$, and its value is $q(u^\prime) + c^2q(w)$. This is positive, unless the vector is $0$.
:::

The proof gives more than it promised. Let no $d_k$ be $0$. Then [the splitting works at every step][^every-step], also if the form on $U$ is not positive. So the form has in suitable coordinates the coefficients

$$d_1,\ \frac{d_2}{d_1},\ \frac{d_3}{d_2},\ \dots,\ \frac{d_n}{d_{n - 1}} .$$

So the determinants count the minus signs too.

[^every-step]: Let $b$ be the symmetric product, and $U$ the span of the first $k - 1$ vectors of the basis. The matrix of $b$ on $U$ has the determinant $d_{k - 1} \ne 0$. So there is exactly one $u$ in $U$ with $b(u, v) = b(e_k, v)$ for all $v$ in $U$: these are $k - 1$ linear equations with an invertible matrix. Then $w = e_k - u$ is perpendicular to $U$, and $d_k = d_{k - 1}\,q(w)$. For $k = 1$ put $d_0 = 1$.

::live lin-forms/corners

## Three directions in space

Three arrows of length one, and the angle between any two of them is the same. How large can it be, if the three do not lie in one plane?

:::pause
Let $c$ be the cosine of the angle. Write down the matrix of the products of the three arrows. What must be true of it? You may use that its determinant is $(1 - c)^2(1 + 2c)$.
+++
The arrows are independent. So the form $q(x_1, x_2, x_3) = \|x_1v_1 + x_2v_2 + x_3v_3\|^2$ is positive definite. Its matrix has $1$ on the diagonal and $c$ everywhere else. So $1 - c^2 > 0$ and $(1 - c)^2(1 + 2c) > 0$, that is $-\frac12 < c < 1$. *The angle is less than $120$ degrees.* At $120$ degrees the three arrows have fallen into a plane.

Conversely, if $-\frac12 < c < 1$, the form is positive definite, and [an orthonormal basis for it][^arrows] turns the three vectors of the standard basis into such arrows.
:::

[^arrows]: The space $\mathbb{R}^3$ with the length given by $q$ looks like $\mathbb{R}^3$ with the usual length. [Gram and Schmidt](/read/dev.lin.nearest.steps.parabola-and-lines) give the coordinates.

## Almost positive

What if $q(v) \ge 0$ is enough for us? Then surely $d_1, \dots, d_n \ge 0$ is the test.

:::atom lin.forms.false-semidefinite | A test for forms that are never negative?
Let $A$ be a real symmetric matrix whose corner determinants $d_1, \dots, d_n$ are all at least $0$. Then $x^{\mathsf T}Ax \ge 0$ for all $x$.
:::

:::pause no
Is this true? The smallest case that can go wrong has size two.
+++
Take $A = \begin{pmatrix} 0 & 0 \\ 0 & -1 \end{pmatrix}$. Both determinants are $0$, and the value at $(0, 1)$ is $-1$. In the proof we would have to divide by $d_{n - 1}$. *After a corner determinant $0$ one can no longer read off the next sign.*
:::

One can repair it with a little push. The form is never negative exactly if $A + \varepsilon I$ is positive definite for every $\varepsilon > 0$. For then $x^{\mathsf T}Ax + \varepsilon\|x\|^2 > 0$ for every $\varepsilon > 0$ and $x \ne 0$, and so $x^{\mathsf T}Ax \ge 0$. The other direction is clear.

::live lin-forms/corners show=push

::drills corners

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The number of plus signs is the largest dimension of a subspace on which the form is positive away from $0$. So it does not depend on the way.
- The reason is that such a subspace and one on which the form is nowhere positive have only $0$ in common.
- Real forms on spaces of the same finite dimension are the same exactly if their signs agree in number.
- A form is positive definite exactly if all corner determinants are positive. The entries on the diagonal are not enough.
- With "at least $0$" in the place of "positive" the test is wrong.
:::

## Problems

::problem x.lin.forms.two-at-once

:::write no-way-around proof | No way around zero
Let $A_t$ for $0 \le t \le 1$ be real symmetric matrices of size $n$ whose entries are continuous functions of $t$. Let $\det A_t \ne 0$ for all $t$.

(a) Let $q_t(x) = x^{\mathsf T}A_tx$. Suppose that for one time $s$ the form $q_s$ is positive on a subspace $U$ away from $0$. Show that $q_t$ is so too for all $t$ near to $s$.

(b) Show that the number of plus signs of $q_t$ is the same for all $t$.

(c) So how many pieces has the set of real symmetric matrices of size $n$ with determinant $\ne 0$, if two matrices belong to one piece when such a path joins them? You may use that every real matrix with positive determinant can be joined to $I$ by a path of invertible matrices.
+++ hint
(a) On the vectors of length one in $U$ the form $q_s$ has a smallest value. (b) Do the same for the minus signs. What is the sum of the two numbers?
+++
(a) If $U = \{0\}$ there is nothing to show. Otherwise the vectors of length one in $U$ form a closed bounded set, and on it $q_s$ has a smallest value $\mu > 0$. For $t$ near to $s$ all entries of $A_t - A_s$ are so small that $|q_t(x) - q_s(x)| < \mu$ for all $x$ of length one. Then $q_t(x) > 0$ for all $x$ of length one in $U$, and so for all $x \ne 0$ in $U$.

(b) Let $p(t)$ and $m(t)$ be the numbers of signs. By (a) $p(t) \ge p(s)$ for $t$ near to $s$, and with $-q$ also $m(t) \ge m(s)$. As the determinant is not $0$, there is no zero coefficient, and $p(t) + m(t) = n = p(s) + m(s)$. So $p(t) = p(s)$ near to $s$. A function on the interval that is constant near each point is constant.

(c) $n + 1$, one for each number of plus signs from $0$ to $n$. By (b) different numbers give different pieces. If $A$ has $p$ plus signs, then $A = P^{\mathsf T}EP$, where $E$ is diagonal with $p$ entries $1$ and then $n - p$ entries $-1$. We may take $\det P > 0$: otherwise change the sign of the first row of $P$, and $P^{\mathsf T}EP$ stays the same. A path $P_t$ from $P$ to $I$ gives the path $P_t^{\mathsf T}EP_t$ from $A$ to $E$. *On such a path of symmetric matrices the number of plus signs can change only where the determinant is $0$.* (For $n = 0$ there is one matrix and one piece.)
:::
