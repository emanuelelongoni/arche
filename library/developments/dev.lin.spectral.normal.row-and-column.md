---
id: dev.lin.spectral.normal.row-and-column
title: Which complex operators have an orthonormal basis of eigenvectors?
status: draft
commission: the reading "which-complex-operators-have-orthonormal" of the inquiry "spectral" in docs/proposals/levels (issue 1297)
checks: dev.lin.spectral.normal.row-and-column/checks/
mathematics: dev.lin.spectral.normal.row-and-column/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A quarter turn of the plane keeps no line. So it has no real eigenvector. But its matrix $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ also acts on pairs of complex numbers, and there

$$J(1, i) = -i(1, i), \qquad J(1, -i) = i(1, -i) .$$

The two eigenvectors are perpendicular: $1 \cdot 1 + i \cdot \overline{(-i)} = 1 + i^2 = 0$. For a real symmetric matrix this would be [no surprise][^symmetric]. But $J$ is not symmetric. What does it have instead?

[^symmetric]: Eigenvectors of a self-adjoint operator for different eigenvalues are perpendicular. See [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.symmetric.tilted-ellipse)

:::write guess line | Three candidates
Each of these matrices has two different eigenvalues, so it has a basis of eigenvectors in $\mathbb{C}^2$. For which of them are the two eigenvectors perpendicular?

$$\begin{pmatrix} 1 & 2 \\ -2 & 1 \end{pmatrix}, \qquad \begin{pmatrix} 1 & 2 \\ 0 & 3 \end{pmatrix}, \qquad \begin{pmatrix} 1 & i \\ i & 1 \end{pmatrix}$$
:::

## Triangles without losing a right angle

Begin with any operator $T$ on a complex space of finite dimension. There is always a basis in which its matrix is [upper triangular][^flag]. Can one have right angles too?

[^flag]: For each $k$ the first $k$ vectors of the basis then span a space that $T$ keeps, that is, maps into itself. See [Which triangles can be reached?](/read/dev.lin.invariant.flag.point-line-plane)

The last vector $u$ of such a basis is special. The others span a space that $T$ keeps, and $u$ should be perpendicular to it.

:::pause
Let $u$ be an eigenvector of the [adjoint][^adjoint], $T^*u = \mu u$. Show that $T$ keeps the space of all vectors perpendicular to $u$.
+++
Let $\langle w, u \rangle = 0$. Then $\langle Tw, u \rangle = \langle w, T^*u \rangle = \overline\mu\langle w, u \rangle = 0$.
:::

[^adjoint]: $\langle Tv, w \rangle = \langle v, T^*w \rangle$ for all $v, w$. In an orthonormal basis the matrix of $T^*$ is the conjugate transpose. See [What is the adjoint of an operator?](/read/dev.lin.spectral.adjoint.tests-for-an-equation)

Over the complex numbers $T^*$ has an eigenvector, if the space is not $\{0\}$. So we put it last, and go on in the space perpendicular to it, with the operator that $T$ gives there.

:::atom lin.spectral.schur | Schur's triangular form
Let $T$ be an operator on a complex inner product space $V$ of finite dimension. There is an orthonormal basis of $V$ in which the matrix of $T$ is upper triangular.
:::

There is a second way to see it. Take any basis in which $T$ is triangular, and make it orthonormal [step by step][^gram]. This does not change the space that the first $k$ vectors span.

[^gram]: With the procedure of Gram and Schmidt. See [What does the procedure of Gram and Schmidt give?](/read/dev.lin.nearest.steps.parabola-and-lines)

::proofs two-ways

:::pause
The matrix $A = \begin{pmatrix} 3 & -1 \\ 1 & 1 \end{pmatrix}$ has only the eigenvalue $2$, and its eigenvectors are the multiples of $(1, 1)$ other than $0$. Find its matrix in the orthonormal basis $\frac{1}{\sqrt2}(1, 1), \frac{1}{\sqrt2}(1, -1)$.
+++
$A(1, 1) = 2(1, 1)$ and $A(1, -1) = (4, 0) = 2(1, 1) + 2(1, -1)$. So the matrix is $\begin{pmatrix} 2 & 2 \\ 0 & 2 \end{pmatrix}$.
:::

So a triangle can always be had. When is it a diagonal?

::drills triangles

Turn a basis of your own until a triangle appears.

::live lin-spectral/turn-basis

## A row as long as its column

Suppose that $T$ has an orthonormal basis of eigenvectors. In this basis the matrix of $T$ is diagonal. So is the matrix of $T^*$, its conjugate transpose. Diagonal matrices commute. So

$$T^*T = TT^* .$$

This is a condition that one can check in any orthonormal basis, without knowing an eigenvector. An operator that satisfies it is called [*normal*][^normal]. For the quarter turn $T^*$ is the quarter turn back, and both products are $1$.

[^normal]: The word has nothing to do with normal subgroups. Self-adjoint operators are normal, for there both products are $T^2$.

What does the condition mean? Calculate two lengths.

:::pause
Write $\|Tv\|^2$ and $\|T^*v\|^2$ as products of some vector with $v$.
+++
$\|Tv\|^2 = \langle Tv, Tv \rangle = \langle T^*Tv, v \rangle$, and $\|T^*v\|^2 = \langle TT^*v, v \rangle$.
:::

So if $T$ is normal, $Tv$ and $T^*v$ are equally long for every $v$. The converse holds too.

:::atom lin.spectral.normal-criterion | Normal means equal lengths
Let $T$ be an operator on an inner product space $V$ of finite dimension over $\mathbb{R}$ or $\mathbb{C}$. Then $T$ is normal if and only if $\|Tv\| = \|T^*v\|$ for every $v \in V$.
:::

For the converse put $S = T^*T - TT^*$. If the lengths are equal, then $\langle Sv, v \rangle = 0$ for all $v$. Does it follow that $S = 0$?

:::atom lin.spectral.false-zero-form | Must an operator with this property be zero?
Let $T$ be an operator on an inner product space of finite dimension over $\mathbb{R}$. If $\langle Tv, v \rangle = 0$ for all $v$, then $T = 0$.
:::

This is false, and the quarter turn shows it: it makes every vector perpendicular to where it was. But $S$ is self-adjoint, and this saves the proof.

:::pause
Let $S$ be self-adjoint, and $\langle Sv, v \rangle = 0$ for all $v$. Put $v + w$ in the place of $v$, and then $w = Sv$.
+++
$0 = \langle S(v + w), v + w \rangle = \langle Sv, w \rangle + \langle Sw, v \rangle$, and $\langle Sw, v \rangle = \langle w, Sv \rangle$. For $w = Sv$ both terms are $\|Sv\|^2$. So $Sv = 0$ for all $v$.
:::

Now look at a matrix in an orthonormal basis $e_1, \dots, e_n$. Its column $k$ is $Te_k$. And $T^*e_k$ is the row $k$, with its entries conjugated. So for a normal operator *each row is as long as the column with the same number*. The second matrix of your guess fails at once: its first row $(1, 2)$ is longer than its first column $(1, 0)$.

::drills lengths

## Nothing is left beside the diagonal

Put the two parts together. Let $T$ be normal, and take an orthonormal basis in which its matrix [is triangular][^corner].

[^corner]: ![corner]
  The first row and the first column of a triangular matrix. Compare their lengths. (The letters stand for any numbers, and equal letters may stand for different ones.)

:::pause
What can you say about the first row? And then about the second?
+++
The first column is $(a_{11}, 0, \dots, 0)$, and the first row is $(a_{11}, a_{12}, \dots, a_{1n})$. They have the same length: $|a_{11}|^2 = |a_{11}|^2 + |a_{12}|^2 + \dots + |a_{1n}|^2$. So all entries of the row after the first are $0$. Then the second column has only its entry on the diagonal, and the second row is as long. And so on.
:::

:::atom lin.spectral.normal | The spectral theorem for normal operators
Let $T$ be an operator on a complex inner product space $V$ of finite dimension. The following are equivalent.

(a) $T$ is normal, that is, $T^*T = TT^*$.

(b) $V$ has an orthonormal basis of eigenvectors of $T$.

(c) In every orthonormal basis in which the matrix of $T$ is upper triangular, this matrix is diagonal.

In particular all three hold if $T$ is self-adjoint, and also if $T^*T = 1$.
:::

For (c) implies (b): by Schur there is an orthonormal basis in which the matrix is triangular. And if $T^*T = 1$, then in finite dimension $TT^* = 1$ too, so $T$ is normal.

So one can decide without solving an equation: multiply two matrices, in both orders, and compare.

*The operators with $T^* = T$ and those with $T^*T = 1$ stand among the normal ones like the real numbers and the numbers of length $1$ among the complex ones.* Read it off the diagonal matrix: a normal $T$ is self-adjoint exactly if all its eigenvalues are real, and it satisfies $T^*T = 1$ exactly if they all have the absolute value $1$.

::drills normal

Look at the two lengths for an operator of your own.

::live lin-spectral/other-side show=lengths

## Several at once

Two diagonal matrices commute. So if two operators have a common basis of eigenvectors, they commute. For normal operators on a complex space of finite dimension the converse is true, and the basis can be orthonormal.

:::pause
Let $ST = TS$ and $Tv = \lambda v$. What is $T(Sv)$?
+++
$T(Sv) = S(Tv) = \lambda Sv$. So $S$ maps the space of all $v$ with $Tv = \lambda v$ into itself.
:::

One splits the space into the eigenspaces of $T$. They are perpendicular to each other, because an orthonormal basis of eigenvectors can be sorted by the eigenvalues. Inside each of them one looks for eigenvectors of $S$. For this $S$ must be normal there too. It is, if $S^*$ also keeps the eigenspaces of $T$: then $S^*$ is the adjoint of $S$ inside each of them, and the two still commute.

:::pause
Let $T$ be normal, and $e_1, \dots, e_n$ an orthonormal basis with $Te_i = \lambda_ie_i$. Find a polynomial $p$ with $T^* = p(T)$. Why does each $S$ that commutes with $T$ also commute with $T^*$?
+++
$T^*e_i = \overline{\lambda_i}e_i$. There are only finitely many different $\lambda_i$, so by interpolation there is a polynomial $p$ with $p(\lambda_i) = \overline{\lambda_i}$ for all $i$. Then $p(T)e_i = p(\lambda_i)e_i = T^*e_i$. And what commutes with $T$ commutes with all its powers, and with their combinations.
:::

If one takes adjoints in $ST^* = T^*S$, one gets $TS^* = S^*T$. So $S^*$ commutes with $T$, and it keeps the eigenspaces of $T$. For more than two operators one goes on in the same way inside the smaller spaces, until each operator is a multiple of $1$ on each of them.

:::atom lin.spectral.normal-commuting | Normal operators that commute
Let $V$ be a complex inner product space of finite dimension, and let $\mathcal{F}$ be a set of normal operators on $V$ that commute with each other. Then

(a) $ST^* = T^*S$ for all $S, T \in \mathcal{F}$,

(b) $V$ has an orthonormal basis whose vectors are eigenvectors of every operator in $\mathcal{F}$.
:::

[Over the real numbers][^real] the same is true for self-adjoint operators.

[^real]: Let $V$ be a real or complex inner product space of finite dimension, and $\mathcal{F}$ a set of self-adjoint operators on $V$ that commute with each other. Then $V$ has an orthonormal basis of common eigenvectors. In quantum mechanics quantities are self-adjoint operators. Those that commute can be known exactly at the same time.

::proofs row-by-row

::drills together

:::write whole-proof proof | From a triangle to a diagonal
Let $V$ be a complex inner product space of finite dimension, and $T$ an operator on $V$. Prove without looking back:

(a) $V$ has an orthonormal basis in which the matrix of $T$ is upper triangular.

(b) If $T^*T = TT^*$, then $\|Tv\| = \|T^*v\|$ for all $v$.

(c) If $T^*T = TT^*$, then the matrix from (a) is diagonal.
+++ hint
(a) Which vector comes last? (c) Compare the length of the first row with that of the first column.
+++
(a) By induction on the dimension $n$. For $n = 0$ there is nothing to do. For $n \ge 1$ the operator $T^*$ has an eigenvector $u$ of length $1$, with $T^*u = \mu u$. If $w$ is perpendicular to $u$, then $\langle Tw, u \rangle = \langle w, \mu u \rangle = 0$. So $T$ keeps the space $W$ perpendicular to $u$. It has the dimension $n - 1$, and so it has an orthonormal basis $e_1, \dots, e_{n-1}$ in which $T$ is triangular. Put $e_n = u$. Then each $Te_k$ is a combination of $e_1, \dots, e_k$.

(b) $\|Tv\|^2 = \langle T^*Tv, v \rangle = \langle TT^*v, v \rangle = \|T^*v\|^2$.

(c) By (b) the row $k$ and the column $k$ of the matrix have the same length, for each $k$. We show for $k = 1, 2, \dots$ that the row $k$ has only $0$ outside the diagonal. Suppose this for all earlier rows. Then the column $k$ has $0$ above the diagonal. Below it there are $0$ too, because the matrix is triangular. So its length is $|a_{kk}|$. The row $k$ has the entry $a_{kk}$ and the same length. So its other entries are $0$.
:::

:::recall guess
This was your guess about the three matrices:
:::

The eigenvectors are perpendicular for the first and the third matrix, which are normal. The first is $1$ plus twice a quarter turn back, and it has the eigenvectors $(1, i)$ and $(1, -i)$. The third is symmetric, but it is not equal to its conjugate transpose. It is normal all the same, with the eigenvectors $(1, 1)$ and $(1, -1)$. The second has the eigenvectors $(1, 0)$ and $(1, 1)$, and they are not perpendicular.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In finite dimension every complex operator has an orthonormal basis in which its matrix is triangular. Put an eigenvector of the adjoint last.
- An operator is normal if it commutes with its adjoint. This means that $Tv$ and $T^*v$ are equally long for every $v$. So in an orthonormal basis each row is as long as the column with the same number.
- A complex operator in finite dimension has an orthonormal basis of eigenvectors exactly if it is normal.
- If normal operators on a complex space of finite dimension commute with each other, there is one orthonormal basis of eigenvectors for all of them.
:::

## Problems

:::write ring proof | Numbers in a ring
$n \ge 3$ persons sit in a ring, numbered $0, 1, \dots, n - 1$. Each has a number. Once in a minute all of them, at the same time, replace their number by the average of the numbers of their two neighbours. Let $S$ be the operator on $\mathbb{C}^n$ that gives to each person the number of the next one: $(Sx)_j = x_{j+1}$, where $n$ is read as $0$.

(a) Show that $S$ is normal. Let $M$ be the operator that takes the numbers to those of one minute later. Write $M$ with $S$ and $S^*$.

(b) Let $\omega = e^{2\pi i/n}$ and $v_k = (1, \omega^k, \omega^{2k}, \dots, \omega^{(n-1)k})$. Show that $v_0, \dots, v_{n-1}$ are eigenvectors of $S$ and of $M$, and that they are perpendicular to each other.

(c) What happens to the numbers after a long time, if $n$ is odd? And if $n$ is even?

(d) Now take any rule by which each person replaces their number by a fixed combination of all numbers, the same rule for each person as seen from their place. Why are $v_0, \dots, v_{n-1}$ eigenvectors of this rule too?
+++ hint
(b) What is $Sv_k$? (c) Which eigenvalues of $M$ have the absolute value $1$? (d) Write the rule with powers of $S$.
+++
(a) $S^*$ gives to each person the number of the one before. So $S^*S = SS^* = 1$. And $M = \frac12(S + S^*)$.

(b) $(Sv_k)_j = \omega^{(j+1)k} = \omega^k(v_k)_j$, also for $j = n - 1$, because $\omega^{nk} = 1$. So $Sv_k = \omega^kv_k$, and $S^* = S^{-1}$ multiplies $v_k$ by $\omega^{-k}$. So $Mv_k = \frac12(\omega^k + \omega^{-k})v_k = \cos\frac{2\pi k}{n}\,v_k$. The numbers $\omega^k$ are different from each other. In an orthonormal basis of eigenvectors of $S$ each of them belongs to one line only, so the lines of the $v_k$ are perpendicular.

(c) Write the numbers at the beginning as $x = \sum c_kv_k$. After $m$ minutes they are $\sum c_k\left(\cos\frac{2\pi k}{n}\right)^mv_k$. For odd $n$ the cosine has the absolute value $1$ only for $k = 0$, and so the numbers tend to $c_0v_0$: all persons tend to the same number. The sum of all numbers never changes, so this is their average. For even $n$ there is also $k = \frac n2$, with the cosine $-1$ and $v_k = (1, -1, 1, -1, \dots)$. Then the persons in even places and those in odd places tend to two values that they exchange every minute. (The two values are equal exactly if $c_{n/2} = 0$.)

(d) The rule is $a_0 + a_1S + \dots + a_{n-1}S^{n-1}$, where $a_j$ is the weight of the person $j$ places further on. Each $v_k$ is an eigenvector of $S$, and so of every polynomial in $S$. *The same waves serve every rule that treats all places alike. To write a list of numbers with them is called the finite Fourier transform.*
:::

:::write both-kept proof | A space and the one perpendicular to it
Let $T$ be an operator on a complex inner product space $V$ of finite dimension.

(a) Let $T$ be normal, and let $T$ keep the subspace $U$. Show that $T$ keeps $U^\perp$ too.

(b) Conversely, suppose that for every subspace $U$ that $T$ keeps, $T$ keeps $U^\perp$ too. Show that $T$ is normal.

(c) Where does (a) use that the dimension is finite? Now let $V$ be instead the space of all lists $(\dots, x_{-1}, x_0, x_1, \dots)$ of complex numbers with only finitely many entries other than $0$, with $\langle x, y \rangle = \sum x_i\overline{y_i}$, and let $T$ push every entry one place to the right. Find a space $U$ that $T$ keeps, while $T$ does not keep $U^\perp$.
+++ hint
(a) Take an orthonormal basis of $U$, and complete it with one of $U^\perp$. Compare the first rows with the first columns.
+++
(a) Let $e_1, \dots, e_k$ be an orthonormal basis of $U$ and $e_{k+1}, \dots, e_n$ one of $U^\perp$. The matrix of $T$ is $\begin{pmatrix} A & B \\ 0 & D \end{pmatrix}$. For each $j \le k$ the row $j$ is as long as the column $j$. Add the squares of these lengths. The first $k$ columns give the squares of the entries of $A$. The first $k$ rows give the same and those of $B$. So $B = 0$, and $T$ keeps $U^\perp$.

(b) By induction on the dimension $n$ we find an orthonormal basis of eigenvectors. In dimension $0$ it is empty. Otherwise there is an eigenvector $u$ of length $1$. $T$ keeps its line, so it keeps $W = u^\perp$. On $W$ the condition holds too: if $T$ keeps a subspace $U$ of $W$, it keeps $U^\perp$ and $W$, and so also the part of $U^\perp$ that lies in $W$. So $W$ has an orthonormal basis of eigenvectors. Together with $u$ it is one of $V$, and $T$ is normal.

(c) The sums of squares in (a) must be finite, so that one can subtract them. In the example $T$ has an adjoint, the push to the left, and $T^*T = TT^* = 1$. Let $U$ consist of all lists with $x_i = 0$ for $i < 0$. $T$ keeps $U$. But $U^\perp$ consists of the lists with $x_i = 0$ for $i \ge 0$, and $T$ pushes the entry at the place $-1$ to the place $0$.
:::

::problem x.lin.spectral.squares
