---
id: dev.lin.rank.normal.sixteen-matrices
title: What is left when both bases are free?
status: draft
commission: the reading "what-two-free-bases-leave" of the inquiry "rank" in docs/proposals/levels (issue 1297)
checks: dev.lin.rank.normal.sixteen-matrices/checks/
mathematics: dev.lin.rank.normal.sixteen-matrices/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take the field with two elements, $0$ and $1$, where $1 + 1 = 0$. There are $16$ matrices with two rows and two columns.

You may exchange the two rows of a matrix, and you may add one row to the other. You may do the same with columns. Count two matrices as the same if such steps lead from one to the other. For example

$$\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} \to \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \to \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} .$$

:::write guess line
How many really different matrices are left of the $16$? And how many would be left of the matrices with ten rows and ten columns, of which there are more than $10^{30}$? Guess before you read on.
:::

## Choose both bases

A matrix is [a table of a linear map](/read/dev.lin.bases.matrix.two-tables), and to write the table one chooses a basis of the source and a basis of the target. Other bases give another table of the same map. So ask: *how simple can the table become, if one may choose both bases?*

Let $T : V \to Y$ be linear, between spaces of dimensions $n$ and $m$. We look for a basis $b_1, \dots, b_n$ of $V$ in which $T$ is easy to describe.

The easiest vectors are those that $T$ sends to $0$. Let $n - r$ be the dimension of $\ker T$. Take a basis of $\ker T$, and call its members $b_{r+1}, \dots, b_n$, so that they stand at the end of the list. Complete it to a basis of $V$ by $b_1, \dots, b_r$. These $r$ vectors are sent to something. To what?

:::pause
Let $c_i = T(b_i)$ for $i \le r$. Show that $c_1, \dots, c_r$ are independent. What do they span?
+++
Let $a_1c_1 + \dots + a_rc_r = 0$. Then $T(a_1b_1 + \dots + a_rb_r) = 0$. So $a_1b_1 + \dots + a_rb_r$ lies in $\ker T$ and is a combination of $b_{r+1}, \dots, b_n$ as well. Since all $b_i$ together are a basis, all $a_i$ are $0$.

They span $\operatorname{im} T$, because the other $b_i$ go to $0$, and so $T(\sum x_ib_i) = x_1c_1 + \dots + x_rc_r$.
:::

So $c_1, \dots, c_r$ is a basis of the image, and $r$ is the *rank* of $T$, [the dimension of the image](/read/dev.lin.dimension.equal.two-for-one). Complete it to a basis $c_1, \dots, c_m$ of $Y$. Now [the map has become very simple][^twice]: it sends $b_i$ to $c_i$ for $i \le r$, and the other $b_i$ to $0$.

[^twice]: ![twice]
  The same map of rank $2$ with two choices of bases, the dark dots for $V$ and the light ones for $Y$. An arrow stands for a factor that is not $0$. On the left each basis vector goes to a combination. On the right $r$ of them go to basis vectors, and the others go to $0$.

:::atom lin.factor.normal-form | With two free bases only the rank remains
Let $V$ and $Y$ be vector spaces of finite dimensions $n$ and $m$ over a field.

(a) If $T : V \to Y$ is linear of rank $r$, there are bases $b$ of $V$ and $c$ of $Y$ with $T(b_i) = c_i$ for $i \le r$ and $T(b_i) = 0$ for $i > r$. The matrix of $T$ in these bases has the entry $1$ at the places $(1,1), \dots, (r,r)$ and $0$ elsewhere.

(b) For linear maps $S, T : V \to Y$ there are isomorphisms $P : V \to V$ and $Q : Y \to Y$ with $S = Q \circ T \circ P$ if and only if $S$ and $T$ have the same rank.

(c) For any bases $b$ and $c$ the rank of $T$ is the rank of its matrix in these bases.
:::

Part (b) says when two maps are the same up to a choice of bases. An isomorphism does not change the dimension of an image, so the ranks must agree. And if they agree, let $P$ carry the good basis of $V$ for $S$ to the one for $T$, and let $Q$ carry the good basis of $Y$ for $T$ back to the one for $S$. Part (c) holds because taking coordinates is an isomorphism from $Y$ to $K^m$, and it carries the image of $T$ to the span of the columns.

::drills bases

## The same with a table of numbers

How does one find these bases for a given matrix? One need not look for a kernel first. One can calculate.

A row operation is a change of the basis in the target. With row operations alone one reaches [the reduced form](/read/dev.lin.pivot.unique.same-form), and there it ends. In the reduced form other numbers may remain beside the pivots, and they cannot be removed. But now column operations are allowed too, that is, changes of the basis in the source. The operations are: exchange two columns, multiply a column by a number other than $0$, add a multiple of one column to another. Take a reduced matrix of rational numbers:

$$\begin{pmatrix} 1 & 2 & 0 & 5 \\ 0 & 0 & 1 & 3 \end{pmatrix}$$

The first column has a single $1$ and otherwise $0$. Subtract it twice from the second column and five times from the last: the first row becomes $1, 0, 0, 0$, and nothing else changes. Subtract the third column three times from the last. Then exchange the second and the third column:

$$\begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \end{pmatrix}$$

:::atom lin.rank.normal-form | Every matrix can be brought to an identity block
Let $A$ be an $m$ by $n$ matrix over a field $K$, of rank $r$. There are an invertible $m$ by $m$ matrix $P$ and an invertible $n$ by $n$ matrix $Q$ with

$$PAQ = J_r ,$$

where $J_r$ is the $m$ by $n$ matrix whose entries at the positions $(1,1), \dots, (r,r)$ are $1$ and whose other entries are $0$.
:::

:::aloud
$PAQ = J_r$ | P A Q is J r
:::

The matrix $P$ collects the row operations and $Q$ the column operations. (To find $P$, do the row operations on an identity matrix too. In the same way one finds $Q$.) This is the same theorem as before, for the map $v \mapsto Av$. But the two proofs give different things. The proof with operations is a procedure: one can follow it with a pencil and finds $P$ and $Q$. The proof with bases *explains* the result: the last $n - r$ columns of $Q$ are a basis of the kernel, and this is why the last $n - r$ columns of $J_r$ are $0$.

## A list without gaps

:::atom lin.rank.equivalence | Rank decides equivalence of matrices
Let $B$ and $C$ be $m$ by $n$ matrices over a field $K$. There are invertible matrices $P$ and $Q$ with $C = PBQ$ if and only if $B$ and $C$ have the same rank.

So the $m$ by $n$ matrices fall into exactly $\min(m, n) + 1$ classes, one for each rank from $0$ to $\min(m, n)$.
:::

:::aloud
$\min(m, n)$ | the smaller of m and n
:::

A theorem of this kind is called a *classification*. It gives a complete list of what there is, and a way to find the place of each thing in the list. Here the list goes from $J_0$ to $J_{\min(m,n)}$, and to find the place one calculates the rank.

Over the field with two elements the only number other than $0$ is $1$. So the steps of the opening are all the row and column operations there are. And every invertible matrix is a product of such operations. So steps lead from $B$ to $C$ exactly if $C = PBQ$ with invertible $P$ and $Q$.

So of the ten by ten matrices $11$ are left. And of our sixteen matrices there remain three classes. How large are they?

- Rank $0$: only the zero matrix.
- Rank $2$: [the first column is not $0$, and the second is not in the line of the first][^two]. This gives $3 \cdot 2 = 6$ matrices.
- Rank $1$: the others, $16 - 1 - 6 = 9$.

[^two]: ![sixteen]
  All sixteen matrices, in their three classes. Green is $1$, white is $0$.

::live lin-rank/coin-steps

:::pause
There is a reason for the $9$ that one can see. Find a description of the matrices of rank $1$ that gives $9 = 3 \cdot 3$.
+++
Let $u$ span the image. Every column is a multiple of $u$. So the matrix is a column times a row, $\begin{pmatrix} u_1 \\ u_2 \end{pmatrix}\begin{pmatrix} w_1 & w_2 \end{pmatrix}$ with the entries $u_iw_j$. Neither $u$ nor $w$ is $0$, so there are $3$ choices for each. Different choices give different matrices, since $1$ is the only factor other than $0$.
:::

::drills list

## When source and target are the same

One may feel cheated. Can it be true that a linear map has only *one* property, its rank? Look at two maps from $K^2$ to itself:

$$A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} , \qquad B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} .$$

Both have rank $1$. Now apply them twice.

:::pause
Calculate $A^2$ and $B^2$. Why does this not contradict the theorem?
+++
We get $A^2 = A$, and $B^2 = 0$. So the squares have the ranks $1$ and $0$.

The theorem gives $B = PAQ$ with invertible $P$ and $Q$, and then $B^2 = PAQPAQ$. In the middle stands $QP$. If it were the identity, then $B^2$ would be $PA^2Q$. But $P$ and $Q$ were chosen independently of each other. (One can take the identity for $P$, and for $Q$ the exchange of the two columns.)
:::

To apply a map twice, one must know which vectors of the target are which vectors of the source. If source and target are the same space, it is natural to describe both with *one* basis. Then one has less freedom: a matrix $M$ may only be replaced by $P^{-1}MP$. And in general much more than the rank remains. What remains is the subject of the readings on eigenvalues.

So the theorem lets us choose the two bases without regard to each other. If the two spaces have nothing to do with each other, this is the natural freedom, and then nothing but the rank is left.

::drills same

:::write whole-proof proof | Nothing but the rank
Let $T : V \to Y$ be a linear map of rank $r$ between spaces of finite dimension over a field.

(a) Prove without looking back that there are bases of $V$ and $Y$ in which $T$ sends the first $r$ basis vectors to the first $r$ basis vectors and the others to $0$.

(b) Let $S : V \to Y$ be linear too, with the same rank. Find isomorphisms $P : V \to V$ and $Q : Y \to Y$ with $S = Q \circ T \circ P$.
+++ hint
Begin with a basis of the kernel.
+++
(a) Let $n = \dim V$. Then $\dim \ker T = n - r$. Let $b_{r+1}, \dots, b_n$ be a basis of $\ker T$, and complete it by $b_1, \dots, b_r$ to a basis of $V$. Let $c_i = T(b_i)$ for $i \le r$. If $\sum_{i \le r} a_ic_i = 0$, then $\sum_{i \le r} a_ib_i$ lies in $\ker T$, so it is a combination of $b_{r+1}, \dots, b_n$. Since the $b_i$ are independent, all $a_i$ are $0$. So $c_1, \dots, c_r$ are independent, and they can be completed to a basis of $Y$. For $i > r$ we have $T(b_i) = 0$.

(b) Choose such bases $b, c$ for $T$ and $b', c'$ for $S$, with the same $r$. Let $P$ be the linear map with $P(b'_i) = b_i$ and $Q$ the one with $Q(c_i) = c'_i$. They send a basis to a basis, so they are isomorphisms. For $i \le r$ we get $Q(T(P(b'_i))) = Q(T(b_i)) = Q(c_i) = c'_i = S(b'_i)$, and for $i > r$ both sides are $0$. So $Q \circ T \circ P$ and $S$ agree on a basis, and they are equal.
:::

:::recall guess
This was your guess about the matrices:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If both bases are free, every linear map between spaces of finite dimension becomes: some basis vectors to basis vectors, the others to $0$.
- The good basis of the source is built from the kernel, and the good basis of the target from the image.
- Two maps between the same two spaces of finite dimension are the same up to isomorphisms of source and target exactly if their ranks agree.
- If source and target are one space, described with one basis, the rank alone no longer decides in general.
:::

## Problems

:::write random proof | A matrix thrown with coins
Work over the field with two elements.

(a) How many $n$ by $n$ matrices are invertible? Choose the columns one after the other.

(b) For each of the $n^2$ entries a fair coin is thrown, $0$ or $1$, independently of the others. Show that the matrix is invertible with the probability

$$\left(1 - \tfrac12\right)\left(1 - \tfrac14\right)\left(1 - \tfrac18\right) \cdots \left(1 - \tfrac1{2^n}\right) .$$

(c) What happens for large $n$: is almost every matrix invertible, or almost none? Guess first. Then find two numbers strictly between $0$ and $1$ that enclose the probability for all $n \ge 2$.
+++ hint
For (a): the first $k$ columns are independent. How many vectors are combinations of them?
+++ hint
For (c): $(1 - x)(1 - y) \ge 1 - x - y$ if $x$ and $y$ are not negative. Leave the first factor alone.
+++
(a) The matrix is invertible exactly if its columns are independent. The first column may be anything but $0$. If the first $k$ columns are independent, they span a space of dimension $k$ with $2^k$ elements, and the next column must avoid these. So there are $(2^n - 1)(2^n - 2)(2^n - 4) \cdots (2^n - 2^{n-1})$ invertible matrices.

(b) All $2^{n^2} = 2^n \cdots 2^n$ matrices are equally likely. Divide each factor in (a) by $2^n$. The factor $2^n - 2^k$ becomes $1 - \frac1{2^{n-k}}$, for $k = 0, \dots, n - 1$.

(c) Repeated use of the hint gives $\left(1 - \frac14\right) \cdots \left(1 - \frac1{2^n}\right) \ge 1 - \frac14 - \dots - \frac1{2^n} = \frac12 + \frac1{2^n} > \frac12$. Together with the first factor the product is greater than $\frac14$. For $n = 1$ it is $\frac12$. For $n \ge 2$ all factors after the second are less than $1$, so it is at most $\frac12 \cdot \frac34 = \frac38$.

So neither is the case: for $n \ge 2$ the probability lies between $\frac14$ and $\frac38$. It decreases with $n$, and a computer finds that it comes close to $0.289$.
:::

:::write sets proof | The same question for sets
Let $X$ and $Y$ be finite sets. Call two maps $f, g : X \to Y$ *of the same kind* if there are bijections $p : X \to X$ and $q : Y \to Y$ with $g = q \circ f \circ p$.

(a) For $y \in Y$ count the elements that $f$ sends to $y$. This gives a list of numbers, one for each $y$. Show that $f$ and $g$ are of the same kind exactly if their lists agree up to the order.

(b) How many kinds of maps are there from a set with $4$ elements to a set with $4$ elements? And for $5$ and $5$? Compare with the linear maps from $K^4$ to $K^4$ and from $K^5$ to $K^5$.

(c) For linear maps one number is enough. Why is there no list? How do the sets of all $v$ with $T(v) = y$ compare for different $y$ in the image?
+++ hint
For (b): the numbers in the list add up to the number of elements of $X$. The order does not matter.
+++
(a) Let $g = q \circ f \circ p$. Then $g(x) = y$ exactly if $f(p(x)) = q^{-1}(y)$. So $p$ sends the elements that $g$ sends to $y$ bijectively to those that $f$ sends to $q^{-1}(y)$. So the lists agree up to the order given by $q$. Conversely let the lists agree up to the order. Then there is a bijection $q$ of $Y$ such that $f$ sends as many elements to $y$ as $g$ sends to $q(y)$. For each $y$ choose a bijection from the elements that $g$ sends to $q(y)$ to those that $f$ sends to $y$. Together they form a bijection $p$ of $X$, and $q(f(p(x))) = g(x)$ for all $x$.

(b) One asks in how many ways $4$ is a sum of positive whole numbers, without regard to order; the other places of the list are $0$. These are $4$, $3 + 1$, $2 + 2$, $2 + 1 + 1$, $1 + 1 + 1 + 1$, so $5$ kinds. For $5$ there are $5$, $4 + 1$, $3 + 2$, $3 + 1 + 1$, $2 + 2 + 1$, $2 + 1 + 1 + 1$, $1 + 1 + 1 + 1 + 1$, so $7$ kinds. The linear maps have $5$ classes and $6$ classes. The first agreement was an accident.

(c) If $T(v_0) = y$, then the solutions of $T(v) = y$ are the vectors $v_0 + u$ with $u \in \ker T$. So over each point of the image lies a shifted copy of the kernel, and over the other points lies nothing. Over a finite field all numbers in the list that are not $0$ are equal. Once the two spaces are given, the one number $\dim \ker T = n - r$ tells everything. A map of sets may bring together many elements in one place and few in another. A linear map treats all places in its image alike.
:::
