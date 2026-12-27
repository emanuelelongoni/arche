---
id: dev.lin.several.shared.four-numbers-of-yours
title: What do commuting operators share?
status: draft
commission: the reading "what-commuting-operators-share" of the inquiry "several" in docs/proposals/levels (issue 1651)
checks: dev.lin.several.shared.four-numbers-of-yours/checks/
mathematics: dev.lin.several.shared.four-numbers-of-yours/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Think of any four real numbers $a, b, c, d$ and put them into a square:

$$M = \begin{pmatrix} a & b & c & d \\ b & a & d & c \\ c & d & a & b \\ d & c & b & a \end{pmatrix}$$

Whatever your numbers are, $(1, 1, 1, 1)$, $(1, -1, 1, -1)$, $(1, 1, -1, -1)$ and $(1, -1, -1, 1)$ are eigenvectors of your matrix.

::live lin-several/four

Usually one has to know a matrix to find its eigenvectors. How can these be known before the numbers are said?

:::write guess line | Write your guess
What do all these matrices have in common?
:::

## Three exchanges

Take the matrix apart by its letters. The places of the letter $b$ form the matrix $P$ that exchanges the first coordinate with the second and the third with the fourth. The places of $c$ form the matrix $Q$ that exchanges the first half with the second half.

:::pause
Which exchange belongs to the letter $d$? How can one write $M$ with $P$ and $Q$?
+++
The letter $d$ exchanges the first with the fourth and the second with the third. This is what one gets by doing $P$ and $Q$ one after the other, in either order. So

$$\begin{gathered} M = a + bP + cQ + dPQ, \\ PQ = QP . \end{gathered}$$

Here the number $a$ stands for $a$ times the identity.
:::

The vector $(1, -1, 1, -1)$ is an eigenvector of $P$ for $-1$ and of $Q$ for $1$. So it is one of $M$, for the eigenvalue $a - b + c - d$. The three others are also common eigenvectors of $P$ and $Q$, each with its own pair of signs. *The eigenvectors come from the two exchanges, not from the numbers, and the exchanges were there all the time.*

:::recall guess
This was your guess:
:::

But why do $P$ and $Q$ have common eigenvectors, and a whole basis of them? It is not that every eigenvector of $P$ is one of $Q$. The vector $(1, 1, 0, 0)$ does not change under $P$, and $Q$ sends it to $(0, 0, 1, 1)$.

## Commuting means keeping

Look at this example again. $Q$ has moved $(1, 1, 0, 0)$ to another vector, but not just to any one. The new vector does not change under $P$ either.

:::pause
Let $S$ and $T$ be operators with $ST = TS$, and let $Tv = \lambda v$. What can you say about $Sv$?
+++
$T(Sv) = S(Tv) = \lambda Sv$. So $Sv$ is $0$ or again an eigenvector of $T$, for the same eigenvalue.
:::

*An operator that commutes with $T$ maps each eigenspace of $T$ into itself.* We say that it *keeps* the eigenspace. It need not leave the vectors there where they are. But if the eigenspace is only a line, it can only multiply this line by a number, perhaps by $0$.

This helps when one looks for eigenvectors. The matrix

$$A = \begin{pmatrix} 2 & -1 & 0 \\ -1 & 2 & -1 \\ 0 & -1 & 2 \end{pmatrix}$$

does not change if one numbers the coordinates from the other end. So it commutes with the exchange $R$ of the first and the last coordinate.

:::pause
What are the eigenspaces of $R$? What do you learn about the eigenvectors of $A$, before you calculate?
+++
$R$ has the eigenvalue $1$ on the plane of the vectors $(x, y, x)$ and $-1$ on the line of $(1, 0, -1)$. $A$ maps both into themselves. So $(1, 0, -1)$ must be an eigenvector of $A$, and the eigenvalue is $2$. Now split any eigenvector of $A$ into its part in the plane and its part on the line. $A$ keeps both, so each part is $0$ or an eigenvector for the same eigenvalue. So the other ones can be sought among the $(x, y, x)$, and there the question is one of size two.
:::

::drills keeping

## Descending into the eigenspaces

An operator on a space of finite dimension is called diagonalisable if there is a basis of eigenvectors. Now let several diagonalisable operators be given, any two of which commute. We look for one basis for all of them.

If each of them only multiplies all vectors by a number, every basis will do. If not, one of them, say $T$, has [at least two eigenspaces, and the whole space is their direct sum][^descend]. Each eigenspace is smaller than the whole space, and *all other operators keep it*. So the same question arises again in each of them.

[^descend]: ![descend]
  Four dimensions, cut by the eigenspaces of $P$ into two and two. $Q$ keeps both planes and cuts each of them into two lines.

:::pause
What must one know so that the question in the smaller space is really the same? Why does the descent come to an end?
+++
The operators must still commute there, and this is clear. And they must still be diagonalisable: [the restriction of a diagonalisable operator to a subspace that it keeps is diagonalisable](/read/dev.lin.invariant.diagonal.twice-is-nothing). The dimension becomes smaller with each step, and on a line every operator is a multiplication by a number.

In the end each piece has a basis of common eigenvectors. Together they are a basis of the whole space.
:::

:::atom lin.operator.simultaneous | Commuting diagonalisable operators share a basis
Let $V$ be a vector space of finite dimension over a field, and let $\mathcal F$ be a set of diagonalisable operators on $V$ that commute with each other. Then $V$ has a basis whose vectors are eigenvectors of every operator in $\mathcal F$.

Conversely, operators that share a basis of eigenvectors commute.
:::

The converse is the easy half: on a vector of the basis both products multiply by the product of the two eigenvalues.

If $V$ has an inner product and the operators are self-adjoint, each of them is diagonalisable by the spectral theorem, and on a subspace that it keeps it is self-adjoint again. The eigenspaces of $T$ are now perpendicular to each other, and in the end one can choose an orthonormal basis in each piece:

:::atom lin.spectral.commuting | Self-adjoint operators that commute
Let $V$ be an inner product space of finite dimension over $\mathbb{R}$ or $\mathbb{C}$, and let $\mathcal F$ be a set of self-adjoint operators on $V$ that commute with each other. Then $V$ has an orthonormal basis whose vectors are eigenvectors of every operator in $\mathcal F$.
:::

## Splitting a vector

The descent treats the operators one after the other. One can also treat them all at once, and then one gets a formula. Let us split a vector $w$ into its parts for $P$. Since $P^2 = 1$, the part that does not change under $P$ is $\frac12(w + Pw)$, and the part that changes its sign is $\frac12(w - Pw)$. Together they are $w$.

:::pause
Now split for $P$ and $Q$ at the same time. Multiply $1 = \frac12(1 + P) + \frac12(1 - P)$ with the same line for $Q$. Why does each of the four terms send $w$ to a common eigenvector or to $0$?
+++
$$\begin{aligned} 1 = {} & \tfrac14(1 + P)(1 + Q) \\ & {} + \tfrac14(1 - P)(1 + Q) \\ & {} + \tfrac14(1 + P)(1 - Q) \\ & {} + \tfrac14(1 - P)(1 - Q) . \end{aligned}$$

We have $P(1 \pm P) = \pm(1 \pm P)$. The factors can be exchanged, because $P$ and $Q$ commute. So $P$ and $Q$ either leave a term as it is or change its sign.
:::

Written out, the four parts of $w = (w_1, w_2, w_3, w_4)$ are multiples of the four vectors from the beginning, and the coefficients are averages with signs. The coefficient of $(1, -1, 1, -1)$, for example, is $\frac14(w_1 - w_2 + w_3 - w_4)$.

::live lin-several/split

The same works for every diagonalisable operator $T$ with the eigenvalues $\lambda_1, \dots, \lambda_r$. The projection onto the eigenspace of $\lambda_i$, along the others, is a polynomial in $T$: the product of the factors $(T - \lambda_j)/(\lambda_i - \lambda_j)$ with $j \ne i$. On the eigenspace of $\lambda_i$ each factor is $1$, and on that of another $\lambda_j$ one factor is $0$. These projections add up to $1$. If one multiplies the sums for several commuting operators, one gets $1$ as a sum of products. The projections are polynomials in commuting operators, so they commute too, and in a product each of them can be moved to the front. So each product sends every vector to a common eigenvector or to $0$. So the common eigenvectors span the whole space, and one can choose a basis among them.

For infinitely many operators one takes finitely many of them that span the same space of operators. An eigenvector of these is one of all the others.

::proofs two-proofs

The descent is shorter, and its first step is useful even for operators without a basis of eigenvectors. The products give the parts by a formula, without a search.

::drills parts

## Where it can fail

The theorem has two conditions. That the operators commute is necessary, as we have seen. And that each of them is diagonalisable is necessary too, of course: a common basis of eigenvectors is one for each of them. But commuting alone does not give it. The identity and $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ commute, and the second one has only one line of eigenvectors.

:::pause
"$P$ commutes with $1$, and $1$ commutes with $T$. So $P$ commutes with $T$." What is wrong? What does this mean for the theorem with three operators?
+++
Commuting does not pass on from one to the next. The identity commutes with everything, and so it cannot tell us anything about $P$ and $T$. In the theorem *each two* of the operators must commute. It is not enough that all commute with one of them: $1$, the exchange of two coordinates and $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ have no common basis.
:::

It is different if the operator in the middle has a basis of eigenvectors and all its eigenspaces are lines. Suppose $T$ has $n$ different eigenvalues in a space of dimension $n$, and $S$ and $S'$ both commute with $T$. Then both keep these $n$ lines, and so both are diagonal in the basis of $T$. *In this case $S$ and $S'$ commute with each other after all.*

:::write shared proof | A common basis for two, from memory
Let $S$ and $T$ be diagonalisable operators on a vector space $V$ of finite dimension, and let $ST = TS$. Prove that $V$ has a basis of vectors that are eigenvectors of both.

You may use that the restriction of a diagonalisable operator to a subspace that it keeps is diagonalisable.
+++ hint
What does $S$ do with an eigenspace of $T$? In which spaces do you choose the basis?
+++
Let $E$ be the eigenspace of $T$ for the eigenvalue $\lambda$. For $v \in E$ we have $T(Sv) = S(Tv) = \lambda Sv$, so $Sv \in E$. So $S$ keeps $E$, and the restriction of $S$ to $E$ is diagonalisable. Choose a basis of $E$ that consists of eigenvectors of $S$. Its vectors lie in $E$, so they are eigenvectors of $T$ too.

Do this for each eigenvalue of $T$. Since $T$ is diagonalisable, $V$ is the direct sum of its eigenspaces. So the bases together are a basis of $V$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An operator that commutes with $T$ maps each eigenspace of $T$ into itself. If the eigenspace is a line, its vectors other than $0$ are eigenvectors of both.
- Diagonalisable operators on a space of finite dimension, any two of which commute, share a basis of eigenvectors. For self-adjoint operators it can be chosen orthonormal.
- One proof descends into the eigenspaces of one operator. The other multiplies the projections onto the eigenspaces.
- An eigenvector of one of the operators need not be an eigenvector of the others.
- To find the eigenvectors of a matrix, look for something simple that commutes with it.
:::

## Problems

:::write one-for-all proof | One operator for all
(a) Let $K$ be an infinite field, and let $T_1, \dots, T_m$ with $m \ge 1$ be diagonalisable operators on a space $V \ne \{0\}$ of finite dimension over $K$, any two of which commute. Show that there are numbers $c_1, \dots, c_m \in K$ for which every eigenvector of $T = c_1T_1 + \dots + c_mT_m$ is an eigenvector of all $T_j$.

(b) Show that this fails over the field with two elements, already for the diagonal matrices of size three.
+++ hint
(a) Every vector of a common basis has a list of $m$ eigenvalues. $T$ must give different numbers for different lists. Try $c_j = t^{j - 1}$ with one $t \in K$. How many $t$ are bad? (b) How many different eigenvalues can a matrix have over this field?
+++
(a) Choose a basis of common eigenvectors. To each of its vectors belongs a list $(\lambda_1, \dots, \lambda_m)$ of the eigenvalues of $T_1, \dots, T_m$. Let $L$ be the finite set of the lists that occur. For two different lists $\lambda$ and $\mu$ in $L$

$$\sum_j (\lambda_j - \mu_j)t^{j - 1}$$

is a polynomial in $t$ that is not $0$, and so it has only finitely many roots. $L$ is finite and $K$ is infinite, so there is a $t \in K$ that is a root for no pair of different lists. Take $c_j = t^{j - 1}$.

The vectors of the basis are eigenvectors of $T$, and $\sum_j c_j\lambda_j$ is the eigenvalue. By the choice of $t$, two vectors of the basis have the same eigenvalue of $T$ only if they have the same list. Every eigenvector $v$ of $T$ is a combination of the vectors of the basis with its eigenvalue. These all have the same list $\lambda$, so $T_jv = \lambda_jv$ for all $j$.

(b) A diagonal matrix over this field has only the numbers $0$ and $1$ on its diagonal. With three places, two of them have the same number, say the places $i$ and $j$. Then $e_i + e_j$ is an eigenvector of this matrix. But it is not an eigenvector of the diagonal matrix that has $1$ at the place $i$ and $0$ elsewhere. The diagonal matrices of size three commute and are diagonalisable, and every combination of them is again diagonal.
:::

:::write reflections proof | Counting matrices with the square one
Let $n \ge 1$, and let $G$ be a set of invertible real matrices of size $n$, any two of which commute, with $X^2 = 1$ for every $X \in G$.

(a) Why is each $X \in G$ diagonalisable?

(b) Show that $G$ has at most $2^n$ elements, and that this number is reached.

(c) Suppose that the group of the invertible real matrices of size $n$ is isomorphic to the group of those of size $m$. Conclude that $n = m$.
+++ hint
(a) $w = \frac12(w + Xw) + \frac12(w - Xw)$. (b) What can stand on the diagonal in a common basis? (c) An isomorphism of groups respects squares and commuting.
+++
(a) For each vector $w$ we have $w = \frac12(w + Xw) + \frac12(w - Xw)$. Because of $X^2 = 1$ $X$ leaves the first part as it is and changes the sign of the second. So the eigenvectors of $X$ span the space, and one can choose a basis among them.

(b) In a common basis all $X \in G$ are diagonal, with eigenvalues $\lambda$ that satisfy $\lambda^2 = 1$. So only $1$ and $-1$ stand on the diagonal, and there are at most $2^n$ such matrices. The $2^n$ diagonal matrices with entries $\pm1$ satisfy all conditions.

(c) Let $\varphi$ be the isomorphism. It sends the $2^n$ diagonal matrices with entries $\pm1$ to $2^n$ different invertible matrices of size $m$ that commute with each other and whose squares are $1$. By (b) $2^n \le 2^m$. With the inverse map we get $2^m \le 2^n$. So $n = m$.
:::
