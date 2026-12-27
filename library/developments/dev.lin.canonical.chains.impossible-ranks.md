---
id: dev.lin.canonical.chains.impossible-ranks
title: What are the chains of a nilpotent operator?
status: draft
commission: the reading "what-chains-nilpotent-operator" of the inquiry "canonical" in docs/proposals/levels (issue 1651)
checks: dev.lin.canonical.chains.impossible-ranks/checks/
mathematics: dev.lin.canonical.chains.impossible-ranks/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody has a matrix $N$ of size seven, and some power of it is $0$. They tell you two numbers:

$$\operatorname{rank}N = 5, \qquad \operatorname{rank}N^2 = 2 .$$

You have not seen the matrix. But you can say at once that they made a mistake.

:::write guess line | Write your guess
Why is it impossible? Which ranks could $N^2$ have, if $N$ has rank $5$?
:::

## What a power loses

The rank says how much is left. At first there are $7$ dimensions, then $5$, then $2$. So the first step loses $2$, and the second loses $3$.

How much can a step lose? Let $W$ be the image of $N$. The second step is $N$ again, but it only acts on $W$. And [what a map loses is its kernel][^nullity].

[^nullity]: The dimension of a space is the dimension of the kernel plus the dimension of the image: [What does equal dimension buy?](/read/dev.lin.dimension.equal.two-for-one)

:::pause
What does the first step lose, and what does the second lose? Compare the two.
+++
The first step loses $\dim\ker N$. The second loses the dimension of $W \cap \ker N$, because this is the kernel of $N$ on $W$. It is a part of $\ker N$. So the second step cannot lose more than the first.
:::

In the same way the third step loses the dimension of $\operatorname{im}N^2 \cap \ker N$, and so on. The images become smaller. *So the losses never grow.* A loss of $2$ is not followed by a loss of $3$. If $N$ has rank $5$ in dimension $7$, then $N^2$ has at least rank $3$.

That was quick. But it only says what is impossible. Which losses do occur, and what does an operator look like that has them?

## Rows that are pushed

Take the real polynomials in $x$ and $y$ of total degree at most $2$. The derivative $D$ with respect to $x$ is nilpotent on them. Follow it:

$$\begin{aligned} x^2 &\to 2x \to 2 \to 0 \\ xy &\to y \to 0 \\ y^2 &\to 0 \end{aligned}$$

The six polynomials in these three rows are a basis. So the whole operator is known: [it pushes each row one place to the right][^rows], and the last of each row falls off.

[^rows]: ![rows]
  Each dot is a vector of the basis. After one push the vectors of the first column can no longer be reached, after two pushes those of the second.

:::pause
Read the ranks of $D$, $D^2$ and $D^3$ from the rows. What do the losses count?
+++
After one push three dots are left, because each of the three rows has lost its first dot. So the rank of $D$ is $3$, that of $D^2$ is $1$, and $D^3 = 0$. The losses are $3, 2, 1$. *The first loss is the number of rows. The second is the number of rows with at least two dots, and so on.*
:::

A list $v, Nv, \dots, N^{m-1}v$ with $N^mv = 0$ is called a *chain* of length $m$, if the vectors in it are not $0$. Now the question is: does every nilpotent operator have a basis made of chains?

::drills rows

Push some rows of your own.

::live lin-canonical/own-chains show=push

## From which end?

A chain ends in the kernel. So one could begin there: choose a basis of $\ker N$, and then look for vectors that $N$ sends to its members, and so on backwards.

:::pause
Let $a \to b \to c \to 0$ and $d \to 0$ be the rows of an operator $N$. The vectors $c + d$ and $d$ are a basis of the kernel too. Try to go backwards from them.
+++
The image of $N$ is spanned by $b$ and $c$. Neither $c + d$ nor $d$ lies in it. So no vector is sent to one of them, and we are stuck at once, with two vectors out of four.
:::

The kernel does not know which of its vectors are ends of long chains. *The image knows it.* So begin with the image $W = N(V)$. It is smaller than $V$ if $V \ne \{0\}$, for if $N(V) = V$, no power of $N$ would be $0$. And $N$ maps $W$ into itself. Suppose that $W$ already has a basis of chains, say

$$w \to Nw \to \cdots \to N^{l-1}w \to 0,$$

and some more of this kind. Each $w$ lies in the image.

:::pause
How do you make these chains longer? And what is still missing?
+++
Choose $v$ with $Nv = w$ and put it in front: $v \to w \to \cdots$. So each chain grows by one. The ends of the chains are independent vectors in $\ker N$. Complete them to a basis of $\ker N$. The new vectors are chains of length one.
:::

Now count. The chains of $W$ have $\dim W$ vectors. We have added one vector for each chain, and then completed the ends to a basis of the kernel. The number of chains is now $\dim\ker N$, and we have $\dim W + \dim\ker N = \dim V$ vectors. [They are independent][^independent]. So they form a basis.

[^independent]: Take a relation between them and apply $N$. What lies in the kernel disappears, and what is left is a relation between the vectors of the chains of $W$. So all coefficients are $0$, except perhaps at the vectors in the kernel. But these are independent too.

:::atom lin.operator.nilpotent-form | A nilpotent operator moves along chains
Let $N$ be a nilpotent operator on a vector space $V$ of finite dimension over a field. There are vectors $v_1, \dots, v_s$ and numbers $m_1, \dots, m_s \ge 1$ such that $N^{m_i}v_i = 0$ for every $i$ and the vectors

$$N^jv_i \qquad (1 \le i \le s,\ 0 \le j < m_i)$$

form a basis of $V$. The list $v_i, Nv_i, \dots, N^{m_i-1}v_i$ is called a *chain* of length $m_i$.
:::

## No choice in the lengths

There was much to choose: $v$, and the completion of the ends. Can another choice give chains of other lengths? The ranks do not know what we chose. And the losses count the rows.

:::atom lin.operator.chain-lengths | Ranks of powers determine the chains
Let $N$ be a nilpotent operator on a vector space of finite dimension, with a basis of chains of lengths $m_1, \dots, m_s$. Let $r_k$ be the rank of $N^k$, so that $r_0 = \dim V$. For $k \ge 1$ the number of chains of length at least $k$ is $r_{k-1} - r_k$, and the number of chains of length exactly $k$ is

$$r_{k-1} - 2r_k + r_{k+1} .$$

So the lengths do not depend on the choice of the basis.
:::

So the lengths are written into $N$. The chains themselves need not be. For example, take the operator $E = \partial_x + \partial_y$ on our polynomials: it adds the two derivatives. It looks more complicated than $D$, since $E(xy) = x + y$.

:::aloud
$N^jv_i$ | N to the j, applied to v i
$\partial_x$ | partial x, or: the derivative with respect to x
:::

:::pause
Find the ranks of $E$ and $E^2$ on the polynomials of degree at most $2$. (It helps that $E(y - x) = 0$ and $E(x) = 1$.)
+++
Write each polynomial in $x$ and $z = y - x$. The degrees stay the same. $E$ treats $z$ as a constant, and it is the derivative with respect to $x$. So its rows are $x^2 \to 2x \to 2$, then $xz \to z$, and $z^2$. The ranks are $3$ and $1$, as for $D$.
:::

If two nilpotent operators have chains of the same lengths, send the chains of the one to those of the other. This gives an invertible map $P$ with $E = PDP^{-1}$. *The two operators do the same, only in other coordinates.*

::drills lengths

Now you can judge every claim of the kind with which we began.

::live lin-canonical/own-chains show=ranks

## Which chain has a complement?

The proof made all chains at the same time. Could one also take them away one by one? For this a chain needs a [complement that $N$ keeps][^kept].

[^kept]: A subspace $W$ with $V = U \oplus W$ and $N(W) \subseteq W$, where $U$ is the span of the chain.

A short chain may have none. Let $e_1 \to e_2 \to 0$. The vector $e_2$ is a chain of length one. If a line is a complement of its line, it contains a vector $e_1 + ce_2$. But this is sent to $e_2$, which does not lie on it.

Now take a *longest* chain $v, Nv, \dots, N^{m-1}v$, so that $N^m = 0$ on all of $V$. Which vectors should form the complement? Here is an idea that will return. Take [a linear function][^function] $\varphi$ from $V$ to the field with $\varphi(N^{m-1}v) = 1$. It sees the end of the chain. Now let $W$ consist of all vectors whose whole path is invisible to it:

$$W = \{\, x \in V : \varphi(N^jx) = 0 \text{ for all } j \ge 0 \,\} .$$

[^function]: ![end]
  The function $\varphi$ sees the last vector of the chain. A vector lies in $W$ if none of its images $x, Nx, N^2x, \dots$ is seen. That there is such a $\varphi$ follows from [a basis that contains $N^{m-1}v$](/read/dev.lin.dual.basis.three-heights).

:::pause
Why does $N$ keep $W$? Why has $W$ only the vector $0$ in common with the span $U$ of the chain? How large is $W$ at least?
+++
The path of $Nx$ is a part of the path of $x$. So $N$ keeps $W$.

Let $x = c_iN^iv + c_{i+1}N^{i+1}v + \cdots$ with $c_i \ne 0$. Then $N^{m-1-i}x = c_iN^{m-1}v$, and here $\varphi$ is $c_i \ne 0$. So $x$ is not in $W$.

Since $N^m = 0$, only the $m$ conditions with $j < m$ count. They are linear, so $\dim W \ge \dim V - m$. And the chain has $m$ independent vectors. So the two together have at least the dimension of $V$, and $V = U \oplus W$.
:::

Then go on with $W$, which is smaller. This proves the theorem on chains a second time. The first proof is a recipe for finding the chains. The second explains why a longest chain can be taken away and a short one perhaps not.

::drills complement

:::write whole-proof proof | A basis of chains
Let $N$ be a nilpotent operator on a space $V$ of finite dimension. Prove without looking back that $V$ has a basis of chains. Use either of the two proofs.
+++ hint
First proof: a basis of chains for the image $N(V)$. Second proof: a longest chain, and a linear function that sees its end.
+++
Induction on $\dim V$; for $V = \{0\}$ there is nothing to show. Let $V \ne \{0\}$ and $W = N(V)$. If $W = V$, then all powers of $N$ would have the image $V$. So $\dim W < \dim V$, and $W$ has a basis of chains, beginning with $w_1, \dots, w_r$ and ending with $z_1, \dots, z_r$. Choose $v_i$ with $Nv_i = w_i$. The $z_i$ are independent and lie in $\ker N$. Complete them by $u_1, \dots, u_q$ to a basis of $\ker N$.

The chains of the $v_i$ and the $u_j$ are independent: apply $N$ to a relation. The $z_i$ and the $u_j$ disappear, and the others become the basis of $W$. So their coefficients are $0$. The rest is a relation between the $z_i$ and $u_j$, and it is trivial. The number of these vectors is $\dim W + r + q = \dim W + \dim\ker N = \dim V$. So they are a basis.
:::

:::recall guess
This was your guess about the two ranks:
:::

If $N$ has rank $5$ in dimension $7$, there are two rows with seven dots together. At the second push one row or both still lose a dot, because not both rows can have the length one. So $N^2$ has the rank $4$ or $3$. Rows of the lengths $6$ and $1$ give $4$, and rows of the lengths $5$ and $2$ give $3$.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In finite dimension a nilpotent operator has a basis of rows, and it pushes every row one place on.
- The rank of $N^{k-1}$ minus the rank of $N^k$ is the number of rows with at least $k$ members. So these losses never grow, and they determine the lengths.
- The operator determines the lengths of the rows, but in general not the vectors in them.
- To find the rows, begin with the image and not with the kernel.
- A longest row has a complement that $N$ keeps. A linear function that sees its end gives one.
:::

## Problems

:::write what-commutes proof | How much commutes with it?
Let $N$ be a nilpotent operator on a space $V$ of dimension $n \ge 1$, with a basis of chains that begin with $v_1, \dots, v_s$ and have the lengths $m_1, \dots, m_s$. Let $C$ be the space of all operators that commute with $N$.

(a) Show that an operator $S$ in $C$ is known if one knows $Sv_1, \dots, Sv_s$. Which vectors can $Sv_i$ be?

(b) Show that $\dim C$ is the sum of $\min(m_i, m_j)$ over all pairs $(i, j)$ with $1 \le i, j \le s$.

(c) Let $c_k$ be the rank of $N^{k-1}$ minus the rank of $N^k$. Show that $\dim C = c_1^2 + c_2^2 + c_3^2 + \cdots$

(d) How small can $\dim C$ be, and when?
+++ hint
(a) $S(N^jv_i) = N^jSv_i$. (b) What is the dimension of $\ker N^m$? (c) Count the triples $(i, j, k)$ with $k \le \min(m_i, m_j)$.
+++
(a) $S(N^jv_i) = N^jSv_i$, so $S$ is known on a basis. The vector $w_i = Sv_i$ must satisfy $N^{m_i}w_i = SN^{m_i}v_i = 0$. Conversely let $w_1, \dots, w_s$ with $N^{m_i}w_i = 0$ be given, and define $S(N^jv_i) = N^jw_i$ for $j < m_i$. Then $SN = NS$ on the basis: for $j = m_i - 1$ both sides are $0$.

(b) So $\dim C$ is the sum of the dimensions of $\ker N^{m_i}$. The kernel of $N^m$ is spanned by the last $m$ vectors of each chain, or by the whole chain if it is shorter. So its dimension is the sum of $\min(m, m_j)$ over $j$.

(c) $\min(m_i, m_j)$ is the number of $k \ge 1$ with $k \le m_i$ and $k \le m_j$. So the sum counts all triples $(i, j, k)$ of this kind. For a fixed $k$ there are $c_k$ choices for $i$ and $c_k$ choices for $j$.

(d) $c_k^2 \ge c_k$ for whole numbers, with equality only for $0$ and $1$. So $\dim C \ge c_1 + c_2 + \cdots = n$. Equality means that all $c_k \le 1$, so $c_1 = 1$: there is only one chain, beginning with $v$. Its vectors are a basis, so $Sv = p(N)v$ for some polynomial $p$. The operators $S$ and $p(N)$ both commute with $N$ and agree on $v$. By (a) they are equal. *Then only the polynomials in $N$ commute with $N$, and they form a space of dimension $n$.*
:::

:::write doubling proof | Doubling instead of pushing
Let $A$ be the product of the cyclic groups $\mathbb{Z}/2^{m_1}, \dots, \mathbb{Z}/2^{m_s}$ with all $m_i \ge 1$. Doubling, $a \mapsto 2a$, now plays the part of $N$. Let $2^kA$ be the set of all $2^ka$ with $a \in A$.

(a) Show that $2^{k-1}A$ has $2^{c_k}$ times as many elements as $2^kA$, where $c_k$ is the number of $i$ with $m_i \ge k$.

(b) Such a group has $32$ elements. Among its elements $8$ can be written as $2a$, and $2$ can be written as $4a$. Which group is it?

(c) Is there such a group with $32$ elements in which $16$ elements can be written as $2a$ and $4$ as $4a$?
+++ hint
(a) Look at one factor first. In $\mathbb{Z}/2^m$ the multiples of $2^k$ are $2^{m-k}$ elements for $k \le m$.
+++
(a) In $\mathbb{Z}/2^m$ the set of the $2^ka$ has $2^{m-k}$ elements for $k \le m$, and $1$ element for $k \ge m$. So from $k - 1$ to $k$ the number is halved if $m \ge k$, and it stays $1$ otherwise. In the product the numbers are multiplied.

(b) From $32$ to $8$: $c_1 = 2$. From $8$ to $2$: $c_2 = 2$. So $2$ of the lengths are at least $2$, and there are only two. Then $m_1 + m_2 = 5$ and both are at least $2$. So the group is $\mathbb{Z}/8 \times \mathbb{Z}/4$.

(c) No. Here $c_1 = 1$, and $c_2$ would be $2$. *The same rule: the losses never grow. Every commutative group with $2^n$ elements is a product of this kind. This can be proved like the theorem on chains, with a cyclic subgroup of largest order in the place of a longest chain.*
:::
