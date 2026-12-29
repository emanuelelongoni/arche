---
id: dev.mod.grid.integers.smallest-parallelogram
title: Are integer matrices similar over the integers if they are over the fractions?
status: draft
commission: the reading "are-integer-matrices-similar" of the inquiry "pid-modules" in docs/proposals/levels/designs/pid-modules.yaml
mathematics: dev.mod.grid.integers.smallest-parallelogram/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Find a matrix with whole entries whose square is $-5$ times the identity matrix. Here are two:

$$A = \begin{pmatrix} 0 & -5 \\ 1 & 0 \end{pmatrix} , \qquad B = \begin{pmatrix} -1 & -3 \\ 2 & 1 \end{pmatrix} .$$

There are infinitely many others, such as $\begin{pmatrix} 1 & -6 \\ 1 & -1 \end{pmatrix}$ and $\begin{pmatrix} 7 & -18 \\ 3 & -7 \end{pmatrix}$. If fractions are allowed as entries in the change of basis, all of them are similar. But let us allow only whole numbers, in the change of basis and in the way back.

:::write guess line
How many different matrices are left then? Two, infinitely many, or perhaps only one?
:::

## Minors see nothing

We say that $M$ and $M'$ are *similar over $\mathbb{Z}$* if $PMP^{-1} = M'$ with a matrix $P$ of whole numbers whose inverse has whole entries too. This means $\det P = \pm1$. The columns of $P^{-1}$ are then a basis of $\mathbb{Z}^2$, and $M'$ describes the map $M$ in this basis.

Over a field we know [how to decide similarity](/read/dev.mod.grid.similar.one-basis-or-two): compare the greatest common divisors of the minors of $tI - A$ and $tI - B$.

:::pause
Do it for $A$ and $B$ over the rational numbers.
+++
$$\begin{aligned} tI - A &= \begin{pmatrix} t & 5 \\ -1 & t \end{pmatrix} , \\ tI - B &= \begin{pmatrix} t + 1 & 3 \\ -2 & t - 1 \end{pmatrix} . \end{aligned}$$
Both have an entry that is a constant other than $0$, so the entries have the greatest common divisor $1$. The determinants are $t^2 + 5$ and $t^2 - 1 + 6 = t^2 + 5$. So $A$ and $B$ are similar over $\mathbb{Q}$.
:::

For the same reason all integer matrices $M$ with $M^2 = -5I$ are similar over $\mathbb{Q}$. None of them is a multiple of $I$, because $-5$ is no square of a fraction. So some entry beside the diagonal is not $0$, or the two on the diagonal differ, and in both cases the entries of $tI - M$ have no common divisor of positive degree. And $t^2 + 5$ is the characteristic polynomial of $M$, since no polynomial of degree $1$ kills $M$.

For integer matrices one could try the same with the ring $\mathbb{Z}[t]$. The step from $A$ to $tI - A$ works over every commutative ring. And over $\mathbb{Z}[t]$, too, the entries of $tI - A$ generate the whole ring, since $-1$ is among them, and so do those of $tI - B$, since $3 - 2 = 1$. The determinants are equal. *So minors say: no difference.* We shall see that they are wrong.

## Something that whole numbers keep

To tell two things apart, look for something that no allowed change can alter. Take a vector $v$ and its image $Mv$. They span [a parallelogram][^areas]. Its area, with a sign, is the determinant of the matrix with the columns $v$ and $Mv$,

$$q_M(v) = \det(v, Mv) .$$

[^areas]: ![areas]
  Left the vector $(1, 0)$ and its image under $A$, with the area $1$. Right the same vector and its image under $B$, with the area $2$.

:::pause
Let $P$ be a matrix with $\det P = \pm1$, and $M' = PMP^{-1}$. Compare $q_{M'}(Pv)$ with $q_M(v)$.
+++
$q_{M'}(Pv) = \det(Pv, PMP^{-1}Pv) = \det(Pv, PMv) = \det P \cdot \det(v, Mv) = \pm q_M(v)$.
:::

If $v$ runs through all points with whole coordinates, then so does $Pv$. *So the set of all areas is the same for $M$ and for $M'$, up to one common sign.* A fraction in $P$ would spoil this, as it would lead out of the whole points, and $\det P$ could be anything but $0$.

Now calculate. For $v = (x, y)$ we get

$$\begin{aligned} q_A(v) &= x^2 + 5y^2 , \\ q_B(v) &= 2x^2 + 2xy + 3y^2 . \end{aligned}$$

:::pause
Which areas are possible for $A$ and which for $B$? Is $1$ among them? Multiply $q_B$ by $2$ and complete the square.
+++
$q_A(1, 0) = 1$. But $2q_B(v) = (2x + y)^2 + 5y^2$. If this were $2$, then $y = 0$ and $4x^2 = 2$, which is impossible for a whole $x$. And $-1$ is excluded, since $q_B$ is never negative. So the area $1$ does not occur for $B$.
:::

So $A$ and $B$ are not similar over $\mathbb{Z}$.

## The smallest parallelogram

Two classes at least. Are there more? Let $M$ be any integer matrix with $M^2 = -5I$. As we saw, it has the trace $0$ and the determinant $5$:

$$M = \begin{pmatrix} a & b \\ c & -a \end{pmatrix} , \qquad a^2 + bc = -5 .$$

So $c \ne 0$, and $q_M(v) = cx^2 - 2axy - by^2$. Multiply by $c$:

$$c\,q_M(v) = (cx - ay)^2 + 5y^2 .$$

For $v \ne 0$ this is positive. So all areas have the same sign. If they are negative, change the sign of one basis vector. This is a change of basis with the determinant $-1$, and now they are positive.

The matrix looks different in each basis. Which basis is the best? Among all $v \ne 0$ with whole coordinates [choose one with the smallest area][^basis] $m = q_M(v)$. It is not a multiple $kv'$ with $k \ge 2$, for $q_M(v') = \frac m{k^2}$ would be smaller. So its two coordinates have no common divisor larger than $1$, and there is a $w$ with $\det(v, w) = 1$. These two are a basis of $\mathbb{Z}^2$.

[^basis]: ![basis]
  $v$ and its image $Mv$. As $v$ belongs to a basis $v, w$, the image lies on the $m$-th line parallel to $v$. One may move $w$ along its line, and so bring $r$ near to $0$.

Write $Mv = rv + mw$. The second coefficient is indeed $m$, since $\det(v, Mv) = m$. In the basis $v, w$ the matrix is

$$\begin{pmatrix} r & b' \\ m & -r \end{pmatrix} , \qquad r^2 + b'm = -5 .$$

There is still some freedom. We may replace $w$ by $w + kv$ with a whole $k$. Then $r$ becomes $r - km$. So we can reach

$$-\tfrac m2 \le r < \tfrac m2 .$$

:::pause
We have not yet used that $m$ is the *smallest* area. What does this say about $w$? Conclude that $m \le 2$.
+++
$q_M(w) = -b'$, as one reads off the matrix. So $-b' \ge m$, and
$$m^2 \le -b'm = r^2 + 5 \le \tfrac{m^2}4 + 5 .$$
So $\frac34m^2 \le 5$, and $m^2 \le 6$. This leaves $m = 1$ and $m = 2$.
:::

For $m = 1$ we get $r = 0$ and $b' = -5$. This is $A$. For $m = 2$ the number $r$ is $-1$ or $0$, and $r^2 + 5 = -2b'$ is even. So $r = -1$ and $b' = -3$. This is $B$.

:::atom mod.grid.minus-five | Two classes
Every $2 \times 2$ matrix $M$ of integers with $M^2 = -5I$ is similar over $\mathbb{Z}$ to exactly one of the matrices
$$A = \begin{pmatrix} 0 & -5 \\ 1 & 0 \end{pmatrix} , \qquad B = \begin{pmatrix} -1 & -3 \\ 2 & 1 \end{pmatrix} .$$
Over $\mathbb{Q}$ all these matrices are similar.
:::

*There are infinitely many matrices, and the smallest parallelogram says to which of the two each belongs.*

::live mod-grid/integers

::drills areas

## Which step fails?

Over a principal ideal domain minors decide whether two matrices are equivalent. If this held over $\mathbb{Z}[t]$, then $tI - A$ and $tI - B$ would be equivalent there, and $A$ and $B$ would be similar over $\mathbb{Z}$.

:::atom mod.grid.false-minors | Do minors decide over every ring?
Let $R$ be a commutative ring with $1 \ne 0$ and without zero divisors, and let $A$ and $B$ be $n \times n$ matrices over $R$. If the $k \times k$ minors of $A$ and those of $B$ generate the same ideal for every $k$ with $1 \le k \le n$, then $PAQ = B$ with some matrices $P$ and $Q$ that are invertible over $R$.
:::

So this is false. Where does the proof break? It begins with two entries of a column and replaces them by a greatest common divisor that is a combination of them. The first column of $tI - B$ holds $t + 1$ and $-2$.

:::pause
Has the ideal of $\mathbb{Z}[t]$ that is generated by $2$ and $t + 1$ a single generator?
+++
No. A generator would divide $2$, so it would be an integer, and it would divide $t + 1$, so it would be $1$ or $-1$. But $1$ does not belong to the ideal: at $t = 1$ every $2f + (t + 1)g$ is even.
:::

The two entries have the greatest common divisor $1$, but $1$ is no combination of them. So the first step of the elimination is not available. For $A$ it is not needed, for there a $-1$ stands in the column.

[The same ideal][^history] in another dress: put $\sqrt{-5}$ for $t$. Then $2$ and $1 + \sqrt{-5}$ generate an ideal in $\mathbb{Z}[\sqrt{-5}]$ that has no single generator. It repairs the two factorisations $6 = 2 \cdot 3 = (1 + \sqrt{-5})(1 - \sqrt{-5})$, as [other ideals do for the number $21$](/read/dev.nt.whole.splitting.no-number-to-divide).

[^history]: In 1933 Latimer and MacDuffee published a theorem on this connection: for a polynomial of degree $n$ with whole coefficients, leading coefficient $1$ and no factorisation, the classes of $n \times n$ integer matrices that it kills correspond to classes of ideals in the ring with one of its roots.

## A matrix and its mirror image

Over a field every matrix is similar to its transpose. Over the integers?

For $A$ and for $B$ it is true, because the transposes also have the square $-5I$, and the smallest areas agree up to the sign. So we have to look elsewhere. Take

$$C = \begin{pmatrix} 0 & -3 \\ 2 & 1 \end{pmatrix} , \qquad C^{\mathsf T} = \begin{pmatrix} 0 & 2 \\ -3 & 1 \end{pmatrix} .$$

The areas are $q_C(v) = 2x^2 + xy + 3y^2$, always positive for $v \ne 0$, and $q_{C^{\mathsf T}}(v) = -(3x^2 - xy + 2y^2)$, always negative. So if $PCP^{-1} = C^{\mathsf T}$, then $\det P = -1$, and

$$\begin{gathered} q'(Pv) = q_C(v) \\ \text{with } q'(x, y) = 3x^2 - xy + 2y^2 . \end{gathered}$$

[Both forms have the same values][^three], for $q'(x, y) = q_C(y, -x)$. So the set of all areas does not help this time. But we know a bit more: $P$ sends each vector to one with the same value.

[^three]: ![three]
  Two shortest vectors of each form and their sum, with the values. $P$ would have to exchange the two axes, and then the values at $(1, 1)$ do not fit.

:::pause
$q_C$ has the value $2$ only at $\pm(1, 0)$ and the value $3$ only at $\pm(0, 1)$. The form $q'$ has the value $2$ only at $\pm(0, 1)$ and the value $3$ only at $\pm(1, 0)$. What does $P$ look like? Then look at $(1, 1)$.
+++
$P(1, 0) = \pm(0, 1)$ and $P(0, 1) = \pm(1, 0)$. As $\det P = -1$, both signs are equal. So $P(1, 1) = \pm(1, 1)$. But $q_C(1, 1) = 6$ and $q'(1, 1) = 4$. This is a contradiction.
:::

:::atom mod.grid.false-transpose | Similar to its transpose?
For every square matrix $C$ of integers there is an integer matrix $P$ with $\det P = \pm1$ and $PCP^{-1} = C^{\mathsf T}$.
:::

This is false, too. The matrix $S$ that makes a matrix similar to its transpose exists over the fractions, and in general its inverse is not whole.

::drills fails

:::recall guess
Exactly two. Finitely many, because the smallest area cannot be large, and more than one, because it can be $1$ or $2$.
:::

:::write whole-proof proof | At most two classes
Let $M$ be a $2 \times 2$ matrix of integers with $M^2 = -5I$, and $q_M(v) = \det(v, Mv)$. You may use that $q_M$ has the same sign for all $v \ne 0$. Prove without looking back that $M$ is similar over $\mathbb{Z}$ to $\begin{pmatrix} 0 & -5 \\ 1 & 0 \end{pmatrix}$ or to $\begin{pmatrix} -1 & -3 \\ 2 & 1 \end{pmatrix}$.
+++ hint
Take a vector with the smallest area as the first basis vector. What does the smallest area say about the second one?
+++
By changing the sign of one basis vector, if necessary, we get $q_M(v) > 0$ for all $v \ne 0$. Let $m$ be the smallest value for $v \ne 0$ in $\mathbb{Z}^2$, and $q_M(v) = m$. If $v = kv'$ with $k \ge 2$, then $q_M(v') = \frac m{k^2} < m$. So the coordinates of $v$ have the greatest common divisor $1$, and there is a $w$ in $\mathbb{Z}^2$ with $\det(v, w) = 1$. Let $Mv = rv + sw$. Then $m = \det(v, Mv) = s$. Replacing $w$ by $w + kv$ changes $r$ to $r - km$, so let $-\frac m2 \le r < \frac m2$. In the basis $v, w$ the map has the matrix $\begin{pmatrix} r & b \\ m & d \end{pmatrix}$. From $M^2 = -5I$ the entry $m(r + d)$ of the square is $0$, so $d = -r$, and $r^2 + bm = -5$. Now $-b = q_M(w) \ge m$, so $m^2 \le -bm = r^2 + 5 \le \frac{m^2}4 + 5$. So $m \le 2$. If $m = 1$, then $r = 0$ and $b = -5$. If $m = 2$, then $r$ is $-1$ or $0$, and since $r^2 + 5 = -2b$ is even, $r = -1$ and $b = -3$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that two things are different, look for something that every allowed change keeps. Here it is the set of areas of $v$ and $Mv$, up to a sign.
- To find all classes, choose a basis in which something is as small as possible. The first vector has the smallest area, and this bounds everything.
- Integer matrices with the square $-5I$ fall into two classes over $\mathbb{Z}$, and into one over $\mathbb{Q}$.
- Minors need not decide over $\mathbb{Z}[t]$, because there two elements may have the greatest common divisor $1$ without $1$ being a combination of them.
- An integer matrix need not be similar over $\mathbb{Z}$ to its transpose.
:::

## Problems

:::write other-squares proof | Other squares
(a) Show that all integer matrices $M$ of size $2 \times 2$ with $M^2 = -I$ are similar over $\mathbb{Z}$.

(b) Find a list of integer matrices such that every one with $M^2 = -3I$ is similar over $\mathbb{Z}$ to exactly one of the list.

(c) Is there for every $n \ge 1$ only a finite number of classes of matrices with $M^2 = -nI$?
+++ hint
Where did the $5$ enter in the bound for $m$?
+++
The argument uses about $5$ only that it is positive. So with $n$ in its place every $M$ is similar to a matrix $\begin{pmatrix} r & b \\ m & -r \end{pmatrix}$ with $m \ge 1$, $-\frac m2 \le r < \frac m2$, $-b \ge m$ and $r^2 + bm = -n$. So $3m^2 \le 4n$.

(a) For $n = 1$ this leaves $m = 1$, $r = 0$, $b = -1$. There is one class.

(b) For $n = 3$ we have $m \le 2$. The case $m = 1$ gives $r = 0$ and $b = -3$. For $m = 2$ the number $r^2 + 3 = -2b$ is even, so $r = -1$ and $b = -2$. The list is
$$\begin{pmatrix} 0 & -3 \\ 1 & 0 \end{pmatrix} , \qquad N = \begin{pmatrix} -1 & -2 \\ 2 & 1 \end{pmatrix} .$$
They are not similar over $\mathbb{Z}$: all entries of $N + I$ are even, and so are those of $P(N + I)P^{-1} = PNP^{-1} + I$. For the first matrix this is not so.

(c) Yes. There are only finitely many $m$ with $3m^2 \le 4n$, for each of them finitely many $r$, and then $b$ is determined.
:::

:::write one-entry proof | One entry tells the class
Let $M = \begin{pmatrix} a & b \\ c & -a \end{pmatrix}$ be an integer matrix with $a^2 + bc = -5$.

(a) Let $c$ be no multiple of $5$. Show that $M$ is similar over $\mathbb{Z}$ to $A$ if $c$ leaves the remainder $1$ or $4$ modulo $5$, and to $B$ if it leaves $2$ or $3$.

(b) What can you do if $5$ divides $c$?
+++ hint
$c = q_M(1, 0)$ is an area. Which remainders modulo $5$ do the areas for $A$ and for $B$ leave?
+++
(a) $c = \det(v, Mv)$ for $v = (1, 0)$. So if $M$ is similar to $A$, then $c$ or $-c$ is a value $x^2 + 5y^2$, and it leaves the same remainder as $x^2$. This is $1$ or $4$, since $5$ does not divide $c$. If $M$ is similar to $B$, then $c$ or $-c$ is a value $q$ with $2q = (2x + y)^2 + 5y^2$. So $2q$ leaves $1$ or $4$, and $q$ leaves $3$ or $2$. A change of sign exchanges $1$ with $4$ and $2$ with $3$. As $M$ is similar to one of the two, the remainder of $c$ decides.

(b) Take $-b = q_M(0, 1)$ in place of $c$. If $5$ divided $b$ and $c$, then $a^2 = -5 - bc$ would be a multiple of $5$, so $a$ too, and then $5 = -a^2 - bc$ would be a multiple of $25$.
:::
