---
id: dev.lin.positive.zeros.three-year-beetles
title: How many zeros can growth bear?
status: draft
commission: the reading "which-zeros-harmless" of the inquiry "positive-matrices" in docs/proposals/levels (issue 3234)
mathematics: dev.lin.positive.zeros.three-year-beetles/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.lin.positive.direction.any-fraction, dev.nt.division.linear-equation.reached-from-two]
---

A beetle lives for at most three years. Half of the young beetles survive the first year, and a third of these survive the second one. Each beetle that reaches its third year leaves six young ones and dies.

Begin with $600$ young beetles. Next year there are $300$ of the second age, then $100$ of the third, and then again $600$ young ones and no others. This goes on for ever. But begin with $600$, $300$ and $100$ beetles of the three ages, and every year looks like the one before.

*Why does this population remember its beginning for ever, although [a matrix with positive entries forgets it](/read/dev.lin.positive.direction.any-fraction)?*

:::write guess line | Write your guess
What would have to change in the life of the beetles, so that the beginning is forgotten?
:::

## Arrows

The column $x$ counts the three ages in one year. The next year has $Ax$ with
$$A = \begin{pmatrix}0 & 0 & 6\\ \frac12 & 0 & 0\\ 0 & \frac13 & 0\end{pmatrix} .$$

There are many zeros. To see what they do, draw the coordinates as places. Whenever $a_{ij} > 0$, *draw an arrow from $j$ to $i$*: the coordinate $j$ enters the new coordinate $i$. [For the beetles the arrows form one ring][^ring].

[^ring]: ![ring]
  Left: the beetles. All round trips have the length 3, 6, 9 and so on. Right: beetles that already have young ones in their second year.

:::pause
When is the entry of $A^2$ in row $i$ and column $j$ positive? And that of $A^k$?
+++
The entry of $A^2$ is $\sum_l a_{il}a_{lj}$. No term is negative, so nothing can cancel. The sum is positive exactly if for some $l$ there are arrows from $j$ to $l$ and from $l$ to $i$. In general *the entry of $A^k$ is positive exactly if there is a path of exactly $k$ arrows from $j$ to $i$.*
:::

So only the arrows count for the zeros, and not the size of the entries.

:::atom lin.positive.irreducible | Irreducible and primitive matrices
Let $n \ge 1$. A real $n \times n$ matrix $A$ without negative entries is *irreducible* if there is a path of at least one arrow from every place to every place. It is *primitive* if for some whole number $k \ge 1$ the power $A^k$ has only positive entries.
:::

The matrix of the beetles is irreducible. It is not primitive, since after $k$ steps there is exactly one place that one can have reached from a given one. For example $A^3$ is the unit matrix.

::live lin-positive/own-arrows

::drills arrows

## One direction, even so

What is left of Perron's theorem if we only know that the matrix is irreducible? The proof with averages breaks down, because some weights may be $0$. Then the gap need not shrink. But there is a trick. *Allow a rest:* in each step one may follow an arrow or stay where one is. This is the matrix $I + A$.

:::pause
There are $n$ places. Why has $(I + A)^{n-1}$ only positive entries?
+++
From each place to each other one there is a path that visits no place twice. It has at most $n - 1$ arrows. Use the remaining steps for resting. So every place is reached with exactly $n - 1$ steps of the new kind.
:::

By Perron's theorem the matrix $B = (I + A)^{n-1}$ has one positive direction $v$. And $A$ commutes with $B$. So $B(Av) = A(Bv)$ is a multiple of $Av$, which means that $Av$ is also kept by $B$. All eigenvectors of $B$ for this eigenvalue are multiples of $v$. *So $Av = \rho v$.* As $A$ has an arrow into every place, $Av$ has positive entries, and $\rho > 0$.

:::atom lin.positive.frobenius | One positive direction, with zeros allowed
Let $A$ be irreducible. There are a number $\rho > 0$, a column $v$ and a row $u$ with positive entries such that $Av = \rho v$ and $uA = \rho u$. All eigenvectors for $\rho$ are multiples of $v$, and every eigenvector without negative entries belongs to $\rho$. Every complex eigenvalue satisfies $|\lambda| \le \rho$. (Frobenius)
:::

So for the beetles there is exactly one mixture of ages that grows evenly. It is $6 : 3 : 1$, with $\rho = 1$. The number $\rho = \rho(A)$ is called the *Perron number*.

The difference from before is a small one. For the eigenvalues other than $\rho$ we now know only $|\lambda| \le \rho$ in place of $|\lambda| < \rho$. *All the trouble of the beetles lies in this sign.*

::drills one-direction

## The clock

What do the beetles have that hinders them from forgetting? All round trips have a length that is a multiple of $3$. So one can hang up a clock with three hours. The beetles of age $1$ at hour $0$ that survive the year are of age $2$ at hour $1$. Take the beetles that are young in the first year and those that are young in the second year. A descendant of the first group and one of the second *are never of the same age in the same year*.

In general let $A$ be irreducible, from here to the end of this section, and let $h$ be the greatest common divisor of the lengths of all round trips. It is called the *period* of $A$.

:::pause
Suppose that beetles already have a few young ones in their second year, so that there is also an arrow from $2$ to $1$. Which round trips are there now? What is the period? Which lengths of round trips from $1$ to $1$ are possible?
+++
There are round trips of the lengths $2$ and $3$. The period is $1$. A round trip from $1$ comes back to $1$ for the first time after two or three steps, then again after two or three, and so on, in any order. So the possible lengths are the numbers $2a + 3b$ with whole numbers $a, b \ge 0$ that are not both $0$. These are all numbers from $2$ on: an even one is made of twos, and an odd one of a three and twos.
:::

In general, too, all large lengths occur that the clock allows. Fix a place $p$. Round trips from $p$ can be made one after the other, so their lengths can be added. [The greatest common divisor of these lengths is $h$ again][^same]. Divide them all by $h$. This gives whole numbers without a common divisor greater than $1$, and with two of them their sum is among them, too. [Some small numbers may be missing, but from some number on all are there](/atom/prob.chains.aperiodic.proof). So *from some number on every multiple of $h$ is the length of a round trip from $p$.* Now let $h = 1$. To go from one place to another, take a fixed path over $p$ and make round trips from $p$ on the way. So one can come from every place to every place in exactly $k$ steps for all large $k$. *Then $A$ is primitive, and [every beginning other than $0$ without negative entries is forgotten][^forget].*

[^same]: Let $d$ be the greatest common divisor of the lengths of the round trips from $p$. Take any round trip, say from $q$ and of the length $t$. Go from $p$ to $q$ and back, once with this round trip in between and once without it. Both lengths are multiples of $d$, and so is their difference $t$. So $d$ divides the lengths of all round trips, and $d = h$.

[^forget]: Let $B = A^m$ have only positive entries. The kept direction $v$ of $A$ is also the one of $B$. For $x \ne 0$ without negative entries $Bx$ has only positive entries, so the directions of $x, Bx, B^2x, \ldots$ tend to the direction of $v$. The same holds if one begins with $Ax, A^2x, \ldots, A^{m-1}x$. These are not $0$ either, because an arrow starts at every place. Together these are all the columns $A^kx$. If $h > 1$, two beginnings at places with different hours never meet at the same place at the same time.

:::atom lin.positive.primitive | When the beginning is forgotten
Let $A$ be irreducible with the Perron number $\rho$ and the period $h$. The eigenvalues with $|\lambda| = \rho$ are exactly the $h$ numbers $\rho\zeta$ with $\zeta^h = 1$. In particular $A$ is primitive exactly if $h = 1$, and exactly if every other eigenvalue satisfies $|\lambda| < \rho$.
:::

Here is the reason for the eigenvalues. Let $c(i)$ be the hour at which the place $i$ is reached from a fixed place. It does not depend on the path: two paths to $i$ can be continued by the same way back, and both round trips are multiples of $h$. Each arrow leads one hour further. Now turn the coordinate $v_i$ of the positive eigenvector by the angle that belongs to its hour, and take $z_i = \zeta^{-c(i)}v_i$.

:::pause
Calculate $(Az)_i$. Which hour have all places $j$ from which an arrow leads to $i$?
+++
They all have the hour $c(i) - 1$. So $(Az)_i = \sum_j a_{ij}\zeta^{-c(i) + 1}v_j = \zeta \cdot \zeta^{-c(i)}\,(Av)_i = \rho\zeta\,z_i$. *So $\rho\zeta$ is an eigenvalue.*
:::

For the other direction one reads this backwards. Let $Az = \lambda z$ with $z \ne 0$ and $|\lambda| = \rho$, and put $\zeta = \frac\lambda\rho$. Then $\rho|z| \le A|z|$, and multiplied by the kept positive row $u$ both sides are equal. So $\rho|z| = A|z|$, and $|z|$ is a multiple of $v$, so no $z_j$ is $0$. The equation also says that in no sum $\sum_j a_{ij}z_j$ anything cancels: all numbers that enter at one place have the same direction. This is the direction of $\lambda z_i$. So for each arrow $j \to i$ we have $\frac{z_j}{|z_j|} = \zeta\,\frac{z_i}{|z_i|}$: along each arrow the direction turns by the same angle. After a round trip of the length $k$ it must be back, so $\zeta^k = 1$. For large $q$ both $qh$ and $(q + 1)h$ are lengths of round trips. So $\zeta^{qh} = \zeta^{(q + 1)h} = 1$, and the quotient is $\zeta^h = 1$.

:::figure powers
The powers 1 to 7. A dark field is a positive entry. Above: the beetles of the opening. Below: beetles that also have young ones in their second year. From the fifth power on there is no zero.
:::

::drills clock

## How long must one wait?

Is a given matrix with many zeros primitive? One can calculate its powers. But when may one stop, if there is still a zero?

:::atom lin.positive.wielandt | How long one has to wait for positive entries
If a matrix with $n$ rows and columns is primitive, all entries of $A^k$ are positive for every $k \ge (n - 1)^2 + 1$. For each $n \ge 2$ there is a primitive matrix that needs all of this. (Wielandt)
:::

The matrix that needs so long is [a ring with one short cut][^short]: the arrows $1 \to 2 \to \cdots \to n \to 1$, and $n \to 2$. There are round trips of the lengths $n$ and $n - 1$, and no shorter ones.

[^short]: ![short]
  Four places in a ring, with one short cut from 4 to 2. A trip from 1 to 1 can have the lengths 4, 7, 8, 10, 11 and so on, but not 9.

:::pause
Let $n = 4$. Why is there no trip from $1$ to $1$ with exactly $9$ steps?
+++
The trip consists of $a$ rounds that come back to $1$ and $b$ rounds over the short cut, so its length is $4a + 3b$. The last arrow leads to $1$, so $a \ge 1$. If $4a + 3b = 9$, then $3$ divides $a$. So $a \ge 3$ and the length would be at least $12$.
:::

So *a primitive matrix with four rows has shown it at the latest after ten steps.* If $A^{10}$ still has a zero, every power has one.

:::write whole-proof proof | One positive direction
Let $A$ be an irreducible matrix with $n$ rows. Use Perron's theorem for matrices with positive entries, and prove without looking back that $A$ has an eigenvector with positive entries and a positive eigenvalue.
+++ hint
Which matrix has positive entries and commutes with $A$?
+++
Let $B = (I + A)^{n-1} = \sum_k \binom{n - 1}k A^k$. The entry of $A^k$ in row $i$ and column $j$ is positive exactly if there is a path with $k$ arrows from $j$ to $i$. For all $i$ and $j$ there is one with at most $n - 1$ arrows, because one can leave out rounds. (For $i = j$ take $k = 0$.) So all entries of $B$ are positive.

By Perron's theorem $Bv = \sigma v$ with a positive column $v$, and every eigenvector of $B$ for $\sigma$ is a multiple of $v$. Now $B(Av) = A(Bv) = \sigma\,Av$. So $Av = \rho v$ for some $\rho$. As an arrow leads into each place, each row of $A$ has a positive entry. So $Av$ has positive entries, and $\rho > 0$.
:::

:::recall guess
It would be enough if some beetles had young ones a year earlier, however few. Then there would be round trips of the lengths $2$ and $3$, without a common divisor greater than $1$, and the ages would mix. As long as all round trips are multiples of three years, three populations live side by side and never mix. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If nothing can cancel, it is enough to ask whether there is a path.
- "Every place can be reached" does not say ["all at the same time"](/read/dev.prob.chains.forget.six-starts). If the matrix is irreducible and the lengths of all round trips have a common divisor $d > 1$, there is a clock with $d$ hours that never stops.
- If a matrix is inconvenient, look for a better one that commutes with it.
- If an irreducible matrix without negative entries has several eigenvalues of the *greatest* absolute value, there is a clock.
:::

A net of web pages can lack both properties. There may be pages without a way back. And even if every page can be reached from every other, the lengths of all round trips may have a common divisor greater than $1$, as for pages in one large ring. [One small change repairs both](/read/dev.lin.positive.links.thousand-pages).

## Problems

:::write diagonal proof | One loop is enough
Let $A$ be irreducible, and let one single entry on the diagonal be positive. Show that $A$ is primitive. Show also that all entries of $A^{2n-2}$ are positive, where $n \ge 2$ is the number of rows.
+++ hint
The loop is a place where one can wait.
+++
Let $a_{pp} > 0$. The loop at $p$ is a round trip of the length $1$, so the period is $1$, and $A$ is primitive.

From any $j$ there is a path to $p$ with at most $n - 1$ arrows, and from $p$ one to any $i$ with at most $n - 1$ arrows. Wait at $p$ for the missing steps. So there is a path from $j$ to $i$ with exactly $2n - 2$ arrows.
:::

:::write traces proof | What the traces see
Let $A$ be irreducible with the period $h$.

(a) Show that the trace of $A^k$ is $0$ if $h$ does not divide $k$.

(b) Show that for some $k$ the trace of $A^{hk}$ is positive.

(c) The trace of $A^k$ is the sum of the powers $\lambda^k$ over all eigenvalues, with multiplicities. Check (a) for the beetles in this way.
+++ hint
An entry on the diagonal of $A^k$ is a sum of products of entries of $A$. Which walks belong to them?
+++
(a) An entry on the diagonal of $A^k$ is positive only if there is a round trip with $k$ arrows. Then $h$ divides $k$. So all entries on the diagonal are $0$ otherwise.

(b) There is a round trip, and its length is some $hk$. The entry of $A^{hk}$ on the diagonal at its start is positive, and no other one is negative.

(c) The eigenvalues are the three numbers with $\lambda^3 = 1$. Their sum is $0$, and the sum of their squares is $0$, because squaring permutes them. The sum of their cubes is $3$, and $A^3 = I$ has the trace $3$.
:::

:::write no-way-back proof | No way back
The matrices $\begin{pmatrix}1 & 0\\ 1 & 2\end{pmatrix}$, $\begin{pmatrix}2 & 0\\ 1 & 1\end{pmatrix}$ and $\begin{pmatrix}1 & 0\\ 1 & 1\end{pmatrix}$ have the same arrows. From $1$ one gets to $2$, and there is no way back.

(a) For each of them find all directions without negative entries that are kept.

(b) To which direction does $A^kx$ tend if both coordinates of $x$ are positive? Which part of the theorem has been lost?
+++ hint
The column $(0, 1)$ is always kept. Is there another one?
+++
(a) The column $(0, 1)$ is always an eigenvector. For the first matrix the other eigenvalue is $1$ with the eigenvector $(1, -1)$, which has a negative entry. For the second one it is $2$ with $(1, 1)$, so there are two directions. For the third one $1$ is the only eigenvalue, and $x_1 + x_2 = x_2$ forces $x_1 = 0$. So all eigenvectors are multiples of $(0, 1)$.

(b) Begin with $(a, b)$. After $k$ steps the first matrix gives $\bigl(a,\ (2^k - 1)a + 2^kb\bigr)$ and the second one $\bigl(2^ka,\ (2^k - 1)a + b\bigr)$, as one checks step by step. Divide by $2^k$. The direction tends to $(0, a + b)$, that is $(0, 1)$, for the first one, and to $(a, a)$, that is $(1, 1)$, for the second one. The third matrix gives $(a,\ b + ka)$. So the direction tends to $(0, 1)$, but only like $\frac1k$.

*Without a way back there can be several kept directions, the limit can have zeros, and the arrows alone no longer decide. The size of the entries matters.*
:::
