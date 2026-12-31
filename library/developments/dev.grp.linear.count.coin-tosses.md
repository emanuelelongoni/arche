---
id: dev.grp.linear.count.coin-tosses
title: How many invertible matrices are there?
status: draft
commission: the reading "how-many-invertible-matrices-there" of the inquiry "gl" in docs/proposals/levels (issue 3234)
mathematics: dev.grp.linear.count.coin-tosses/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Draw a square of a hundred rows and a hundred columns, and toss a fair coin for each of its ten thousand places, each time independently of the others. Heads is $1$, tails is $0$. Then calculate with these numbers modulo $2$, so that $1 + 1 = 0$. Can the matrix be inverted?

It can, unless [some of its columns add up to zero][^sums]. There are $2^{100} - 1$ ways to choose one column or more. For each choice the sum is zero with the chance $2^{-100}$, because the last column of the choice would have to be exactly the sum of the others, in all hundred places. So there are $2^{100} - 1$ dangers, and each has the chance $2^{-100}$. *On the average about one of them comes true, and one is enough to spoil the matrix.*

[^sums]: A square matrix over a field is invertible exactly if its columns are independent. Modulo $2$ the only factors are $0$ and $1$. So columns are dependent exactly if one or more of them have the sum zero.

:::write guess line | Write your guess
Take a hundred such matrices. How many of them can be inverted, about?
:::

## A matrix is a basis

Begin small. There are sixteen squares with two rows and two columns of zeros and ones.

:::pause
How many of the sixteen can be inverted modulo $2$? Choose the first column, then the second.
+++
The first column may be anything but zero: $3$ choices. The second may not be zero, and it may not be the first column again: $2$ choices. So there are $6$.
:::

Two things made this easy. We looked at a matrix one column at a time. And we asked for each new column only what the old ones forbid. The first of the two is worth a closer look, because it holds for every field.

The columns of a matrix $g$ are the vectors $ge_1, \dots, ge_n$, the images of the standard basis. A linear map [may do anything on a basis, and it is known from what it does there](/read/dev.lin.bases.maps.any-values). So every list of $n$ vectors is the list of columns of exactly one matrix. And the matrix is invertible exactly if the list is a basis. *To count invertible matrices is to count ordered bases.*

:::atom grp.linear.ordered-bases-are-a-torsor | Between two bases there is exactly one matrix
Let $F$ be a field and $n \ge 1$. For every two ordered bases $(v_1, \dots, v_n)$ and $(w_1, \dots, w_n)$ of $F^n$ there is exactly one invertible matrix $g$ with $gv_1 = w_1, \dots, gv_n = w_n$.

If one starts from the standard basis, $g$ is the matrix with the columns $w_1, \dots, w_n$.
:::

If the elements of a set that is not empty are [carried to one another in exactly one way][^torsor] by a group, the set has as many elements as the group: fix an element $x$, and each element is $gx$ for exactly one $g$. In general the group gives no reason to prefer one basis. But as soon as we choose one, and in $F^n$ we have chosen it by writing coordinates, the bases and the matrices are the same thing.

[^torsor]: Such a set is called a *torsor*. The hours on a clock are one for the group of the turns: [What is a set without an origin?](/read/dev.grp.actions.torsors.fibre-of-multiplication)

## One vector after the other

Now let $F$ be a field with $q$ elements. For $q$ prime these are the remainders modulo $q$. How many ordered bases has $F^n$?

The first vector is any vector but zero, so there are $q^n - 1$ choices. For the second here is a tempting thought. *Once the first vector is chosen, one dimension is used up. What is left has dimension $n - 1$, and I need a non-zero vector there. That makes $q^{n-1} - 1$ choices, then $q^{n-2} - 1$, and so on.*

:::pause
For $n = q = 2$ this gives $3 \cdot 1 = 3$, but there are $6$. What has been forgotten?
+++
After the first vector $v$ is chosen, two vectors that differ by a multiple of $v$ look the same "in what is left". But they are different vectors, and they give different bases. For $n = q = 2$ the second vector $w$ and the vector $w + v$ were counted as one.

Each choice in what is left stands for $q$ vectors at the second step, for $q^2$ at the third, and so on.
:::

So let us ask again what the old vectors forbid. If $v_1, \dots, v_k$ are independent, then [$v_1, \dots, v_k, v$ are independent exactly if $v$ is not in the span][^avoid] of the old ones. The span consists of the sums $c_1v_1 + \dots + c_kv_k$. There are $q$ possibilities for each factor, and different factors give different sums. So the span has $q^k$ vectors, *whichever vectors were chosen before*. This leaves $q^n - q^k$ choices.

[^avoid]: ![avoid]
  The plane over the field with three elements. After the first vector its three multiples are forbidden. Six of the nine vectors remain.
  If $c_1v_1 + \dots + c_kv_k + cv = 0$ and $c \ne 0$, one can solve for $v$, and so $v$ is in the span. If $c = 0$, the other factors are zero too.

:::atom grp.linear.count-independent-tuples | How many independent lists there are
Let $F$ be a field with $q$ elements and $0 \le k \le n$. The number of independent lists $(v_1, \dots, v_k)$ of vectors of $F^n$ is

$$\prod_{0 \le i < k} (q^n - q^i) = (q^n - 1)(q^n - q)(q^n - q^2) \cdots (q^n - q^{k-1}) .$$

For $k = 0$ the product has no factor and is $1$. This counts the empty list.
:::

In a space of dimension $n$ [a list of $n$ independent vectors is a basis](/read/dev.lin.dimension.size.changing-places). So we take $k = n$.

:::atom grp.linear.order-of-gl | How many invertible matrices there are
Let $F$ be a field with $q$ elements and $n \ge 1$. The number of invertible $n \times n$ matrices over $F$ is

$$(q^n - 1)(q^n - q) \cdots (q^n - q^{n-1}) .$$
:::

The group of these matrices is written $GL_n(F)$. Over the field with two elements it has $6$ elements for $n = 2$ and $7 \cdot 6 \cdot 4 = 168$ for $n = 3$. The false count is not useless. Take the factor $q^k$ out of $q^n - q^k$ each time, and what remains is $(q^n - 1)(q^{n-1} - 1) \cdots (q - 1)$. It is the true number divided by $q \cdot q^2 \cdots q^{n-1}$.

::drills count

## Most of the danger lies in the last columns

Back to the coins. Suppose that the first $k$ columns are independent. The next column spoils everything if it falls into their span, and that happens with the chance $\frac{2^k}{2^{100}}$. For the first column this is $2^{-100}$. It stays tiny for a long time. The last column but one falls with the chance $\frac14$, and the last with the chance $\frac12$. [So nearly the whole danger lies in the last few columns][^danger], and there are always only a few of these, however large the matrix is.

[^danger]: ![danger]
  The chance that the next column of a square with ten columns spoils everything, if the columns before it are independent. It doubles at each step, and the first bars are so low that one can hardly see them.

For a field with $q$ elements divide the number of invertible matrices by the number $q^{n^2}$ of all matrices, one factor $q^n$ for each column. The factor for the column after $k$ others becomes $1 - q^{k-n}$. So the share of the invertible matrices is

$$P_n(q) = \Bigl(1 - \frac1q\Bigr)\Bigl(1 - \frac1{q^2}\Bigr) \cdots \Bigl(1 - \frac1{q^n}\Bigr) .$$

| $n$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ |
|---|---|---|---|---|---|---|
| $P_n(2)$ | $0.5$ | $0.375$ | $0.328$ | $0.308$ | $0.298$ | $0.293$ |

:::note
![shares]
*The share for $n = 1, \dots, 6$ and $q = 2$.* Each dark square is a little smaller than the one before, and soon one cannot see the difference.
:::

The numbers fall. Each new factor is smaller than $1$. Can they fall to zero?

:::pause
Let $a_1, \dots, a_m$ be numbers between $0$ and $1$. Show that $(1 - a_1) \cdots (1 - a_m) \ge 1 - (a_1 + \dots + a_m)$. Then find a positive bound from below for $P_n(2)$ that does not depend on $n$. Leave the first two factors as they are.
+++
Think of dangers with the chances $a_i$ that have nothing to do with each other. The left side is the chance that none comes true. The chance that at least one does is at most the sum. For a proof without chances add one factor at a time: if the product so far is at least $1 - s$, then $(1 - s)(1 - a) = 1 - s - a + sa \ge 1 - s - a$.

For $q = 2$ the factors from the third on lose at most $\frac18 + \frac1{16} + \dots = \frac14$ together. So $P_n(2) \ge \frac12 \cdot \frac34 \cdot \frac34 = \frac9{32}$ for all $n \ge 2$.
:::

:::atom grp.invertible.share | Which share of all matrices is invertible
Let $F$ be a field with $q$ elements. The share $P_n(q)$ of the invertible matrices among all $n \times n$ matrices over $F$ falls strictly as $n$ grows. It has a limit $P_\infty(q)$ with

$$1 - \frac1q - \frac1{q^2} < P_\infty(q) < \Bigl(1 - \frac1q\Bigr)\Bigl(1 - \frac1{q^2}\Bigr) .$$
:::

For $q = 2$ the bounds are $\frac14$ and $\frac38$. The product itself, calculated for $n = 100$, is $0.2888$ to four places. The limit is hardly smaller: all factors after the hundredth together are at least $1 - \sum_{j > 100}2^{-j} = 1 - 2^{-100}$. *So about $29$ of a hundred matrices can be inverted.* If you take $q = 101$ in place of $2$, about $99$ of a hundred can.

::live grp-linear/own-coins

## One danger on the average

But on the average $1 - 2^{-100}$ sums of columns are zero, so almost one. How can $29$ matrices in a hundred have none?

Look at a matrix in which two choices of columns have the sum zero. Add the two sums. The columns that stand in both cancel, and there is [a third choice with the sum zero][^third]. So the number of vanishing sums can be $0$ or $1$ or $3$, but never $2$.

[^third]: Say, the columns $1, 2, 5$ add up to zero, and so do $2, 3$. Then so do the columns $1, 3, 5$. The choices with the sum zero, together with the empty choice, are the vectors $x$ with $mx = 0$. They form a space over the field with two elements, and such a space has $1, 2, 4, 8, \dots$ elements.

:::pause
Which numbers of vanishing sums are possible? And what does this do to the average?
+++
The vectors $x$ with $mx = 0$ form a space with $2^d$ elements, and one of them is $0$. So the number is $2^d - 1$ with $0 \le d \le n$, and each of these numbers $0, 1, 3, 7, \dots, 2^n - 1$ occurs: take a diagonal matrix with $d$ zeros and $n - d$ ones.

For $n = 100$ the [shares][^nullity] are $0.289$ for none, $0.578$ for one, $0.128$ for three, $0.005$ for seven, and nearly nothing for more. The average is about $0.578 + 3 \cdot 0.128 + 7 \cdot 0.005 \approx 1$. The matrices with three or seven make up for almost all that is missing in those with none.
:::

[^nullity]: Let $N(n, k)$ be the number of independent lists of $k$ vectors in $F^n$, for $q = 2$. A space of dimension $d$ has $N(d, d)$ ordered bases, so $F^n$ has $\frac{N(n, d)}{N(d, d)}$ subspaces of dimension $d$. How many matrices have such a subspace as the set of all $x$ with $mx = 0$? Extend a basis of it to a basis of $F^n$. The $n - d$ new vectors must have independent images, which gives $N(n, n - d)$ matrices. So the share is $\frac{N(n, d)\,N(n, n - d)}{N(d, d)\,2^{n^2}}$. For $n = 100$ all $d \ge 4$ together have the share $0.00005$.

*An average says how much there is, and not how it is spread.* If the $N = 2^{100} - 1$ dangers were independent of each other, all of them would be avoided with the chance $\bigl(1 - \frac1{N+1}\bigr)^N$, which is [about $\frac1e$][^euler] or $37$ in a hundred. Here $2$, $4$, $5$ or $6$ vanishing sums never occur, and the shares are others: about $29$ of a hundred matrices have none, and $58$ have exactly one.

[^euler]: The chance is $\bigl(1 + \frac1N\bigr)^{-N}$. The integral of $\frac1t$ from $1$ to $1 + \frac1N$ is $\log\bigl(1 + \frac1N\bigr)$ and lies between $\frac1{N+1}$ and $\frac1N$. So the chance lies between $e^{-1}$ and $e^{-N/(N+1)} = e^{-1}e^{1/(N+1)} < e^{-1}\bigl(1 + \frac1N\bigr)$, and it differs from $\frac1e$ by less than $\frac1N$.

## The matrices of determinant one

Among the invertible matrices are those of determinant $1$. They form a subgroup, the *special linear group* $SL_n(F)$ of the *general linear group* $GL_n(F)$ of all invertible matrices. How many are there?

[The determinant of a product is the product of the determinants](/read/dev.lin.det.maps.same-factor). So $\det$ is a homomorphism from $GL_n(F)$ to the group $F^\ast$ of the $q - 1$ numbers other than zero. It takes every value: put $d$ in the first place of the identity matrix. The matrices of determinant $1$ are its kernel, and [the matrices of determinant $d$ are a coset of the kernel](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel). All cosets have the same size.

:::atom grp.linear.order-of-sl | How many matrices have determinant one
Let $F$ be a field with $q$ elements and $n \ge 1$. For every $d \ne 0$ in $F$ there are equally many $n \times n$ matrices of determinant $d$, namely

$$\frac{(q^n - 1)(q^n - q) \cdots (q^n - q^{n-1})}{q - 1} .$$
:::

So if one chooses fairly among all *invertible* matrices, the determinant is a fair choice among the $q - 1$ numbers. The value $0$ does not join in this.

::drills determinants

:::write whole-proof proof | The count from memory
Let $F$ be a field with $q$ elements and $n \ge 1$. Prove without looking back that there are $(q^n - 1)(q^n - q) \cdots (q^n - q^{n-1})$ invertible $n \times n$ matrices over $F$.
+++ hint
Which lists of columns are allowed? What does a new column have to avoid?
+++
A matrix is the list of its columns, and it is invertible exactly if the columns are independent. Choose them one after the other. Let the first $k$ columns $v_1, \dots, v_k$ be independent, with $0 \le k < n$. A further vector $v$ keeps the list independent exactly if it is not in the span of $v_1, \dots, v_k$. Indeed, a vector of the span makes the list dependent. And if $c_1v_1 + \dots + c_kv_k + cv = 0$ with $v$ outside the span, then $c = 0$, because otherwise $v$ would be in the span, and then all $c_i$ are $0$ too.

The span has $q^k$ elements, for the $q^k$ lists $(c_1, \dots, c_k)$ give different sums. So there are $q^n - q^k$ choices for the next column, whatever the first ones are. Every independent list arises exactly once in this way. Multiply the numbers for $k = 0, 1, \dots, n - 1$.
:::

:::recall guess
About $29$ of a hundred. For large matrices the chance does not tend to $0$, but to about $0.289$. This was your guess about a hundred matrices of coins:
:::

To count the matrices one asked where a basis can go. One can also ask which steps lead there: [what can be done if only slides are allowed?](/read/dev.grp.linear.slides.turned-square)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An invertible matrix is an ordered basis, written as a list of columns. Exactly one invertible matrix carries a given basis to another given one.
- Count a basis vector by vector. The next vector has to avoid the span of the old ones, and the size of this span depends only on their number.
- Over a finite field a large matrix, with all entries chosen uniformly and independently, is invertible with a chance that has a positive limit. Most of the danger lies in the last few columns.
- An average of one does not mean that it happens nearly always. Ask how the number is spread. Some matrices have three vanishing sums or more, and others have none.
- Over a finite field each determinant other than $0$ belongs to equally many matrices.
:::

## Problems

::problem x.grp.invertible.two-vectors-on-average

:::write exactly-one-sum proof | One is missing
Let $F$ be a field with $q$ elements and $n \ge 1$. We count the $n \times n$ matrices $m$ for which the vectors $x$ with $mx = 0$ form a line. (In other words, the matrices of rank $n - 1$.)

(a) How many lines through $0$ are there in $F^n$?

(b) Fix a line $\ell$. How many matrices $m$ have $\ell$ as the set of all $x$ with $mx = 0$?

(c) Multiply (a) by (b) to count all matrices of rank $n - 1$. Divide this number by the number of invertible matrices. For coins, $q = 2$, what happens to the quotient when $n$ is large?
+++ hint
(b) Take a basis of $F^n$ that begins with a vector of $\ell$. Where may its other vectors go?
+++
(a) Each line has $q - 1$ vectors other than $0$, and two different lines share only $0$. So there are $\frac{q^n - 1}{q - 1}$ lines.

(b) Let $b_1, \dots, b_n$ be a basis with $b_1$ on $\ell$. A linear map is given by the images of the $b_i$. We need $mb_1 = 0$, and the images of $b_2, \dots, b_n$ must be independent. Otherwise some $c_2b_2 + \dots + c_nb_n \ne 0$ would go to $0$ too, and it is not on $\ell$. Conversely, if they are independent, only the multiples of $b_1$ go to $0$. So there are $(q^n - 1)(q^n - q) \cdots (q^n - q^{n-2})$ such matrices, the number of independent lists of length $n - 1$. (For $n = 1$ this is $1$, for the empty list: only the zero matrix.)

(c) Together there are $\frac{q^n - 1}{q - 1}(q^n - 1) \cdots (q^n - q^{n-2})$ matrices. The number of invertible ones has one more factor $q^n - q^{n-1} = q^{n-1}(q - 1)$ in place of the first fraction. So the quotient is
$$\frac{q^n - 1}{q^{n-1}(q - 1)^2} .$$
For $q = 2$ it is $2 - 2^{1-n}$, and this tends to $2$. *A large square of coins has exactly one vanishing sum nearly twice as often as none.* And $0.578$ is indeed twice $0.289$.
:::

:::write not-a-field proof | When not every number can be divided by
A square matrix of whole numbers modulo $m$ can be inverted, modulo $m$, exactly if its determinant has an inverse modulo $m$. (For the field case this is familiar. In general, if the determinant has an inverse, the formula for the inverse matrix works. And if $AB = 1$ modulo $m$, then $\det A \cdot \det B = 1$ modulo $m$. You may use this.)

(a) How many invertible $2 \times 2$ matrices are there modulo $4$? Compare them with the matrices modulo $2$.

(b) How many are there modulo $6$?

(c) Let $m \ge 2$. Show that the share of the invertible matrices among all $2 \times 2$ matrices modulo $m$ is the product of $\bigl(1 - \frac1p\bigr)\bigl(1 - \frac1{p^2}\bigr)$ over the primes $p$ that divide $m$.
+++ hint
(a) An odd number is invertible modulo $4$. (b) A number modulo $6$ is the same as a number modulo $2$ and a number modulo $3$.
+++
(a) A number is invertible modulo $4$ exactly if it is odd, that is, invertible modulo $2$. So a matrix modulo $4$ is invertible exactly if it is invertible when read modulo $2$. Every entry modulo $2$ comes from two entries modulo $4$, so every matrix comes from $2^4 = 16$. This gives $6 \cdot 16 = 96$ of the $256$ matrices. The share is $\frac38$ in both cases.

(b) A remainder modulo $6$ is known from its remainders modulo $2$ and modulo $3$, and every pair of these occurs. This is compatible with sums and products, so also with determinants. A determinant is invertible modulo $6$ exactly if it is neither $0$ modulo $2$ nor $0$ modulo $3$. So there are $6 \cdot 48 = 288$, because there are $(9 - 1)(9 - 3) = 48$ modulo $3$. The share of $288$ in $6^4 = 1296$ is $\frac29 = \frac38 \cdot \frac{16}{27}$.

(c) First let $m = p^k$ be a power of a prime. If $p$ divides $a$, then $p$ divides every multiple of $a$, and no multiple is $1$ modulo $p^k$. If $p$ does not divide $a$, then $p^k$ divides $a(x - y)$ only if it divides $x - y$. So the products $ax$ are different for different $x$ modulo $p^k$, and one of them is $1$. Hence a number is invertible modulo $p^k$ exactly if $p$ does not divide it, and a matrix is invertible modulo $p^k$ exactly if it is invertible modulo $p$. Every matrix modulo $p$ comes from equally many modulo $p^k$. So the share is the same as modulo $p$, that is $\bigl(1 - \frac1p\bigr)\bigl(1 - \frac1{p^2}\bigr)$. Now let $m$ be the product of powers $p_i^{k_i}$ of different primes. Send a number modulo $m$ to its remainders modulo all the $p_i^{k_i}$. Two numbers with the same remainders have a difference that all $p_i^{k_i}$ divide, and so $m$ divides it. Hence different numbers have different lists of remainders. There are $m$ numbers and $m$ lists, so every list occurs exactly once. This is compatible with sums and products. So a matrix modulo $m$ is the same as a choice of one matrix modulo each $p_i^{k_i}$. Its determinant is invertible exactly if it is invertible modulo each $p_i^{k_i}$, so the matrix is invertible exactly if all the chosen ones are. So the shares are multiplied.
:::
