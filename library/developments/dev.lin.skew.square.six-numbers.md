---
id: dev.lin.skew.square.six-numbers
title: Why is the determinant of a skew matrix a square?
status: draft
commission: the reading "why-skew-determinant-square" of the inquiry "symplectic" in docs/proposals/levels/designs/symplectic.yaml
mathematics: dev.lin.skew.square.six-numbers/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Write six whole numbers above the diagonal of a table with four rows. Below the diagonal write the same numbers with the opposite sign, and zeros on the diagonal. For example
$$A=\begin{pmatrix}0&1&2&3\\-1&0&4&5\\-2&-4&0&6\\-3&-5&-6&0\end{pmatrix} .$$
Its determinant is $64$.

::live lin-skew/six

:::write guess line
Change the numbers and watch the determinant. It is always a square. How does one get the root from the six numbers? Try tables with many zeros first.
:::

For [odd size](/read/dev.lin.skew.even.stakes) the determinant of such an alternating matrix is $0$. For even size its terms do not cancel, and they seem to have a secret.

## A square of some number

One half of the secret follows at once from what we know.

:::pause
There is a basis in which an alternating form looks very simple. What does this say about the determinant of $A$?
+++
If the rank is less than $n$, the determinant is $0$. Otherwise [there is a basis of pairs](/read/dev.lin.skew.even.stakes). So $A=B^{\mathsf T}DB$ with an invertible matrix $B$, where $D$ consists of blocks $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ on the diagonal. As $\det D=1$, we get $\det A=(\det B)^2$.
:::

So over every field the determinant is the square of some number. But this number $\det B$ comes from a basis that one has to find, with divisions. The experiment says more: for whole numbers the root is whole. *There should be a formula for the root, without any division.*

For our table the root is $8$. There are three ways to split the four indices into two pairs, and they give the products $1\cdot6=6$, $2\cdot5=10$ and $3\cdot4=12$. And $6-10+12=8$. This expression is an old friend:
$$a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23} .$$
[It decided whether a sum of planes is a plane.](/read/dev.lin.wedge.sums.two-ropes)

:::recall guess
For four rows the root is $a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23}$. We still have to see why, and what comes for six rows.
:::

::drills four

## The highest power

So let us read the table as a sum of planes. For an alternating matrix with $2n$ rows let
$$\omega=\sum_{i<j}a_{ij}\,e_i\wedge e_j .$$
For four rows we know that $\omega\wedge\omega$ is $2$ times our expression times $e_1\wedge e_2\wedge e_3\wedge e_4$. For $2n$ rows take $n$ factors.

:::write highest-power proof | Multiply out
Let $n=3$. Which terms of $\omega\wedge\omega\wedge\omega$ are not $0$? How often does each of them occur? Then say it for any $n$.
+++ hint
Two elements of $\Lambda^2$ may be exchanged without a sign.
+++
One chooses a pair from each of the three factors. If an index occurs twice, the term is $0$. So the three pairs contain each of the six indices exactly once. This is a way to split the six indices into pairs. The three pairs can come from the factors in $3!=6$ orders, and all of them give the same.

For any $n$ each way to split $1,\dots,2n$ into pairs occurs $n!$ times. The factor of the term is the product of the $a_{ij}$ of the pairs, and the sign comes from sorting $e_{i_1}\wedge e_{j_1}\wedge\dots\wedge e_{i_n}\wedge e_{j_n}$.
:::

A way to split the indices into pairs is called a *pairing*. For four indices there are $3$ pairings, for six there are $15$, and in general $1\cdot3\cdot5\cdots(2n-1)$.

:::atom comb.matchings.pfaffian | The Pfaffian
Let $A$ be an alternating matrix with $2n$ rows over a commutative ring. Its *Pfaffian* is
$$\operatorname{Pf}A=\sum\pm\,a_{i_1j_1}a_{i_2j_2}\cdots a_{i_nj_n} ,$$
the sum over all pairings $\{i_1,j_1\},\dots,\{i_n,j_n\}$ with $i_k<j_k$. The sign is that of the permutation that puts $i_1,j_1,i_2,j_2,\dots$ in order. Then
$$(\operatorname{Pf}A)^2=\det A .$$
:::

:::aloud
$\operatorname{Pf}A$ | the Pfaffian of A, said "faffian"
:::

There is a way to see the sign. Write the indices in a row, and join each pair by an arc above the row. [Then count the crossings.][^arcs]

[^arcs]: ![arcs]
  The three pairings of four points. Only in the second one do two arcs cross, and it has the minus sign.

:::write crossings proof | The sign is in the crossings
Show that the sign of a pairing is $+1$ if the number of crossings is even, and $-1$ if it is odd.
+++ hint
Write the pairs in the order of their left ends. Count in the sequence $i_1,j_1,i_2,j_2,\dots$ how often a larger number stands before a smaller one, separately for each two pairs.
+++
Let the pair $i<j$ stand before the pair $k<l$, so $i<k$. A larger number stands before a smaller one only if $j$ is larger than $k$ or $l$. If $j<k$, the arcs lie side by side, and this happens not at all. If $k<j<l$, they cross, and it happens once. If $l<j$, one arc lies inside the other one, and it happens twice. So the number of such places is even or odd as the number of crossings is. And this decides the sign of a permutation.
:::

::live lin-skew/arcs

::drills pairings

## Two volumes

Why is the square of this sum the determinant? One can multiply out the square and sort the terms. [Two pairings laid over each other](/atom/comb.matchings.pfaffian.proof-by-pairs-of-matchings) give a permutation with cycles of even length, and this proof belongs to the theory of matchings. We take the other way, which says what the Pfaffian *is*.

Let $B$ be a matrix with $2n$ rows, and send each $e_i$ to $Be_i$. What happens to $\omega$?

:::pause
Show that $\Lambda^2B\,\omega$ belongs to the matrix $BAB^{\mathsf T}$. Then take the highest power on both sides.
+++
$Be_i\wedge Be_j$ has the coordinate $b_{ki}b_{lj}-b_{li}b_{kj}$ at $k<l$. Multiply by $a_{ij}$ and add over $i<j$. Since $a_{ji}=-a_{ij}$, this is $\sum_{i,j}b_{ki}a_{ij}b_{lj}$ over *all* $i,j$, the entry $kl$ of $BAB^{\mathsf T}$.

The highest power lives in $\Lambda^{2n}$, and there [$B$ acts as its determinant](/read/dev.lin.wedge.maps.nine-minors). So the power is multiplied by $\det B$.
:::

:::atom lin.skew.volume | The Pfaffian is a volume
Let $A$ be an alternating matrix with $2n$ rows over a field, and $\omega=\sum_{i<j}a_{ij}\,e_i\wedge e_j$. Then
$$\underbrace{\omega\wedge\dots\wedge\omega}_{n}=n!\,\operatorname{Pf}A\;\,e_1\wedge\dots\wedge e_{2n} .$$
For every matrix $B$ with $2n$ rows
$$\operatorname{Pf}(BAB^{\mathsf T})=\det B\cdot\operatorname{Pf}A .$$
:::

If $n!=0$ in the field, one may not divide the first equation by $n!$. But the second one is an equation between polynomials with whole coefficients in the entries of $A$ and $B$. It holds for letters, where one can divide, and so it holds everywhere.

Now both quantities can be compared. If $A$ becomes $BAB^{\mathsf T}$, then
$$\begin{aligned}\operatorname{Pf}A&\quad\text{is multiplied by}\quad\det B ,\\ \det A&\quad\text{is multiplied by}\quad(\det B)^2 .\end{aligned}$$

:::write square proof | One matrix is enough
Finish the proof that $(\operatorname{Pf}A)^2=\det A$, first for an invertible $A$ over a field.
+++ hint
For which matrix do you know both sides?
+++
Let $D$ consist of $n$ blocks $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$. Only the pairing $12\,|\,34\,|\dots$ gives a term that is not $0$, so $\operatorname{Pf}D=1$. And $\det D=1$. As $A$ is invertible, there is an invertible $B$ with $A=BDB^{\mathsf T}$. So $\operatorname{Pf}A=\det B$, and $\det A=(\det B)^2$.
:::

And if $A$ is not invertible? Then take a table of letters $a_{ij}$ instead of numbers.

1. Fractions of polynomials in these letters form a field, and the table has its entries in it.
2. The table of letters is invertible. For its determinant is a polynomial that is not $0$: it takes the value $1$ if one puts in $D$.
3. So $(\operatorname{Pf}A)^2=\det A$ holds for the letters. This is an equation between two polynomials.
4. In such an equation one may put in any numbers, also those of a matrix that is not invertible.

*The root of the determinant is the volume of the highest power, divided by $n!$.* The determinant does not know the sign of the root, and the Pfaffian does. For $B$ take the exchange of two rows together with the exchange of the same columns. The determinant stays the same, and the Pfaffian changes its sign.

::drills volume

## Odd size again

For odd size there is no pairing, and the determinant is $0$. But Pfaffians still tell something: *what* the matrix sends to $0$.

For three moves with the stakes $a_{12}$, $a_{13}$, $a_{23}$ the solution was $(a_{23},-a_{13},a_{12})$. The entry $i$ is what remains if one leaves out the move $i$, with alternating signs. For five moves leave out one, and take the Pfaffian of the other four.

:::atom lin.skew.odd-kernel | What an odd alternating matrix sends to zero
Let $A$ be an alternating matrix with an odd number $n$ of rows, and let $A_i$ be $A$ without the row and the column $i$. Let
$$p_i=(-1)^{i+1}\operatorname{Pf}(A_i) .$$
Then $Ap=0$. If $A$ is over a field and $p\ne0$, then $A$ has the rank $n-1$, and the solutions of $Ax=0$ are the multiples of $p$.
:::

:::write odd proof | Write one row twice
Prove $Ap=0$.
+++ hint
Put a copy of the row $k$ on top of $A$ and its opposite in front as a column. What is the Pfaffian of this matrix with $n+1$ rows?
+++ hint
Sort the pairings by the partner of the first index.
+++
Let $C$ be this larger matrix. It is alternating, because $a_{kk}=0$. Its first row occurs twice, so $\det C=0$. Then $(\operatorname{Pf}C)^2=0$. For letters this gives $\operatorname{Pf}C=0$, and so it holds always.

Now calculate $\operatorname{Pf}C$ in another way. The first index has a partner, the index $j$ of $A$, and the rest is a pairing for $A_j$. The arc from the first index to $j$ is crossed by an arc for each index among $1,\dots,j-1$ whose partner lies beyond $j$. If $j-1$ is even, this number is even, and otherwise it is odd, since the others among them are partners of each other. So
$$0=\operatorname{Pf}C=\sum_j(-1)^{j+1}a_{kj}\operatorname{Pf}(A_j) ,$$
and this is the entry $k$ of $Ap$.
:::

For the claim on the rank: if $p_i\ne0$, then $\det A_i=p_i^2\ne0$, so $A$ has at least the rank $n-1$. And it has not the rank $n$.

::drills odd

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The determinant of an alternating matrix with $2n$ rows is the square of the Pfaffian. The Pfaffian is a sum over all ways to split the indices into pairs, and the sign is given by the crossings of the arcs.
- The Pfaffian is the volume of the highest power of $\omega=\sum a_{ij}\,e_i\wedge e_j$, divided by $n!$.
- Under a change of the basis the Pfaffian is multiplied by $\det B$, and the determinant by its square. So it is enough to compare them for one matrix. [Whoever keeps the form keeps the volume](/read/dev.lin.skew.keep.thin-tube).
- For odd size the Pfaffians of the smaller matrices, with alternating signs, are a solution of $Ax=0$.
:::

## Problems

::problem x.lin.skew.tournament

:::write recursion proof | A band of ones
Let $T_{m}$ be the alternating matrix with $m$ rows that has $1$ in the places $(i,i+1)$, a number $x$ in the places $(i,i+3)$, and $0$ at all other places above the diagonal.

1. For $x=0$ and even $m$ find $\operatorname{Pf}T_m$ without calculating.
2. Calculate $\operatorname{Pf}T_4$ and $\operatorname{Pf}T_6$ for any $x$.
3. For which real $x$ is $T_6$ not invertible?
+++ hint
Draw the points in a row, and draw only the arcs whose number is not $0$.
+++
1. The point $1$ has only the partner $2$. Then $3$ has only the partner $4$, and so on. There is one pairing, without a crossing. So $\operatorname{Pf}T_m=1$.

2. For four points: $12\,|\,34$ gives $1$, and $14\,|\,23$ gives $x$, without a crossing. The pairing $13\,|\,24$ is not allowed. So $\operatorname{Pf}T_4=1+x$.

For six points $1$ has the partner $2$ or $4$. With $12$ the rest is $T_4$ and gives $1+x$. With $14$ the points $2,3,5,6$ are left. $23\,|\,56$ has no crossing and gives $x$. $25\,|\,36$ gives $x^3$, and here each two of the three arcs cross, so the sign is $-1$. $2$ and $6$ have no arc. So $\operatorname{Pf}T_6=1+2x-x^3$.

3. $x^3-2x-1=(x+1)(x^2-x-1)$. So for $x=-1$ and $x=\frac{1\pm\sqrt5}2$.
:::
