---
id: dev.lin.det.permanent.all-signs-plus
title: What if all the signs are plus?
status: draft
commission: the reading "what-if-all-signs-plus" of the inquiry "determinant" in docs/proposals/levels (issue 1297)
checks: dev.lin.det.permanent.all-signs-plus/checks/
mathematics: dev.lin.det.permanent.all-signs-plus/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Ada, Ben and Cleo share three tasks. Each of them shall do one. Ada can do the first two, Ben can do all three, and Cleo the last two. Here is a table, with $1$ for "can do it":

| | first | second | third |
|---|---|---|---|
| Ada | 1 | 1 | 0 |
| Ben | 1 | 1 | 1 |
| Cleo | 0 | 1 | 1 |

:::write guess line
In how many ways can the tasks be given out? And how could one calculate this number from the table, if the table were much larger?
:::

## A sum without signs

To give out the tasks is to choose, for each task $j$, a person $\sigma(j)$, each person once. So $\sigma$ is a permutation. It is allowed if the entry in row $\sigma(j)$ and column $j$ is $1$ for each $j$, that is, if the *product* of these entries is $1$. For all other permutations the product is $0$.

So the number of ways is the sum of these products over all permutations. This is [the formula for the determinant][^formula], but without the signs.

[^formula]: $\det A = \sum_\sigma \operatorname{sgn}(\sigma)\, a_{\sigma(1)1} \cdots a_{\sigma(n)n}$, from [Why are all volumes multiples of one?](/read/dev.lin.det.unique.twenty-seven-terms)

:::pause
Calculate the sum for the table. And what is the determinant of the table?
+++
Three products are $1$. Ada, Ben and Cleo can take the tasks $1, 2, 3$, or $2, 1, 3$, or $1, 3, 2$. So there are [three ways][^graph]. In the determinant the last two have the sign $-1$, so it is $1 - 1 - 1 = -1$.
:::

[^graph]: ![graph]
  The three persons, the three tasks, and a line wherever a person can do a task. Strong lines: one way to give out the tasks.

The sum has a name. One can also allow entries larger than $1$, if there are several ways to join the same two things.

:::atom lin.exterior.permanent | The permanent counts pairings
The *permanent* of an $n$ by $n$ matrix $A$ over a commutative ring is

$$\operatorname{per} A = \sum_\sigma a_{\sigma(1)1}\, a_{\sigma(2)2} \cdots a_{\sigma(n)n} .$$

Let $r_1, \dots, r_n$ and $c_1, \dots, c_n$ be points, and let $a_{ij}$ be the number of lines between $r_i$ and $c_j$. A *perfect matching* is a set of these lines such that each of the $2n$ points is on exactly one of them. The number of perfect matchings is $\operatorname{per} A$.
:::

Such a drawing, with two kinds of points and with lines only between points of different kinds, is called a *bipartite graph*. The proof for the table works here too: when $\sigma$ is chosen, there are $a_{\sigma(j)j}$ lines to choose from for each $j$.

::live lin-det/own-table show=count

::drills count

## What the signs were good for

The permanent is simpler to define than the determinant. Why did we not begin with it?

:::pause
The determinant is linear in each column, it changes its sign when two columns are exchanged, and it is $0$ if two columns are equal. What is true for the permanent?
+++
It is linear in each column, since each product contains exactly one entry of the column. If two columns are exchanged, it does not change at all: the same products are added in another order. And if two columns are equal, it need not be $0$: the matrix of integers with four entries $1$ has the permanent $1 + 1 = 2$.
:::

The permanent treats all permutations alike. But it has lost the zeros. So [a slide, which adds a multiple of one column to another, can change it][^slide], and more is lost.

[^slide]: Take matrices of integers. Add the first column of $\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ to the second. The permanent stays $1$. Add it to the second column of $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, and the permanent grows from $1$ to $3$.

:::atom lin.exterior.false-permanent-product | Is the permanent of a product the product of the permanents?
For all $n$ by $n$ matrices $A$ and $B$ over a commutative ring, $\operatorname{per}(AB) = \operatorname{per} A \cdot \operatorname{per} B$.
:::

:::pause
This is false. Find an example of size $2$. And where does the proof for determinants break?
+++
Let $A = B$ be the matrix of integers with four entries $1$. Then $\operatorname{per} A \cdot \operatorname{per} B = 2 \cdot 2 = 4$. But all entries of $AB$ are $2$, and $\operatorname{per}(AB) = 4 + 4 = 8$.

The columns of $AB$ are combinations of the columns of $A$. If one multiplies out, there are terms that use the same column of $A$ twice. In the determinant they are $0$. Here they stay.
:::

The permanent does not belong to a linear map either, since in another basis the matrix can have another permanent. Over the real numbers, for example, $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ becomes $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in the basis $(1, 1), (1, -1)$. The permanents are $-1$ and $1$. So the permanent belongs to the table, with its rows and columns.

There is one bridge between the two sums. Each product stands in both, with the sign $+$ or $-$ in the determinant. For integers this changes nothing in the question whether a number is even or odd. So

*for a square matrix of integers the permanent and the determinant are both even or both odd.*

For the table [they are $3$ and $-1$][^elsewhere].

[^elsewhere]: Now put $0$ on the diagonal and $1$ everywhere else. The permanent counts the ways in which [nobody gets their own hat](/read/dev.comb.tally.exactly.what-overlaps). The determinant is $n - 1$ or $1 - n$. So for an even number of people the number of these ways is odd.

::live lin-det/own-table show=signs

## Easy and hard

A determinant of size $20$ needs [less than three thousand multiplications and divisions](/read/dev.lin.det.clever.seventy-seven-years), because slides change nothing. For the permanent this way is closed.

And nobody has found another one that is comparable. All known methods that give the exact permanent of every table of zeros and ones need a number of steps that [grows faster than every power of $n$][^valiant]. So we have two sums with the same products. One of them can be calculated in a moment even for size $1000$. For the other no method is known that finds it exactly for every table of zeros and ones, and whose number of steps stays below some fixed power of $n$. Many believe that there is none.

[^valiant]: [Valiant showed in 1979](https://doi.org/10.1016/0304-3975%2879%2990044-6) that a fast method for these permanents would give a fast method for every problem in a large family of counting problems, and many of these are thought to be hard. That it is impossible has not been proved.

But whether there is *any* perfect matching at all can be decided fast, by a method that we do not show here. Only for counting them no fast method is known.

::drills lost

## Signs put in by hand

Sometimes one can be clever. If a determinant has the wrong signs for counting, perhaps one can change the entries, so that all products, taken with their signs, become equal again. Then the determinant counts, up to one common factor.

Here is a famous case. How many ways are there to cover a board with dominoes, each of which covers two neighbouring squares? Such a covering is called a *tiling*. A board with two rows and three columns has [three tilings][^three].

[^three]: ![tilings]
  The three tilings. The shaded squares are the black ones of the text.

Colour the squares black and white like a chessboard. Each domino covers one black and one white square. So a tiling is a perfect matching between the black squares and the white ones. If there are as many black squares as white ones, the number of tilings is a permanent. If not, there is no tiling.

If two dominoes lie side by side and cover a block of two by two squares, one can turn them: two lying ones, each in a row, become two upright ones, each in a column. This is a *flip*. It exchanges the partners of two black squares. So in the determinant the sign of the product changes.

:::pause
Put $1$ into the matrix for two neighbours in a row, and another number $x$ for two neighbours in a column. How must one choose $x$, so that a flip changes nothing in the determinant?
+++
Before the flip the two lying dominoes give the factor $1 \cdot 1$, and after it the two upright ones give $x \cdot x$. The sign of the permutation changes too. So one needs $x^2 = -1$. Take $x = i$. (One could also take $-i$.)
:::

It remains to ask whether one gets from each tiling to each other one by flips. Thurston proved this for [regions without holes][^holes]. We use it here without a proof.

[^holes]: A *region* is a set of finitely many squares of the grid, where one can go from each square to each other one over common sides. It has no holes if one can go from each of the other squares to a far-away place, over common sides, without stepping on the region.

:::atom comb.tilings.determinant | A determinant that counts tilings
Let $R$ be a region without holes with $k$ black and $k$ white squares, numbered in some way. Let $K$ be the $k$ by $k$ matrix with the entry $1$ in the place $(b, w)$ if the black square $b$ and the white square $w$ are neighbours in a row, $i$ if they are neighbours in a column, and $0$ otherwise. Then the number of tilings of $R$ is $|\det K|$.
:::

For all products that are not $0$, each taken with its sign, are equal, as the flips show. And each has the absolute value $1$.

:::pause
Write down $K$ for the board with two rows and three columns, and calculate $\det K$.
+++
Let the upper left square be black. Take the black squares in the order upper left, upper right, lower middle, and the white ones in the order upper middle, lower left, lower right. Then

$$K = \begin{pmatrix} 1 & i & 0 \\ 1 & 0 & i \\ i & 1 & 1 \end{pmatrix} ,$$

and $\det K = 1 \cdot (0 - i) - i\,(1 - i^2) = -i - 2i = -3i$. So there are three tilings.
:::

For the whole chessboard $K$ has size $32$. The sum has $32!$ terms, a number with $36$ digits. But the determinant can be calculated with slides, and it says that there are exactly $12\,988\,816$ tilings.

::live lin-det/board

*A determinant is easy to calculate, because slides do not change it. If one can choose the entries so that all its terms other than $0$ are equal, one can use this to count something.*

::drills domino

:::write whole-proof proof | With signs and without
(a) Let $n$ persons and $n$ tasks be given, and a table $A$ with $1$ if a person can do a task, and $0$ if not. Prove that the tasks can be given out in $\operatorname{per} A$ ways, one to each person.

(b) Prove that $\operatorname{per} A$ and $\det A$ are both even or both odd.

(c) There are two tasks that can be done by exactly the same persons. Prove that the number of ways is even. Do it in two ways: with (b), and without any matrix.
+++ hint
(c) What is a determinant with two equal columns? And what can one do with the two tasks in each solution?
+++
(a) A way to give out the tasks is a permutation $\sigma$, where $\sigma(j)$ is the person who does the task $j$, such that $a_{\sigma(j)j} = 1$ for all $j$. For such a $\sigma$ the product $a_{\sigma(1)1} \cdots a_{\sigma(n)n}$ is $1$, and for all others it is $0$. So the sum of all these products is the number of ways.

(b) In $\det A$ the same integers are added, some of them with the sign $-1$. An integer and its negative are both even or both odd. So the two sums are both even or both odd.

(c) Two columns of $A$ are equal, so $\det A = 0$. By (b) $\operatorname{per} A$ is even. Without a matrix: in each solution let the two persons who do these two tasks exchange them. Each of the two can also do the task of the other. So this gives another solution, and if one does it again, one is back at the first. So the solutions come in pairs.
:::

:::recall guess
This was your guess about the three tasks:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The permanent is the sum for the determinant without the signs. For a table of zeros and ones it counts the ways to pair two sets along allowed pairs.
- It is linear in each column, but it need not be $0$ for two equal columns. So $\operatorname{per}(AB)$ need not be $\operatorname{per} A \cdot \operatorname{per} B$, and slides can change the permanent.
- For integers, permanent and determinant are both even or both odd.
- No fast method is known that gives the exact permanent of every table of zeros and ones. But for some patterns one can put factors on the entries so that the absolute value of a determinant counts. For domino tilings of a region without holes, $1$ and $i$ do it.
:::

## Problems

:::write two-rows proof | Two rows of any length
Let $T_n$ be the number of tilings of the board with two rows and $n$ columns.

(a) Show that $T_n = T_{n-1} + T_{n-2}$ for $n \ge 3$, and calculate $T_8$.

(b) Let $D_n$ be the determinant of the $n$ by $n$ matrix with $1$ on the diagonal, $i$ directly beside the diagonal on both sides, and $0$ elsewhere. Show that $D_n$ satisfies the same rule, with the same first two values.

(c) Number the black and the white squares by their columns. What is the matrix $K$ of the text? How is $|\det K|$ related to $D_n$?
+++ hint
(a) How is the last column covered? (b) Use the last column of the matrix. (c) In each column there is one black and one white square. Take a factor out of each column of $K$.
+++
(a) The last column is covered by an upright domino, and the rest is a tiling of $n - 1$ columns. Or it is covered by two lying ones, which cover the last two columns, and the rest is a tiling of $n - 2$ columns. With $T_1 = 1$ and $T_2 = 2$ we get $1, 2, 3, 5, 8, 13, 21, 34$. So $T_8 = 34$.

(b) $D_1 = 1$ and $D_2 = 1 - i^2 = 2$. Let $n \ge 3$. The last column has only two entries other than $0$: $1$ in the last row, and $i$ in the row before it. The determinant is linear in this column, so take the two entries one at a time. With the entry $1$, the last row and the last column can be removed, and $D_{n-1}$ is left. With the entry $i$, exchange the last two rows. This gives the sign $-1$ and brings $i$ into the last place of the diagonal. Remove the last row and the last column. In what is left the last row has only the entry $i$, in its last place, and removing it in the same way leaves $D_{n-2}$. So this part gives $-i \cdot i\,D_{n-2} = D_{n-2}$.

(c) The black and the white square of one column are neighbours in this column: $i$ on the diagonal. The black square of a column and the white one of the next column are in the same row: $1$ beside the diagonal, on both sides. Take the factor $i$ out of each of the $n$ columns. This leaves $1$ on the diagonal and $\frac1i = -i$ beside it. Its determinant satisfies the same rule and has the same first two values, since $(-i)^2 = i^2$. So $\det K = i^n D_n$, and $|\det K| = D_n = T_n$, as it must be.
:::

:::write random-signs proof | Signs drawn by lot
Let $A$ be an $n$ by $n$ table of zeros and ones. In front of each $1$ put a sign, $+$ or $-$, by tossing a coin. This gives a matrix $B$, and one can calculate $(\det B)^2$ fast. Show: the average of $(\det B)^2$ over all choices of the signs is exactly $\operatorname{per} A$.

(a) Try it for the table with four entries $1$.

(b) Prove it in general.

(c) A friend says: so permanents are easy after all. Toss the coins a few times and take the average. What do you answer?
+++ hint
(b) $(\det B)^2$ is a sum over pairs of permutations $\sigma, \tau$. If $\sigma \ne \tau$, some entry of $B$ occurs in the product exactly once.
+++
(a) $\det B = \pm1 \pm 1$, with each of the values $2, 0, 0, -2$ for a quarter of the choices. The squares have the average $\frac{4 + 0 + 0 + 4}{4} = 2$, and this is the permanent.

(b) $(\det B)^2$ is the sum of $\operatorname{sgn}(\sigma)\operatorname{sgn}(\tau)\prod_j b_{\sigma(j)j}\, b_{\tau(j)j}$ over all pairs $\sigma, \tau$. Let $\sigma \ne \tau$, and choose $j$ with $\sigma(j) \ne \tau(j)$. Then $b_{\sigma(j)j}$ occurs exactly once in this product. If this entry is $0$, the product is $0$. If not, change its sign: this matches the choices of signs in pairs with opposite products. So the average is $0$. For $\sigma = \tau$ the product is $\prod_j b_{\sigma(j)j}^2 = \prod_j a_{\sigma(j)j}$, for all signs. The sum over $\sigma$ is $\operatorname{per} A$.

(c) The average over *all* choices is right, but there are very many choices. For a few of them the values can be far away from the average. If $A$ consists of $m$ blocks along the diagonal, each with four entries $1$, then $\operatorname{per} A = 2^m$. But $(\det B)^2$ is $4^m$ with the chance $\frac{1}{2^m}$, and $0$ otherwise. For $m = 100$ you would almost certainly toss all your life and see only zeros.
:::
