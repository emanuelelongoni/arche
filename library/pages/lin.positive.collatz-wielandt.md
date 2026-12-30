---
id: lin.positive.collatz-wielandt
status: draft
reading:
  - id: dev.lin.positive.bounds.ten-numbers
    says: Ten numbers that prove something about all years to come.
  - id: dev.lin.positive.pace.four-minutes
    says: The same two bounds for a timetable, with differences in place of ratios.
says: |-
  *Every positive vector encloses the growth of an irreducible matrix:* the least and the greatest ratio of its coordinates after and before one step are bounds for $\rho$. If one bound is reached, the vector is the kept one.
needs: 'The Perron number $\rho$ of an irreducible matrix without negative entries, and its kept positive row and column.'
techniques:
  - name: A guess as a certificate
    says: 'To prove $\rho \le q$, show one positive $x$ with $Ax \le qx$. Nobody has to know how it was found.'
  - name: Weigh with the kept row
    says: 'Multiply an inequality between columns by the positive row $u$. Then $uA$ becomes $\rho u$, and an inequality between numbers is left.'
neighbours:
  same:
    items:
      - atom: lin.positive.frobenius
        name: The kept row and column
        says: 'The proof uses the row, and the column makes both bounds equal.'
  stronger:
    items:
      - atom: lin.positive.monotone
        name: One entry is raised
        says: 'The old column is a guess for the new matrix, and the case of equality shows that $\rho$ really grows.'
  weaker:
    items:
      - name: Sums of the rows
        says: 'The guess with equal coordinates gives the least and the greatest sum of a row as bounds.'
  elsewhere:
    items:
      - name: A quotient of two forms
        how: for symmetric matrices
        says: 'For a symmetric matrix each $x \ne 0$ gives a lower bound $\frac{x^{\mathsf T}Ax}{x^{\mathsf T}x}$ for the largest eigenvalue, also with negative coordinates.'
      - atom: lin.positive.productive
        name: One plan for all demands
        how: the bound with q less than one
        says: 'A plan that leaves something of every good proves that the growth number is less than $1$.'
  confused:
    items:
      - atom: lin.positive.gershgorin
        name: Sums of the rows for any matrix
        says: 'Also with negative entries the greatest sum of absolute values in a row bounds all eigenvalues. But there is no lower bound of this kind.'
  next:
    items:
      - atom: lin.positive.log-limit
        name: One guess for infinitely many matrices
        says: 'A good guess shows how $\rho$ behaves if all entries are raised to a high power.'
---

## Graphs with the growth two

:::note
![labels-for-two]
*Numbers on the points of four graphs.* Twice each number is the sum of the numbers at its neighbours.
:::

Let $A$ be the matrix of a connected graph, with $1$ for each line and $0$ elsewhere. What is its growth number $\rho$? One can write a positive number on each point and compare it with the sum of its neighbours.

In a ring write $1$ everywhere. Each point has two neighbours, so $\rho = 2$. For the other graphs of the figure whole numbers do the same. *Whoever has found these numbers has calculated $\rho$ without a polynomial.*

:::claim part | A part grows more slowly
Let $G$ be a connected graph, and $H$ a connected graph that one gets by leaving out points or lines of $G$ (at least one). Then $\rho(H) < \rho(G)$.
+++
Let $x$ be the kept positive column of $G$. Use it as a guess for $H$. The sum over the neighbours of a point in $H$ is at most the sum over its neighbours in $G$. So all ratios are at most $\rho(G)$.

One of them is smaller. If a line between two points of $H$ has been left out, this is so at its ends. If not, a point has been left out, and as $G$ is connected, some point of $H$ had a neighbour outside of $H$. (If $H$ is a single point, its growth is $0$, and $G$ has a line.)

So not all ratios are equal to $\rho(G)$. By the case of equality $\rho(H) < \rho(G)$.
:::

So a path has $\rho < 2$, because it is a proper part of a longer ring. And a connected graph that contains one of the graphs of the figure as a proper part has $\rho > 2$. *One table of numbers decides about infinitely many graphs.*

::drills graphs

## Mixing two certificates

The bounds have another use: one can combine the kept vectors of two matrices to a guess for a third one.

:::claim mean | The matrix of the geometric means
Let $A$ and $B$ have the same size and no negative entries, and let $c_{ij} = \sqrt{a_{ij}b_{ij}}$. If $C = (c_{ij})$ is irreducible, so are $A$ and $B$, and
$$\rho(C) \le \sqrt{\rho(A)\,\rho(B)} .$$
+++
Every arrow of $C$ is one of $A$ and one of $B$, so they are irreducible. Let $Ax = \rho(A)x$ and $By = \rho(B)y$ with positive $x$ and $y$. The guess is $z_i = \sqrt{x_iy_i}$. By the inequality of Cauchy and Schwarz
$$\begin{aligned}(Cz)_i &= \sum_j\sqrt{a_{ij}x_j}\,\sqrt{b_{ij}y_j}\\ &\le \sqrt{\sum_ja_{ij}x_j}\,\sqrt{\sum_jb_{ij}y_j} .\end{aligned}$$
The two sums are $\rho(A)x_i$ and $\rho(B)y_i$, so the right side is $\sqrt{\rho(A)\rho(B)}\;z_i$.
So all ratios of $Cz$ to $z$ are at most $\sqrt{\rho(A)\rho(B)}$.
:::

Take for $B$ the transpose of $A$. It has the same growth. So if one replaces $a_{ij}$ and $a_{ji}$ both by $\sqrt{a_{ij}a_{ji}}$, *the growth does not become larger* (if the new matrix is irreducible). Between partners who exchange unequal amounts there is at least as much growth as between partners who exchange the geometric mean both ways.

::drills mixed

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write below-two proof | Which graphs stay below two?
A connected graph has $\rho < 2$. Show that it is a tree (it contains no ring), that no point has more than three neighbours, and that at most one point has three neighbours.
+++ hint
Find numbers for a star with four rays, and for a path whose two ends both have two further points.
+++
If it contained a ring as a part, or were a ring, it would have $\rho \ge 2$ by the claim. So it is a tree.

A point with four neighbours, together with them, forms a star. Write $2$ in the middle and $1$ at the four ends: $2 \cdot 2 = 1 + 1 + 1 + 1$ and $2 \cdot 1 = 2$. So the star has the growth $2$, and the graph would have $\rho \ge 2$.

Suppose that two points have three neighbours. Join them by the path in the tree, and take for each of them its two neighbours outside of this path. In a tree these four are different from each other and not joined to each other. Write $2$ on all points of the path and $1$ on the four others. At the ends of the path $2 \cdot 2 = 2 + 1 + 1$, inside $2 \cdot 2 = 2 + 2$, and at the four points $2 \cdot 1 = 2$. So this part has the growth $2$, and again $\rho \ge 2$.

*What remains are paths and trees with three arms.* The last two graphs of the figure and one more say how long the arms can be.
:::

:::write arms proof | How long can the arms be?
Let $T(p, q, r)$ be the tree with one point in the middle and three arms with $p$, $q$ and $r$ further points. Find positive numbers that show $\rho = 2$ for $T(2, 2, 2)$, $T(1, 3, 3)$ and $T(1, 2, 5)$. Conclude that $T(1, 2, r)$ has $\rho < 2$ exactly for $r \le 4$, where $r \ge 1$.
+++ hint
Along an arm the numbers fall evenly to the last one. Begin at the ends.
+++
At the end of an arm with the number $a$ the neighbour must have $2a$, the next one $3a$, and so on. So an arm with $p$ points and the end $a$ gives the middle $(p + 1)a$, and the point next to the middle has $pa$. Let $m$ be the number in the middle. The condition there is $2m = \frac p{p + 1}m + \frac q{q + 1}m + \frac r{r + 1}m$, that is
$$\frac1{p + 1} + \frac1{q + 1} + \frac1{r + 1} = 1 .$$
This holds for $\frac13 + \frac13 + \frac13$, $\frac12 + \frac14 + \frac14$ and $\frac12 + \frac13 + \frac16$. With $m = 3$, $4$ and $6$ all numbers are whole.

For $r \le 4$ the tree $T(1, 2, r)$ is a proper part of $T(1, 2, 5)$, so $\rho < 2$. For $r = 5$ it is $2$, and for $r > 5$ larger.
:::

:::write zeros-allowed proof | A guess with zeros
Let $A$ be irreducible, and let $x \ne 0$ be a column with $x_i \ge 0$.

(a) Show that the least of the ratios $\frac{(Ax)_i}{x_i}$ over all $i$ with $x_i > 0$ is at most $\rho$.

(b) Give an example that the greatest of these ratios can be less than $\rho$. So zeros are allowed for lower bounds only.
+++ hint
For (a) use the kept row $u$, and look at $uAx$.
+++
(a) Let $m$ be this least ratio. Then $(Ax)_i \ge mx_i$ for all $i$, because for $x_i = 0$ the right side is $0$. Multiply by $u$: $\rho\,ux = uAx \ge m\,ux$. As $ux > 0$, $\rho \ge m$.

(b) Let $A = \begin{pmatrix}1 & 1\\ 1 & 1\end{pmatrix}$ and $x = (1, 0)$. Then $\rho = 2$. The only ratio is $\frac11 = 1$. *The zero hides that the second coordinate has grown from nothing.*
:::
