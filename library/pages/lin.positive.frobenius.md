---
id: lin.positive.frobenius
status: draft
reading:
  - id: dev.lin.positive.zeros.three-year-beetles
    says: Beetles that come back every three years, and the trick that gives the kept direction.
  - id: dev.lin.positive.bounds.ten-numbers
    says: What the kept row means, and what it proves.
says: |-
  *A matrix without negative entries in which every place can be reached from every other keeps exactly one direction with positive coordinates.* No other eigenvalue is larger in absolute value than its eigenvalue $\rho$, but others can be as large.
needs: 'Perron''s theorem for matrices with positive entries, and how a matrix with zeros is drawn with arrows.'
techniques:
  - name: Look for a better matrix that commutes
    says: 'If $B$ commutes with $A$ and keeps only one direction for some eigenvalue, then $A$ keeps this direction, too.'
  - name: Fill the zeros with a little and let it vanish
    says: 'Add $\varepsilon$ to all entries, use the theorem for positive entries, and choose a convergent sequence of kept directions.'
neighbours:
  same:
    items:
      - atom: lin.positive.irreducible
        name: Every place from every place
        says: 'What the condition says, in terms of the arrows and of the powers.'
  stronger:
    items:
      - atom: lin.positive.primitive
        name: Without a clock
        says: 'If the lengths of all round trips have the greatest common divisor $1$, $\rho$ is larger than all other absolute values.'
  weaker:
    items:
      - atom: lin.positive.perron
        name: Only positive entries
        says: 'Then there is one arrow from every place to every place.'
  elsewhere:
    items:
      - atom: comb.spectra.walks
        name: Walks in a graph
        how: the powers count
        says: 'If the entries are $0$ and $1$, the powers count walks. So $\rho$ is the growth of their number.'
      - atom: lin.positive.stationary
        name: Chains of chance
        how: with the sum one in each row
        says: 'The kept row is the distribution that does not change.'
  confused:
    items:
      - atom: lin.positive.false-convergence
        name: Does everything settle?
        says: 'No. There is one direction that stays as it is, but other beginnings may go round for ever.'
  next:
    items:
      - atom: lin.positive.monotone
        name: A larger entry
        says: 'In an irreducible matrix every raised entry raises $\rho$.'
---

## What holds for which matrix?

There are four conditions, each weaker than the one before. In this table the first step costs nothing. The other two do.

| | all entries positive | some power positive | irreducible | no negative entry |
|---|---|---|---|---|
| a kept direction without negative coordinates | yes | yes | yes | yes |
| with only positive coordinates | yes | yes | yes | need not exist |
| only one such direction | yes | yes | yes | there can be several |
| $\rho$ larger than all other absolute values | yes | yes | not always | not always |
| the beginning is forgotten | yes | yes | not always | not always |

The last column is the general one. Let us prove what remains there.

:::claim any | Without any condition on the arrows
Let $A$ be a square matrix without negative entries. There are a number $r \ge 0$ and a column $v \ne 0$ with $v \ge 0$ and $Av = rv$, and every complex eigenvalue satisfies $|\lambda| \le r$.
+++
For $\varepsilon > 0$ let $A_\varepsilon$ be the matrix with the entries $a_{ij} + \varepsilon$. They are positive. Let $r_\varepsilon$ be its Perron number, $v_\varepsilon$ the kept column with the sum $1$ of its coordinates, and $u_\varepsilon$ a positive kept row.

If $\varepsilon$ becomes smaller, [so does $r_\varepsilon$](/atom/lin.positive.monotone). So it has a limit $r \ge 0$ for $\varepsilon \to 0$. The columns $v_\varepsilon$ lie in a compact set, so for a sequence of $\varepsilon$ they tend to a column $v \ge 0$ with the sum $1$. From $A_\varepsilon v_\varepsilon = r_\varepsilon v_\varepsilon$ we get $Av = rv$.

Now let $Az = \lambda z$ with $z \ne 0$. Then $|\lambda||z| \le A|z| \le A_\varepsilon|z|$ in every coordinate. Multiply by $u_\varepsilon$: $|\lambda|\,u_\varepsilon|z| \le r_\varepsilon\,u_\varepsilon|z|$. So $|\lambda| \le r_\varepsilon$ for all $\varepsilon$, and $|\lambda| \le r$.
:::

::drills which

## The matrix behind a clock

:::note
![blocks-of-a-clock]
*A matrix with the period 3*, with the places sorted by their hour. Only the dark blocks have entries different from 0. Its third power has three blocks on the diagonal.
:::

Let $A$ be irreducible with the period $h$. Sort the places by their hour: $C_0, C_1, \ldots, C_{h-1}$. All arrows lead from one class to the next one, and from the last to the first. So with this order the matrix has one block of entries in each row of blocks, like a ring.

:::claim classes | Each hour lives for itself
The matrix $A^h$ keeps each class apart. On each of them it is primitive, with the Perron number $\rho^h$. If $u$ and $v$ are the kept row and column of $A$, then the part $\sum_{i \in C_l}u_iv_i$ is the same for all $h$ classes.
+++
Each path with $h$ arrows leads back into the same class. Let $i$ and $j$ be in one class. The lengths of the round trips from $j$ to $j$ have the greatest common divisor $h$, so all large multiples of $h$ are such lengths: divide them by $h$, and use [the second step here](/atom/prob.chains.aperiodic.proof). A path from $j$ to $i$ has a length that is a multiple of $h$. So for all large $k$ there is a path from $j$ to $i$ with $hk$ arrows. As there are finitely many pairs, some power of $A^h$ has only positive entries on the class.

The part of $v$ on the class is positive, and $A^hv = \rho^hv$. So the Perron number there is $\rho^h$.

Let $s_l = \sum_{i \in C_l}u_iv_i$. The sum of $u_ia_{ij}v_j$ over all $i \in C_{l+1}$ and $j \in C_l$ can be calculated in two ways. Sum over $j$ first: the arrows into $C_{l+1}$ all come from $C_l$, so one gets $\sum_iu_i\,\rho v_i = \rho s_{l+1}$. Sum over $i$ first: the arrows out of $C_l$ all lead to $C_{l+1}$, so one gets $\rho s_l$. So $s_{l+1} = s_l$.
:::

For [the beetles](/atom/lin.positive.eg-beetles) $u = (1, 2, 6)$ and $v = (6, 3, 1)$, and the three products are all $6$. *In the even population each age carries the same part of the value.*

So a matrix with a clock is not much worse than a primitive one. If one looks only at every $h$-th step, each class forgets its beginning. What is kept for ever is how the value of the beginning was spread over the $h$ classes.

::drills blocks

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write source proof | A source and a follower
Let $A = \begin{pmatrix}B & 0\\ C & D\end{pmatrix}$ without negative entries, with irreducible square blocks $B$ and $D$ and with $C \ne 0$. So the first part feeds the second one, and there is no way back. Show that $A$ keeps a direction with only positive coordinates exactly if $\rho(B) > \rho(D)$.
+++ hint
Write the column as $x$ above $y$. For one direction multiply the second row by the kept row of $D$. For the other one solve for $y$.
+++
Let $x$ and $y$ be positive with $Bx = rx$ and $Cx + Dy = ry$. By the first equation $r = \rho(B)$. Let $w$ be a positive row with $wD = \rho(D)w$. The second equation gives $wCx = (r - \rho(D))\,wy$. As $C \ne 0$ has no negative entry and $w, x$ are positive, the left side is positive. So $r > \rho(D)$.

Conversely let $r = \rho(B) > \rho(D)$ and $Bx = rx$ with $x$ positive. We need $\bigl(I - \frac1rD\bigr)y = \frac1rCx$. The matrix $\frac1rD$ has a Perron number less than $1$. So [the solution is $y = \sum_k\bigl(\frac1rD\bigr)^k\frac1rCx$](/atom/lin.positive.productive). Some coordinate of $Cx$ is positive, and as $D$ is irreducible, every place can be reached from it. So all coordinates of $y$ are positive.

*If the follower grows faster by itself than the source, the share of the source tends to $0$.*
:::

:::write symmetry proof | Places that look alike
Let $A$ be irreducible, and let $\pi$ be a permutation of the places with $a_{\pi(i)\pi(j)} = a_{ij}$ for all $i$ and $j$. Show that $v_{\pi(i)} = v_i$ for the kept positive column. What does this give for a ring of $n$ places, in which each one gets the weight $a$ from its left neighbour and $b$ from its right neighbour?
+++ hint
Show that $w_i = v_{\pi(i)}$ is also a kept column.
+++
Let $w_i = v_{\pi(i)}$. Then
$$\begin{aligned}\sum_ja_{ij}w_j &= \sum_ja_{\pi(i)\pi(j)}v_{\pi(j)}\\ &= \rho\,v_{\pi(i)} = \rho w_i ,\end{aligned}$$
because $\pi(j)$ runs through all places. So $w$ is a positive kept column, and $w = cv$ with $c > 0$. Both have the same sum of coordinates, so $c = 1$.

In the ring one can turn all places by one. So $v$ has equal coordinates, and $\rho = a + b$. *What looks alike has the same share. Here the theorem on uniqueness replaces a calculation.*
:::

:::write degrees proof | A connected graph
Let $A$ be the matrix of a connected graph with at least two points: $a_{ij} = 1$ if there is a line between $i$ and $j$, and $0$ otherwise.

(a) Show that the period is $1$ or $2$, and that it is $2$ exactly if the points can be coloured with two colours such that neighbours have different colours.

(b) Conclude that $-\rho$ is an eigenvalue exactly for these graphs.
+++ hint
What is the shortest round trip in a graph?
+++
(a) From a point one can go to a neighbour and back. This is a round trip of the length $2$, so the period divides $2$. If it is $2$, sort the points by their hour. Every line leads from one hour to the other one, so the hours are two colours as wished. Conversely, with two such colours each step changes the colour. So every round trip has an even length, and the period is $2$.

(b) The eigenvalues with the absolute value $\rho$ are $\rho\zeta$ with $\zeta^h = 1$. For $h = 1$ this is only $\rho$, and for $h = 2$ these are $\rho$ and $-\rho$.
:::
