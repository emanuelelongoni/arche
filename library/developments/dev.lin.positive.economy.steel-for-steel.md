---
id: dev.lin.positive.economy.steel-for-steel
title: When can an economy feed itself?
status: draft
commission: the reading "when-economy-feeds-itself" of the inquiry "positive-matrices" in docs/proposals/levels (issue 3234)
mathematics: dev.lin.positive.economy.steel-for-steel/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.lin.positive.bounds.ten-numbers]
---

To make a tonne of steel one needs coal for the furnace, and a little steel for repairs. To mine a tonne of coal one needs steel for the mine, and some coal for its engines. In our small economy the numbers are these.

| | for $1$ t of steel | for $1$ t of coal |
|---|---|---|
| steel | $0.1$ t | $0.2$ t |
| coal | $0.6$ t | $0.2$ t |

[Each good feeds itself and the other one][^goods].

[^goods]: ![goods]
  An arrow says what a good uses up and of what. From steel to coal: 0.2 t of steel for a tonne of coal. These arrows follow the goods. In [the reading on zeros](/read/dev.lin.positive.zeros.three-year-beetles) the arrows of a matrix point the other way, from the column to the row.

Now somebody wants one tonne of steel more. For this tonne one needs steel and coal. For this coal one needs steel again, and coal, and so on.

*How much steel and coal must be made altogether? And can it happen that the chain never ends?*

:::write guess line | Write your guess
Somebody says: "A good eats itself up if the numbers in its column have a sum of more than one." Do you agree?
:::

## Counting in rounds

Let $A$ be the matrix of the table, and $d$ the demand, here $d = (1, 0)$: one tonne of steel and no coal. Making $d$ uses up $Ad$. Making this uses up $A^2d$, and so on.

:::pause
Calculate the first three rounds $Ad$, $A^2d$ and $A^3d$. What do you expect of the sum?
+++
$Ad = (0.1, 0.6)$, $A^2d = (0.13, 0.18)$, $A^3d = (0.049, 0.114)$. If one round is $(s, c)$, steel and coal of the next one have the sum $0.7s + 0.4c$, and this is at most $0.7\,(s + c)$. So the totals shrink at least as fast as a geometric series, and the sum of all rounds is finite. So far it is $(1.279, 0.894)$.
:::

There is a second way, without an endless chain. Let $x$ be what is made altogether. A part $Ax$ of it is used up on the way, and the rest must be the demand:
$$x = Ax + d, \qquad\text{so}\qquad (I - A)\,x = d .$$

For our numbers $I - A = \begin{pmatrix}0.9 & -0.2\\ -0.6 & 0.8\end{pmatrix}$ has the determinant $0.6$, and
$$(I - A)^{-1} = \frac1{0.6}\begin{pmatrix}0.8 & 0.2\\ 0.6 & 0.9\end{pmatrix} = \begin{pmatrix}\frac43 & \frac13\\[6pt] 1 & \frac32\end{pmatrix} .$$

So the answer to the first question is the first column: *$\frac43$ tonnes of steel and $1$ tonne of coal must be made, so that one tonne of steel is left.*

:::pause
Why do both ways give the same? Multiply $(I - A)$ by $d + Ad + \cdots + A^kd$.
+++
Almost everything cancels, and $d - A^{k+1}d$ is left. Here the rounds tend to $0$, as we saw. Multiply by $(I - A)^{-1}$: the sum $d + Ad + \cdots + A^kd = (I - A)^{-1}(d - A^{k+1}d)$ tends to $(I - A)^{-1}d$. *The series is the solution, counted in rounds.*
:::

::live lin-positive/own-economy

This way of describing an economy is due to Wassily Leontief, who set up such tables for the United States in the 1930s. The number $a_{ij}$ says how much of the good $i$ one unit of the good $j$ uses up.

::drills rounds

## One plan is enough

It may go wrong. If one tonne of coal needed one and a half tonnes of steel, [the rounds would grow without end, though not in every single step][^grow]. How can one tell whether an economy can meet a demand, and not only this one, but *every* demand?

[^grow]: Let $B = \begin{pmatrix}0.1 & 1.5\\ 0.6 & 0.2\end{pmatrix}$ be the new table. Then $(0.6, 1)\,B = 1.1 \cdot (0.6, 1)$. So $0.6$ times the steel plus the coal of the round $k$ is exactly $0.6 \cdot 1.1^k$, and steel and coal together are at least this much. But in the first step the total goes from $1$ to $0.7$.

Suppose that the planners show one single plan $x \ge 0$ in which *something is left of every good*: $Ax < x$ in every coordinate. In our economy [$x = (1, 1)$ is such a plan][^plans], because $Ax = (0.3, 0.8)$.

[^plans]: ![plans]
  The plans that leave something of both goods lie between two lines. Below the lower one coal is missing, to the left of the steep one steel.

:::pause
Let $x \ge 0$ and $Ax < x$ in every coordinate. Show that there is a number $\theta < 1$ with $Ax \le \theta x$. What follows for $A^kx$, and for the rounds of any other demand $d$?
+++
We have $x_i > (Ax)_i \ge 0$, so all $x_i$ are positive. Take the greatest of the finitely many numbers $\frac{(Ax)_i}{x_i}$. They are all less than $1$. As [matrices without negative entries keep inequalities](/read/dev.lin.positive.bounds.ten-numbers), $A^kx \le \theta^kx$. For the demand $d$ there is a number $C$ with $d \le Cx$, so $A^kd \le C\theta^kx$. *So the rounds of every demand die out, at least as fast as a geometric series.*
:::

:::atom lin.positive.productive | When every demand can be met
Let $n \ge 1$ and let $A$ be a real $n \times n$ matrix without negative entries. The following are equivalent.

- There is one plan $x \ge 0$ that leaves something of every good: $x - Ax$ has positive entries.
- For every demand $d \ge 0$ there is a plan $x \ge 0$ with $x - Ax = d$.
- The entries of $A^k$ tend to $0$.
- Every eigenvalue of $A$ satisfies $|\lambda| < 1$.

Then $x = d + Ad + A^2d + \cdots$ is the only plan for the demand $d$.
:::

So *one single demand that asks for something of every good decides for all others.* An economy that can leave a crumb of every good can deliver any amount of anything, if it makes enough.

And there can be no negative number in the answer. This is worth a second look. The matrix $I - A$ can have negative entries, as it does for steel and coal, and in general the solution of $(I - A)x = d$ could have some, too. But the series $d + Ad + \cdots$ consists of numbers that are not negative.

If $A$ is irreducible, the last condition says that the Perron number is less than $1$. For steel and coal the eigenvalues are $0.5$ and $-0.2$, so $\rho = \frac12$. *In the long run each round needs about half as much as the one before.*

::drills plan

## Tonnes and sacks

Now to the guess. In our table the column of steel has the sum $0.7$, and the column of coal $0.4$. Let us count the coal in sacks of $100$ kilograms. The economy is the same, but the table is now this one:

| | for $1$ t of steel | for $1$ sack of coal |
|---|---|---|
| steel | $0.1$ t | $0.02$ t |
| coal | $6$ sacks | $0.2$ sacks |

:::pause
Now the column of steel has the sum $6.1$. Has the economy become impossible?
+++
Of course not. The sum adds tonnes of steel to sacks of coal, and *by itself it does not decide the question*. The two entries outside of the diagonal depend on the units. (An entry $0$ stays $0$ in all units.)
:::

If the good $i$ is measured in new units, the matrix $A$ becomes $DAD^{-1}$ with a diagonal matrix $D$. [Its eigenvalues are the same.](/read/dev.lin.invariant.field.quarter-turn) So the growth number does not depend on the units. The sum of a column does, exactly if the column has a positive entry outside of the diagonal.

Still, the sums can prove something. Count every good by its value in money. *If the prices are $p_1, \ldots, p_n$, the good $j$ uses up goods with the value $(pA)_j$ for one unit, and one unit is sold for $p_j$.* If $pA < p$ for some positive prices, every good is worth more than what it uses up. This is the plan of the theorem for the transposed matrix, and the eigenvalues of the transposed matrix are the same. So then every demand can be met. For $p = (1, \ldots, 1)$ the condition says that *all* sums of the columns are less than one. If this is so in any units, every demand can be met.

:::pause
What does this say, in words?
+++
*There is a plan that leaves something of every good exactly if there are prices at which every good brings a gain.* Engineers and merchants come to the same result.
:::

::drills units

## What does a tonne cost?

Suppose that nothing is paid but work: $w_j$ hours for one unit of the good $j$, besides the goods that it uses up. A fair price in hours should pay for the goods and for the work:
$$p = pA + w .$$

This is the same equation as before, for rows. If the economy can meet every demand, the series converges, and $p = w(I - A)^{-1} = w + wA + wA^2 + \cdots$: the work for the good, the work for what it uses up, and so on.

:::pause
Let a tonne of steel and a tonne of coal each need one hour, $w = (1, 1)$. Find the prices. Then calculate the work for the demand of one tonne of steel in another way.
+++
$p = (1, 1)\begin{pmatrix}\frac43 & \frac13\\[6pt] 1 & \frac32\end{pmatrix} = \left(\frac73, \frac{11}6\right)$. So a tonne of steel costs $\frac73$ hours. On the other hand, for one tonne of steel one makes $\frac43$ t of steel and $1$ t of coal, with one hour for each, and this is again $\frac73$ hours.
:::

This is no accident: $pd = p(x - Ax) = (p - pA)x = wx$. *What the buyer pays for the demand is the work of the whole plan.* One can sum up along the chain backwards, from good to good, or multiply prices by the demand.

:::write whole-proof proof | From one plan to all
Let $A$ be a square matrix with at least one row and without negative entries, and let $x \ge 0$ be a column such that $x - Ax$ has only positive entries. Prove without looking back that for every $d \ge 0$ the series $d + Ad + A^2d + \cdots$ converges, and that its sum $s$ satisfies $s \ge 0$ and $s - As = d$.
+++ hint
First show that all $x_i$ are positive.
+++
We have $x_i > (Ax)_i \ge 0$, so all $x_i$ are positive. Let $\theta$ be the greatest of the numbers $\frac{(Ax)_i}{x_i}$. Then $0 \le \theta < 1$ and $Ax \le \theta x$. As $A$ has no negative entry, $A^{k+1}x = A(A^kx) \le \theta^kAx \le \theta^{k+1}x$, step by step.

Let $C$ be a number with $d \le Cx$. Then $0 \le A^kd \le C\,A^kx \le C\theta^kx$. So in each coordinate the series has terms that are not negative and at most those of a convergent geometric series. It converges, and $s \ge 0$.

Finally $As = Ad + A^2d + \cdots = s - d$.
:::

:::recall guess
The sentence is wrong. If a good uses up any other good, the sum of its column depends on the units, and one can make it as large as one likes. But a grain of truth is in it. An economy can meet every demand exactly if there are *some* units, for example the prices of the goods, in which every sum of a column is less than one. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If an economy can meet every demand, the rounds of needs of each good are at most the terms of a geometric series with a ratio below $1$. So the endless chain has a finite sum, and one equation gives it.
- One plan that leaves something of everything proves that all demands can be met.
- Ask of every number how it changes with the units, and compare with $1$ only what does not change.
- What is a quantity for the column is a price for the row.
:::

The same series is met by [readers who leave a page again and again](/read/dev.lin.positive.links.thousand-pages): there the links, together with the chance to go on, take the place of $A$.

## Problems

:::write two-goods proof | Two goods
Let $A = \begin{pmatrix}a & b\\ c & e\end{pmatrix}$ have no negative entry. Show that every demand can be met exactly if
$$a < 1, \quad e < 1 \quad\text{and}\quad bc < (1 - a)(1 - e) .$$
What does the last condition say about steel and coal?
+++ hint
For one direction look for a plan $(1, t)$ that leaves something of both goods.
+++
A plan leaves something of both goods if $x_1 > ax_1 + bx_2$ and $x_2 > cx_1 + ex_2$. So $(1 - a)x_1 > bx_2 \ge 0$ and $(1 - e)x_2 > cx_1 \ge 0$. As $x_1$ and $x_2$ are positive, $a < 1$ and $e < 1$. Multiply the two inequalities: $(1 - a)(1 - e)x_1x_2 > bc\,x_1x_2$.

Now let the three conditions hold. We need a number $t = \frac{x_2}{x_1} > 0$ with $\frac c{1 - e} < t$ and $bt < 1 - a$. If $b = 0$, every large $t$ will do. If $b > 0$, there is a $t$ between $\frac c{1 - e}$ and $\frac{1 - a}b$, because $bc < (1 - a)(1 - e)$.

For one tonne of steel that is left after steel has served itself, one needs $\frac c{1 - a}$ tonnes of coal. For each tonne of coal that is left after coal has served itself, one needs $\frac b{1 - e}$ tonnes of steel. *The condition says that one tonne of steel needs less than one tonne of steel over the round through coal:* $\frac{bc}{(1 - a)(1 - e)} < 1$. In our economy this number is $\frac{0.12}{0.72} = \frac16$.
:::

:::write growth proof | How fast can an economy grow?
Now let the goods of one year be the means for the next one. If $x_k$ is what is made in the year $k$, the plan for the next year must satisfy $Ax_{k+1} \le x_k$. Let $A$ be irreducible with the Perron number $\rho$.

(a) Show that there is a plan in which everything grows by the factor $\frac1\rho$ each year.

(b) Let $g$ be a number and $x_0$ a positive column such that $x_k = g^kx_0$ is possible for all $k$. Show that $g \le \frac1\rho$.

(c) How fast can the economy of steel and coal grow?
+++ hint
In (b) read the condition as a statement on the ratios of $Ax_0$ to $x_0$.
+++
(a) Let $Av = \rho v$ with positive $v$, and $x_k = \rho^{-k}v$. Then $Ax_{k+1} = \rho^{-k-1}\rho v = x_k$.

(b) The condition is $g\,Ax_0 \le x_0$. If $g > 0$, all ratios $\frac{(Ax_0)_i}{(x_0)_i}$ are at most $\frac1g$. So $\rho \le \frac1g$. If $g \le 0$, there is nothing to show.

(c) Here $\rho = \frac12$, so it can double every year. From $Av = \frac12v$ we get $0.1v_1 + 0.2v_2 = 0.5v_1$, so $v_2 = 2v_1$. And no other mixture doubles: $2Ax_0 \le x_0$ says $0.2x_1 + 0.4x_2 \le x_1$ and $1.2x_1 + 0.4x_2 \le x_2$ for $x_0 = (x_1, x_2)$. So $x_2 \le 2x_1$ and $x_2 \ge 2x_1$. *For this growth twice as much coal as steel must be made.*
:::

:::write more-of-everything proof | More of everything
Let $A$ be irreducible with $\rho(A) < 1$. Show that a larger demand for a single good makes it necessary to produce more of *every* good.
+++ hint
In which powers of $A$ is the entry in row $i$ and column $j$ positive?
+++
Let the demand for the good $j$ rise by $\varepsilon > 0$. The plan is $x = (I + A + A^2 + \cdots)d$. So $x_i$ rises by $\varepsilon$ times the entry of $I + A + A^2 + \cdots$ in row $i$ and column $j$. As $A$ is irreducible, there is a path from $j$ to $i$, with [an arrow from $l$ to $m$ whenever $a_{ml} > 0$](/read/dev.lin.positive.zeros.three-year-beetles). If $k$ is its length, the entry of $A^k$ is positive, and no other term is negative. So $x_i$ rises.
:::
