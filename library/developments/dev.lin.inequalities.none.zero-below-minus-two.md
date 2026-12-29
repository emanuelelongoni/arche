---
id: dev.lin.inequalities.none.zero-below-minus-two
title: What certifies that there is no solution?
status: draft
commission: the reading "what-certifies-there-none" of the inquiry "inequalities" in docs/proposals/levels (issue 1651)
checks: dev.lin.inequalities.none.zero-below-minus-two/checks/
mathematics: dev.lin.inequalities.none.zero-below-minus-two/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Two real numbers $x_1$ and $x_2$ shall satisfy three conditions:

$$\begin{aligned} x_1 + 2x_2 &\le 4 \\ x_1 &\ge x_2 + 3 \\ x_2 &\ge 1 \end{aligned}$$

Any two of them can be satisfied together. For the first two take $(3, 0)$, for the first and the last $(0, 1)$, for the last two $(4, 1)$. All three together cannot.

If there were a solution, you could show it, and everybody could check it in a moment. But there is none. What can you show to somebody who does not want to search?

:::write guess line | Write your guess
What could a short and convincing reason look like?
:::

## Adding with weights

For a system of equations [the reason is known](/read/dev.lin.systems.obstruction.no-solution): multiply the equations by suitable numbers, add them, and out comes $0 = 1$. One can also add inequalities, if they point in the same direction. Let us write all three with $\le$.

$$\begin{aligned} x_1 + 2x_2 &\le 4 \\ -x_1 + x_2 &\le -3 \\ -x_2 &\le -1 \end{aligned}$$

::live lin-inequalities/add

:::pause
By which numbers may one multiply an inequality so that it stays true? Find numbers for the three so that in the sum both unknowns disappear.
+++
By every number that is not negative. A negative number would turn the sign around.

Take the first and the second once and the third three times. On the left $x_1 + 2x_2 - x_1 + x_2 - 3x_2 = 0$. On the right $4 - 3 - 3 = -2$. So a solution of the three would prove that $0 \le -2$.
:::

*The three numbers $1, 1, 3$ are the whole reason.* Whoever sees them needs to search no more. They only need to multiply and add.

In general let $Ax \le b$ be a system of $m \ge 1$ linear inequalities for $n$ unknown real numbers, one inequality in each row. The weights form a column $y$ of length $m$, and $y \ge 0$ means that no entry is negative. If $y \ge 0$, $A^{\mathsf T}y = 0$ and $y \cdot b < 0$, there is no solution. For from $Ax \le b$ would follow

$$0 = (A^{\mathsf T}y) \cdot x = y \cdot Ax \le y \cdot b < 0 .$$

::drills weights

Now the question that matters. Suppose a system has no solution. Is there always such a list of weights? Or can a system be impossible in a more hidden way?

## Getting rid of one unknown

Let us search for a solution of the three conditions and see how the search fails. For a fixed $x_2$ the conditions on $x_1$ are

$$x_2 + 3 \le x_1 \le 4 - 2x_2 .$$

:::pause
For which $x_2$ is there such an $x_1$? Which conditions on $x_2$ remain, and from which old ones does each come?
+++
There is an $x_1$ exactly if $x_2 + 3 \le 4 - 2x_2$, that is, $3x_2 \le 1$. This is the sum of the first and the second inequality. The third one, $-x_2 \le -1$, has no $x_1$ and remains.

Now the same for $x_2$: it must be at least $1$ and at most $\frac13$. So $1 \le \frac13$. If one multiplies by $3$ and subtracts $3$, this is $0 \le -2$. This is the sum of $3x_2 \le 1$ and three times $-x_2 \le -1$.
:::

*The search has produced the weights by itself.* And nothing in it depends on the example. Choose an unknown and look at all inequalities that contain it. Some give an upper bound for it, the others a lower bound. A suitable value exists exactly if each lower bound is at most each upper bound. Each of these conditions is a sum of two old inequalities, multiplied by positive numbers so that the unknown cancels. The inequalities without the unknown are kept.

:::pause
What if there are only upper bounds for the unknown, or only lower bounds?
+++
Then there is always a suitable value, a very small one or a very large one. The inequalities that contain the unknown may simply be dropped.
:::

After $n$ steps no unknown is left. What remains are inequalities of the form $0 \le c$, and each of them is a sum of the original ones with weights that are not negative, because sums of such sums are again such sums. If all of them are true, one can go back and find values for all unknowns, one after the other. If one is false, its weights are the reason.

:::atom geo.convex.infeasible | When a system of inequalities has no solution
Let $A$ be a real matrix with $m$ rows and $n$ columns and $b$ a column of length $m$. The system $Ax \le b$ has no solution $x \in \mathbb{R}^n$ if and only if there is a column $y \ge 0$ of length $m$ with

$$A^{\mathsf T}y = 0, \qquad y \cdot b < 0 .$$
:::

This way of calculating is due to Joseph Fourier (1826) and, more than a hundred years later, to Theodore Motzkin. [It is a proof, but seldom a good method.][^growth]

[^growth]: From $m$ inequalities, half of them upper and half of them lower bounds for the first unknown, come $\frac{m^2}4$ new ones. After a few unknowns the number of inequalities can become enormous.

::live lin-inequalities/decide

:::recall guess
This was your guess about the reason:
:::

## A vector outside a cone

Often a system has another form: some equations, and the unknowns must not be negative. For example, [a mixture is to have given contents][^cone], and one cannot take a negative amount of an ingredient. So let $Ax = b$ with $x \ge 0$. All sums of columns of $A$ with factors that are not negative form a cone. The columns are its *generators*, and the question is whether $b$ lies in it.

[^cone]: ![cone]
  The cone of all sums of multiples of the columns, with factors that are not negative. The vector $b$ lies outside, and a line through $0$ separates it from the cone.

:::atom geo.convex.farkas | The lemma of Farkas
Let $A$ be a real matrix with $m$ rows and $n$ columns and $b$ a column of length $m$. Exactly one of the following holds.

(a) There is an $x \ge 0$ with $Ax = b$.

(b) There is a $y$ with $A^{\mathsf T}y \ge 0$ and $y \cdot b < 0$.
:::

:::pause
What does (b) say about the columns of $A$, and what about $b$? Why cannot both hold?
+++
It says that $y \cdot a \ge 0$ for every column $a$, and $y \cdot b < 0$. So the plane through $0$ that is perpendicular to $y$, the set of all $z$ with $y \cdot z = 0$, has all columns on one side or on itself, and $b$ strictly on the other side. If $b$ were a sum of the columns with factors that are not negative, $y \cdot b$ would not be negative.
:::

::live lin-inequalities/cone

That at least one of the two holds can be seen in two ways.

*By calculating.* An equation is two inequalities. So (a) says that the system $Ax \le b$, $-Ax \le -b$, $-x \le 0$ has a solution.

:::pause
Suppose it has none. Which weights does the theorem on impossible systems give? Read $y$ from them.
+++
There are columns $p, q, r \ge 0$ for the three groups, with $A^{\mathsf T}p - A^{\mathsf T}q - r = 0$ and $p \cdot b - q \cdot b < 0$. Put $y = p - q$. Then $A^{\mathsf T}y = r \ge 0$ and $y \cdot b < 0$. *That $y$ may have negative entries comes from the equations, for an equation may be multiplied by a negative number.*
:::

*By looking.* The cone is convex. If $b$ does not lie in it, [there is a wall between a point and a closed convex set](/read/dev.geo.between.wall.sea-and-garden): a number $c$ and a vector $u$ with $u \cdot z > c$ for all $z$ in the cone and $u \cdot b < c$.

:::pause
Why is even $u \cdot z \ge 0$ on the whole cone, and $u \cdot b < 0$? Remember that with $z$ also $0$ and all multiples $tz$ with $t \ge 0$ lie in the cone.
+++
$z = 0$ gives $c < 0$, so $u \cdot b < 0$. If $u \cdot z$ were negative for some $z$ in the cone, then $u \cdot tz$ would fall below $c$ for a large $t$. So $u \cdot z \ge 0$ on the whole cone, and in particular for the columns. Take $y = u$.
:::

There is a gap in this. The theorem on walls needs a *closed* set. For cones with finitely many generators this is true, and we use it without a proof:

:::atom geo.convex.cone-closed | Finitely generated cones are closed
The cone generated by finitely many vectors in $\mathbb{R}^n$ is a closed set.
:::

If there are infinitely many generators, it can fail, and the lemma with it. Take the vectors $(t, 1)$ in the plane, for all real $t$. Their cone consists of $0$ and all points above the horizontal axis. The vector $(1, 0)$ is not in it. But if $y \cdot (t, 1) \ge 0$ for all $t$, then $y_1 = 0$, and $y \cdot (1, 0) = 0$ is not negative. *There is no wall, since the cone comes as close to the point as one likes.*

::proofs calculate-or-look

::drills cones

## Fractions and whole numbers

The calculation only adds, multiplies and compares numbers. So if all numbers in the system are rational, everything remains rational. If the system has a real solution, it has a rational one, and if it has none, there are rational weights, and even whole ones.

With whole numbers for the unknowns it is quite different.

:::pause
Look at $2x \le 1$ and $-2x \le -1$. Has it a solution? Has it a whole one? Are there weights?
+++
The only real solution is $x = \frac12$. So there is no whole solution. And there are no weights either, since weights would show that there is no real solution.
:::

Here one needs another kind of reason: $2x$ is even, and $1$ is not. *Weights exist exactly if there is no real solution. If only the whole solutions are missing, no weights can show it.*

:::write system proof | One step, from memory
Let a system of finitely many linear inequalities for $x_1, \dots, x_n$ be given, with $n \ge 1$. Describe a system for $x_1, \dots, x_{n - 1}$ alone with the following two properties, and prove them.

(a) A list $(x_1, \dots, x_{n - 1})$ satisfies the new system if and only if one can add an $x_n$ so that the old one is satisfied.

(b) Each new inequality is a sum of old ones, multiplied by numbers that are not negative.
+++ hint
Multiply each inequality by a positive number so that $x_n$ has the factor $1$, $-1$ or $0$.
+++
After multiplying by positive numbers and moving the other terms to the right, each inequality has one of the forms $x_n \le u_i$, $-x_n \le -l_j$ and $0 \le w_h$. Here $u_i$, $l_j$ and $w_h$ are expressions in $x_1, \dots, x_{n - 1}$. Take as the new system all $0 \le u_i - l_j$ and all $0 \le w_h$.

(a) If $x_n$ satisfies the old system, $l_j \le x_n \le u_i$ for all $i$ and $j$, and so $l_j \le u_i$. Conversely, let the new system be satisfied. Then every $l_j$ is at most every $u_i$. If there are lower bounds, take for $x_n$ the largest $l_j$. If there are none, but upper ones, take the smallest $u_i$. If there are neither, take $0$.

(b) $0 \le u_i - l_j$ is the sum of $x_n \le u_i$ and $-x_n \le -l_j$. The inequalities $0 \le w_h$ are old ones, multiplied by positive numbers.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If finitely many linear inequalities have no common real solution, one can multiply them by numbers that are not negative and add them to get $0 \le c$ with a negative $c$.
- One finds the weights by getting rid of one unknown after the other: every lower bound must be at most every upper bound.
- In another form: a vector outside the cone of finitely many vectors is separated from it by a plane through $0$.
- One can prove this by calculating, or by looking for a wall. For the wall one must know that the cone is closed.
- If a system has real solutions but no whole ones, no weights can show this. One needs another reason.
:::

## Problems

:::write bets proof | Prices or a sure win
Exactly one of $n \ge 1$ things will happen. There are $k \ge 1$ bets. If one stakes $1$ on the bet $i$ and the thing $j$ happens, one gains $g_{ij}$, a real number that can also be negative. One may stake any real amount $s_i$ on each bet. A negative stake means that one takes the other side, and then all gains change their sign.

(a) Three runners start. For a stake of $1$ on one of them the bookmaker pays back $2$, $3$ or $7$ if this one wins, and nothing if not. Exactly one of them wins. Find stakes with which one gains something in any case.

(b) Show that exactly one of the following holds.

- There are probabilities $p_1, \dots, p_n \ge 0$ with the sum $1$ for which no bet has an advantage: $\sum_j g_{ij}p_j = 0$ for all $i$.
- There are stakes $s_1, \dots, s_k$ with which one gains in any case: $\sum_i s_ig_{ij} > 0$ for all $j$.

(c) The bookmaker of (a) changes the first number, $2$, so that nobody can win for certain any more, not even with negative stakes. Which number is it now?
+++ hint
(a) Stake so that you get the same back in any case. (b) The conditions on $p$ have the form $Ax = b$ with $x \ge 0$. What are $A$ and $b$? One row of $A$ consists of ones.
+++
(a) Stake $21$, $14$ and $6$. Together this is $41$, and in any case one gets back $42$.

(b) If both held, $0 = \sum_i s_i\sum_j g_{ij}p_j = \sum_j p_j\sum_i s_ig_{ij}$ would be positive, since the $p_j$ are not negative and not all $0$. So at most one holds.

Suppose there are no such probabilities. This means that there is no $p \ge 0$ with $\sum_j g_{ij}p_j = 0$ for all $i$ and $\sum_j p_j = 1$. By the lemma of Farkas there are numbers $s_1, \dots, s_k$ and $t$, one for each equation, with

$$\sum_i s_ig_{ij} + t \ge 0 \quad \text{for all } j, \qquad t < 0 .$$

So $\sum_i s_ig_{ij} \ge -t > 0$ for all $j$.

(c) By (b) there must be probabilities for which no bet has an advantage. Let the numbers be $r_1, r_2, r_3$. The gain on the runner $i$ is $r_i - 1$ if this one wins, and $-1$ if not. The bet has no advantage if $r_ip_i - 1 = 0$, so $p_i = \frac1{r_i}$. The sum must be $1$. With $\frac13 + \frac17 = \frac{10}{21}$ this leaves $p_1 = \frac{11}{21}$, and the number is $\frac{21}{11}$, about $1.91$.
:::

:::write few proof | One more than the unknowns
In the opening any two conditions could be satisfied, but not all three. Let a system of finitely many linear inequalities for $n \ge 1$ unknowns have no solution. Show that already some $n + 1$ or fewer of them have no common solution.
+++ hint
Take weights that prove it, with as few weights other than $0$ as possible. If there are more than $n + 1$, the rows, with the right sides written beside them, are linearly dependent.
+++
Let the $i$-th inequality be $a_i \cdot x \le b_i$. By the theorem there are weights $y_i \ge 0$ with $\sum y_ia_i = 0$ and $\sum y_ib_i < 0$. Among all such lists choose one with the smallest number of weights other than $0$, and let $I$ be the set of their places. The inequalities with $i \in I$ have no common solution, because the weights prove it. We show that $I$ has at most $n + 1$ elements.

Suppose it has more. The vectors $(a_i, b_i)$ with $i \in I$ lie in $\mathbb{R}^{n + 1}$, so they are linearly dependent. There are numbers $z_i$, not all $0$, with $\sum z_ia_i = 0$ and $\sum z_ib_i = 0$. We may assume that some $z_i$ is positive, otherwise we change all signs. Let $t$ be the smallest of the numbers $\frac{y_i}{z_i}$ for the $i \in I$ with $z_i > 0$. The numbers $y_i - tz_i$ are not negative, and at least one of them has become $0$. The sums are the same as before: $\sum (y_i - tz_i)a_i = 0$ and $\sum (y_i - tz_i)b_i = \sum y_ib_i < 0$. So these are weights with fewer places other than $0$, against our choice.
:::
