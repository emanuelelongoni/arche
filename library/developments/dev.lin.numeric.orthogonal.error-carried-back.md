---
id: dev.lin.numeric.orthogonal.error-carried-back
title: Which steps never enlarge an error?
status: draft
commission: the reading "where-digits-go" of the inquiry "numerics" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.lin.numeric.orthogonal.error-carried-back/checks/
mathematics: dev.lin.numeric.orthogonal.error-carried-back/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Take the matrix

$$A = \begin{pmatrix} 1 & 0.99 \\ 0.99 & 1 \end{pmatrix}$$

and multiply it by its transpose, with three digits. The square of $0.99$ is $0.9801$, and it is rounded to $0.980$. So on the diagonal stands $1 + 0.980 = 1.98$. Beside it stands $0.99 + 0.99 = 1.98$. So the machine writes down

$$\begin{pmatrix} 1.98 & 1.98 \\ 1.98 & 1.98 \end{pmatrix}.$$

The two rows were different, and now they are equal. The matrix had an inverse, and the product has none. One innocent step has destroyed everything that the machine knew about the direction $(1, -1)$.

Now turn the plane instead, so that the first column $(1, 0.99)$ comes to lie on the first axis. Also with three digits, this gives

$$\begin{pmatrix} 1.40 & 1.40 \\ 0 & 0.014 \end{pmatrix}.$$

Exactly, the last entry would be $0.01414\ldots$ The small number that decides about the inverse is still there, with two correct digits.

:::write guess line
What does a rotation do to an error that was made before it? What can another matrix do to it?
:::

## Turning a column onto an axis

To solve a system one wants a triangle of zeros. Elimination makes a zero by subtracting rows. One can also make it by turning. Let $(a, b) \ne 0$ be the two entries of a column, and $r = \sqrt{a^2 + b^2}$ its length. The rotation

$$G = \begin{pmatrix} c & s \\ -s & c \end{pmatrix}, \qquad c = \frac ar, \quad s = \frac br$$

sends $(a, b)$ to $(r, 0)$. In a larger matrix one applies it to two rows and leaves the others alone. One goes through [the places below the diagonal][^places]. For the place in row $q$ and column $p$ one takes the rows $p$ and $q$, and $a$ and $b$ are their present entries in column $p$. If both are $0$, there is nothing to do. Otherwise one turns the two rows, and the right side with them, and then writes $0$ in the place, because rounding may have left a tiny number there. At the end the matrix is an upper triangle $R$. If there is no $0$ on its diagonal, one solves from the last row upwards. Otherwise the method has to stop.

[^places]: ![places]
  A matrix with five rows. The numbers say in which order the zeros are made. Every zero that has been made stays: a later rotation leaves its row alone, or it mixes two rows that both have a zero in that column.

What does a single rotation cost, with rounding? It has a few operations, each with a relative error of at most $u$. For numbers alone that would say little, since $cx + sy$ may be a small difference of large numbers. But compare the error with the *length* of the vector.

:::atom lin.numeric.rotation | One rounded rotation
Let $(a, b) \ne 0$ and $5u < 1$. Calculate $c$, $s$ and the turned vector $\hat{w}$ of $v$ with rounding. If $G$ is the exact rotation, then

$$\|\hat{w} - Gv\| \le \eta\,\|v\|, \quad \eta = \sqrt2\,\frac{5u}{1 - 5u} .$$
:::

The constant is not important, and it is not the best possible. What counts is that there is one, for all vectors and all angles.

::drills turn

## The error goes home

Now the heart of the matter. Let two rotations follow each other, and let each step be wrong by a little:

$$A_1 = G_1 A + F_1, \qquad A_2 = G_2 A_1 + F_2 .$$

:::pause
Which matrix $E$ must be added to $A$ at the beginning, so that *exact* rotations of $A + E$ give $A_2$?
+++
We want $G_2 G_1 (A + E) = G_2 G_1 A + G_2 F_1 + F_2$. So $E = G_1^{-1}F_1 + G_1^{-1}G_2^{-1}F_2$.
:::

This works for any invertible steps, elimination included. An error made late can always be sent back to the beginning. The question is how large it is when it arrives. In general $G^{-1}F$ can be larger than $F$ by any factor. For a rotation, [$G^{-1}$ is a rotation too][^discs], and

$$\|G_1^{-1}G_2^{-1}F_2\| = \|F_2\| .$$

[^discs]: ![discs]
  A small disc of possible errors, sent back. By a rotation it comes back as the same disc. By a matrix such as $\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$, a step of elimination, it comes back long and thin.

The errors come home with the size they were born with. So they can only add up, and they cannot grow. We measure a matrix by [the square root of the sum of the squares of its entries][^frob]. A rotation of two rows does not change this number.

::live lin-numeric/sent-home

[^frob]: It is written $\|A\|_F$. Each column is a vector, and rotations keep the length of every column. The greatest stretching $\|A\|$ is at most $\|A\|_F$.

:::atom lin.numeric.qr-solve | The exact answer to a nearby system
Let $5u < 1$ and $nu < 1$. Solve $Ax = b$ for an $n$ by $n$ matrix $A$ by rotations as described, at most one for each of the $N = \frac{n(n-1)}{2}$ places below the diagonal, and then from the last row upwards, all with rounding. If no zero appears on the diagonal of the triangle, the calculated $y$ satisfies $(A + E)\,y = b + e$ with

$$\begin{aligned} \|E\|_F &\le \bigl((1 + \eta)^N(1 + \gamma_n) - 1\bigr)\,\|A\|_F, \\ \|e\| &\le \bigl((1 + \eta)^N - 1\bigr)\,\|b\| . \end{aligned}$$

Here $\gamma_n = \frac{nu}{1 - nu}$, and $\eta$ is the number from one rotation.
:::

Each rotation contributes a factor $1 + \eta$, and [the triangle at the end][^tri] contributes $1 + \gamma_n$. In double precision and with a thousand unknowns, the bound for the relative change of the matrix is about $4 \cdot 10^{-10}$. The change itself can be far less.

[^tri]: Solving a triangle changes each entry by a tiny part of itself. That was shown in [Can a good problem be spoiled by the way it is solved?](/read/dev.lin.numeric.elimination.small-pivot)

Read the statement once more and look for the condition number of $A$. It is not there. The system may be as difficult as it likes: if no zero appears on the diagonal of the triangle, and $N\eta$ and $nu$ are small, the method answers a question very near to the one that was asked.

:::note
*What was needed of rotations?* Only that they and their inverses keep all lengths. The real matrices with this property form a group, which contains the reflections as well. Many programs use reflections, since one of them clears all places of a column below the diagonal.
:::

::drills home

## A good method and a bad answer

Let us finish our example, still with three digits. The right side $(1.99, 1.99)$ is turned into $(2.81, 0.01)$. So we solve

$$1.40\,x + 1.40\,y = 2.81, \qquad 0.014\,y = 0.01 .$$

This gives $y = 0.714$ and $x = 1.29$. The true answer is $(1, 1)$.

:::pause no
The method was praised, and now the answer is wrong by almost a third. Was the praise wrong?
+++
Put the answer into the equations. The left sides are $1.99686$ and $1.9911$ in place of $1.99$. So the answer satisfies the system up to about a third of a percent, and the rounding error of a single step may be half a percent. No method that works with three digits can be asked for much more.
:::

The rest is the fault of the problem. The condition number is $199$, and $199$ times half a percent is about one. So with three digits this estimate does not promise even one correct digit. For this right side a trick would help: subtract the two equations, and $x = y$ comes out without any rounding. But a method for all right sides cannot count on that. In double precision the same steps promise some twelve digits, and when we let them run, the error was about $10^{-16}$.

So there are three things, and it is worth keeping them apart:

- the *condition* of the problem, which nobody can change;
- the *backward error* of the method, which rotations keep small whatever the condition is, if the work runs to its end and $N\eta$ and $nu$ are small;
- the *relative error of the answer*, which for an invertible $A$ and $b \ne 0$ is at most about twice [the product of the two][^product], if this product is small.

[^product]: This is [The answer to a nearby problem](/atom/lin.numeric.nearby). There the changes $E$ and $e$ are measured by $\frac{\|E\|}{\|A\|}$ and $\frac{\|e\|}{\|b\|}$, with the greatest stretching $\|A\|$ and not with $\|A\|_F$. So the bound for $\frac{\|E\|_F}{\|A\|_F}$ above must first be multiplied by $\frac{\|A\|_F}{\|A\|}$. The larger one of this number and the bound for $\frac{\|e\|}{\|b\|}$ can be taken for $\varepsilon$ in the theorem, if its product with the condition number is less than $1$. The backward error itself is the smallest $\varepsilon$ that is possible for the calculated answer. It may be much smaller than this bound, and [one finds it from the residual](/atom/lin.numeric.residual).

What about the matrix with sixty rows on which elimination failed? Its condition number is about $27$. By rotations the answer came out with [an error of $10^{-15}$][^cost].

[^cost]: Why does anybody still use elimination? Because for a large matrix without zeros rotations need several times as many operations. And whether elimination has done well for a given system can be checked afterwards, by putting the answer into the equations.

## A detour that costs half of the digits

Back to the beginning. Why would one multiply a matrix by its transpose at all? Because of [the nearest point][^ls]. If a system has more equations than unknowns, one looks for the $x$ that makes $\|b - Ax\|$ as small as possible. It satisfies

$$A^{\mathsf T}A\,x = A^{\mathsf T}b .$$

[^ls]: The vector $b - Ax$ must be perpendicular to all columns of $A$. See [Which solution is best when none exists?](/read/dev.lin.nearest.best.three-points)

This is a correct theorem, and for calculation it can be a trap. The greatest and the smallest stretching of $A^{\mathsf T}A$ are the squares of those of $A$. So for an invertible matrix

$$\kappa(A^{\mathsf T}A) = \kappa(A)^2 .$$

Our matrix goes from $199$ to $39\,601$. Suppose that the backward error is about $10^{-16}$, the size of one rounding in double precision. Then with the condition number $10^8$ one can still count on some seven digits. The square is $10^{16}$, and with it nothing is promised any more.

Rotations avoid the detour. Turn $A$ and $b$ until $A$ has a triangle in its upper rows and zeros below. Lengths have not changed, so the $x$ that is best for the turned system is best for the old one. And there one can read it off: the upper rows can be satisfied, if the columns of $A$ are independent, and [the lower rows of the right side][^rest] are what remains.

[^rest]: Their length is the distance of $b$ from the space spanned by the columns. In calculus this is how a line is fitted to many points.

::drills squares

:::recall guess
Now you can say it in one line, with the word *length*.
:::

:::write whole-proof proof | Home without growing
Let $G_1, \dots, G_k$ be $n$ by $n$ matrices that keep all lengths, and let $a_0, \dots, a_k$ be vectors with $a_i = G_i a_{i-1} + f_i$ and $\|f_i\| \le \eta\,\|a_{i-1}\|$. Show that there is a vector $e$ with

$$\begin{gathered} a_k = G_k \cdots G_1 (a_0 + e), \\ \|e\| \le \bigl((1 + \eta)^k - 1\bigr)\,\|a_0\| . \end{gathered}$$
+++ hint
How long can $a_i$ be at most?
+++ hint
Send each $f_i$ back through $G_i, \dots, G_1$, and add up. The sum $\eta(1 + (1 + \eta) + \dots + (1 + \eta)^{k-1})$ is geometric.
+++
A matrix that keeps lengths sends only $0$ to $0$, so it is invertible, and its inverse keeps lengths too. Put $H_i = G_i \cdots G_1$ and
$$e = \sum_{i=1}^k H_i^{-1}f_i .$$
Then $H_i a_0 + \sum_{j \le i} H_i H_j^{-1} f_j = a_i$ for every $i$. For $i = 0$ this is $a_0 = a_0$. If it holds for $i - 1$, multiply by $G_i$ and add $f_i$. For $i = k$ it says $H_k(a_0 + e) = a_k$.

We have $\|a_i\| \le \|a_{i-1}\| + \|f_i\| \le (1 + \eta)\|a_{i-1}\|$, so $\|a_i\| \le (1 + \eta)^i\|a_0\|$. Hence
$$\begin{aligned} \|e\| &\le \sum_{i=1}^k \|f_i\| \le \sum_{i=1}^k \eta(1 + \eta)^{i-1}\|a_0\| \\ &= \bigl((1 + \eta)^k - 1\bigr)\|a_0\| . \end{aligned}$$
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An error can always be sent back through invertible steps. Steps that keep lengths send it back without enlarging it.
- A promise about the backward error can hold for all problems, also the difficult ones. A promise about the answer cannot.
- Do not judge a method by one wrong answer. Look at the residual, and at the condition of the problem.
- An equation that is right on paper may be a detour that squares the condition number.
:::

## Problems

:::write three-rows proof | A line through three points
Find the numbers $m$ and $q$ for which the line $y = mx + q$ makes the sum of the squares of the errors at $(0, 1)$, $(1, 3)$ and $(2, 4)$ least. Do it with the equations $A^{\mathsf T}Ax = A^{\mathsf T}b$. Then find the length of the remaining error, which the method of rotations would leave in the last row.
+++ hint
The rows of $A$ are $(0, 1)$, $(1, 1)$, $(2, 1)$, for the unknowns $m$ and $q$.
+++
Here $A^{\mathsf T}A = \begin{pmatrix} 5 & 3 \\ 3 & 3 \end{pmatrix}$ and $A^{\mathsf T}b = (11, 8)$. Subtract the second equation from the first: $2m = 3$, so $m = \frac32$ and $q = \frac{8 - \frac92}{3} = \frac76$. The errors are $1 - \frac76 = -\frac16$, $3 - \frac{16}{6} = \frac13$ and $4 - \frac{25}{6} = -\frac16$. The sum of their squares is $\frac{1}{36} + \frac{4}{36} + \frac{1}{36} = \frac16$, so the length is $\frac{1}{\sqrt6}$.
:::

:::write reflections proof | One mirror for a whole column
Let $v$ be a vector in $\mathbb{R}^n$ that is not a multiple of the first unit vector $e_1$.

(a) Find a reflection in a hyperplane that sends $v$ to $\|v\|\,e_1$.

(b) One can also send $v$ to $-\|v\|\,e_1$. If $v$ lies close to a positive multiple of $e_1$, which of the two is better for a calculation with rounding, and why?
+++ hint
The mirror lies in the middle between a vector and its image.
+++ hint
In which case does one subtract two nearly equal numbers?
+++
(a) Let $w = v - \|v\|e_1$, which is not $0$, and $H x = x - 2\frac{\langle x, w \rangle}{\langle w, w \rangle}w$. This is the reflection in the hyperplane perpendicular to $w$. As $\langle w, w \rangle = 2\|v\|^2 - 2\|v\|v_1 = 2\langle v, w \rangle$, we get $Hv = v - w = \|v\|e_1$.

(b) The second one. For the first, $w$ has the first entry $v_1 - \|v\|$, a difference of two nearly equal numbers. The rounding error of $\|v\|$ stays, while the difference is small, so it can become a large relative error. For the second, $w = v + \|v\|e_1$, and two positive numbers are added.
:::
