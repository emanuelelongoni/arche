---
id: dev.lin.numeric.elimination.small-pivot
title: Can a good problem be spoiled by the way it is solved?
status: draft
commission: the reading "spoiled-by-the-method" of the inquiry "numerics" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.lin.numeric.elimination.small-pivot/checks/
mathematics: dev.lin.numeric.elimination.small-pivot/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Solve these two equations, but keep only three digits of every result.

$$\begin{aligned} 0.0001\,x + y &= 1 \\ x + y &= 2 \end{aligned}$$

To remove $x$ from the second equation, subtract $10\,000$ times the first one. The coefficient of $y$ becomes $1 - 10\,000 = -9999$, with three digits $-10\,000$. The right side becomes $2 - 10\,000 = -9998$, with three digits $-10\,000$ as well. So $y = 1$. Put this into the first equation: $0.0001\,x = 0$, and

$$x = 0, \qquad y = 1 .$$

Look at the second equation again. It says $x + y = 2$.

Now write the same two equations in the other order. This time subtract $0.0001$ times $x + y = 2$ from the other equation. The coefficient of $y$ is $0.9999$, rounded $1.00$, and the right side is $0.9998$, rounded $1.00$. So $y = 1$ and $x = 1$. The exact answer is $x = 1.0001\ldots$, $y = 0.9998\ldots$

One order gives an answer that is right to three digits. The other gives nonsense. And [the problem itself is easy][^cond].

[^cond]: Its condition number, the largest factor by which it can enlarge a relative error of the right side, is about $2.6$. See [Whose fault is a wrong answer?](/read/dev.lin.numeric.condition.whose-fault)

:::write guess line
In exact calculation the order of the equations makes no difference. At which point of the first calculation was the answer lost?
:::

## The numbers a machine has

A machine keeps a fixed number $t$ of digits, and a power of the base that says where the point stands. With three decimal digits it has $1.23$ and $45\,600$ and $0.000789$, but not $1234$.

[Between $1$ and $10$][^line] these numbers are $0.01$ apart. Between $1000$ and $10\,000$ they are $10$ apart. The larger the number, the wider the gaps. So the *absolute* error of a rounding can be large. The *relative* error cannot.

[^line]: ![line]
  The positive numbers with one binary digit after the leading one, from $1$ to $8$. The gaps double at each power of $2$.

:::atom lin.numeric.rounding | One rounding is a small relative error
Let $F$ be the numbers with $t \ge 1$ digits to the base $\beta \ge 2$, and $u = \frac12\beta^{1-t}$. If $\hat{x}$ is a number of $F$ that is nearest to $x$, then

$$\hat{x} = x(1 + \delta) \quad \text{with } |\delta| \le u .$$
:::

:::pause
Why? Take three decimal digits and a number between $1000$ and $10\,000$.
+++
The numbers of $F$ are $10$ apart there, so the nearest one is at most $5$ away. And $x$ is at least $1000$. So the relative error is at most $\frac{5}{1000} = 0.005 = u$. In every other decade all lengths are multiplied by the same power of $10$, and the quotient stays.
:::

With three decimal digits $u = 0.005$. In the usual arithmetic of computers, with $53$ binary digits, $u$ is about $1.1 \cdot 10^{-16}$. We use only one fact about the machine: every addition, subtraction, multiplication, division and square root gives [the exact result times some $1 + \delta$][^range] with $|\delta| \le u$.

[^range]: This is a promise about single steps. It holds as long as no result is so large or so close to $0$ that the machine has no power of the base for it. We leave this out.

This is very little. The laws of arithmetic are gone: with three digits

$$\begin{gathered} (1000 + 4) + 4 = 1000, \\ 1000 + (4 + 4) = 1010 . \end{gathered}$$

There is no hope of doing algebra with rounded sums. How can one prove anything about a long calculation?

::drills round

## Move the errors into the question

The trick is not to ask how wrong the result is. Ask *for which numbers it would be exactly right*.

Take a system in the form in which elimination leaves it, with two unknowns:

$$\begin{aligned} a\,x + c\,y &= p \\ d\,y &= q \end{aligned}$$

The machine calculates $y$ as $\frac{q}{d}(1 + \delta_1)$. So $y$ is the *exact* solution of

$$\frac{d}{1 + \delta_1}\,y = q .$$

Nothing has been estimated. We have only read one line in another way. The next line is $p - cy$, divided by $a$. It has a multiplication, a subtraction and a division, each with its own small $\delta$:

$$x = \frac{\bigl(p - c\,y\,(1 + \delta_2)\bigr)(1 + \delta_3)}{a}\,(1 + \delta_4) .$$

:::pause
Write this as an exact equation $a'x + c'y = p$, with the right side unchanged. What are $a'$ and $c'$?
+++
Divide by the factors that belong to the whole bracket:
$$\frac{a}{(1 + \delta_3)(1 + \delta_4)}\,x + c\,(1 + \delta_2)\,y = p .$$
:::

So the calculated pair solves *exactly* a system whose coefficients differ from the given ones by one or two roundings each. The same works for any number of rows. Several factors $1 + \delta$ are collected into one. If $ku$ is small, [$k$ of them together differ from $1$ by hardly more than $ku$][^gamma].

[^gamma]: If $ku < 1$, a product of $k$ factors $(1 + \delta_i)$ or $\frac{1}{1 + \delta_i}$ with $|\delta_i| \le u$ is $1 + \theta$ with $|\theta| \le \gamma_k = \frac{ku}{1 - ku}$. This is [Many roundings in one factor](/atom/lin.numeric.many-roundings).

:::atom lin.numeric.triangular | Triangular systems
Let $T$ be an upper triangular $n$ by $n$ matrix without zeros on the diagonal, and let $nu < 1$. Solve $Ty = b$ from the last row upwards with rounding. The calculated $y$ satisfies

$$(T + E)\,y = b \quad \text{with } |e_{ij}| \le \gamma_n\,|t_{ij}| .$$

Here $\gamma_n = \frac{nu}{1 - nu}$.
:::

This is as good as one could wish. As long as $nu$ is small, each entry is changed only by a tiny part *of itself*. So the last part of the work, solving the triangle, was not what spoiled our example.

::drills backward

## Where the second equation went

The first part of elimination writes $A$ as a product $LU$ of [a lower and an upper triangular matrix][^lu]. The matrix $L$ holds the multipliers. The product of the calculated factors can differ from $A$. Read each step backwards as before, and you find how far they are off.

[^lu]: If row $i$ minus $l$ times row $k$ is formed, then $l$ stands in $L$ in row $i$ and column $k$. This is the factorisation from [When is elimination a factorisation?](/read/dev.lin.pivot.lu.factorisation)

:::atom lin.numeric.elimination | What the calculated factors belong to
Let $nu < 1$, and let elimination without exchange of rows run to the end, with rounding. The calculated factors satisfy

$$\begin{gathered} LU = A + E, \\ |e_{ij}| \le \gamma_n \sum_k |l_{ik}|\,|u_{kj}| . \end{gathered}$$
:::

Compare this with the statement about triangles. There the error was small compared with the entry *of the matrix*. Here, if $nu$ is small, it is small compared with $|L|$ times $|U|$, the factors *that came up on the way*. If these are huge, a tiny part of them may be as large as $A$ itself.

That is what happened. After the elimination the right side was $(1, -10\,000)$, and the calculated factors in the first order are

$$\begin{gathered} \begin{pmatrix} 1 & 0 \\ 10\,000 & 1 \end{pmatrix} \begin{pmatrix} 0.0001 & 1 \\ 0 & -10\,000 \end{pmatrix} \\ = \begin{pmatrix} 0.0001 & 1 \\ 1 & 0 \end{pmatrix}. \end{gathered}$$

:::pause
Compare the product with the matrix of our system. Then multiply $(1, -10\,000)$ by the same lower matrix, and compare with the right side $(1, 2)$. What was lost?
+++
Two numbers of the second equation: the coefficient $1$ of $y$ and the $2$ on the right. Both have become $0$, for both were rounded away beside $10\,000$. The second equation now says $x = 0$. The machine has solved this other system exactly.
:::

So the culprit is a *pivot that is small beside an entry below it*. To remove $1$ with the help of $0.0001$, one needs the multiplier $10\,000$, and it carries the first equation over the second one like a flood. The cure is to exchange rows so that the pivot has the largest absolute value in its column, among the rows that are still left. Then no multiplier has an absolute value larger than $1$.

::live lin-numeric/few-digits

::drills pivots

## Is that enough?

One would like to believe that small multipliers settle the matter.

:::atom lin.numeric.false-pivoting | Does choosing the largest pivot keep everything small?
Let $A$ be an invertible real $n$ by $n$ matrix. In each step of the elimination let the pivot be an entry of its column whose absolute value is as large as possible, among the rows not yet used. Then no entry that occurs is larger in absolute value than $n$ times the largest entry of $A$.
:::

Try the matrix with $1$ on the diagonal and in the last column, and $-1$ below the diagonal:

$$\begin{pmatrix} 1 & 0 & 0 & 1 \\ -1 & 1 & 0 & 1 \\ -1 & -1 & 1 & 1 \\ -1 & -1 & -1 & 1 \end{pmatrix}$$

No exchange is needed: in each step before the last column, all entries of the pivot column from the pivot downwards have the absolute value $1$. Now add the first row to all others. The last column becomes $1, 2, 2, 2$. Add the second row to those below: $1, 2, 4, 4$. Then $1, 2, 4, 8$. [It doubles each time][^double], and with $n$ rows the last entry is $2^{n-1}$.

[^double]: ![double]
  The last column for eight rows, after the last step. The other entries of the matrix never exceed $1$.

With $60$ rows this is more than $5 \cdot 10^{17}$. In double precision the neighbours of this number are more than $60$ away from it, so adding $1$ would not change it. The matrix itself comes through unharmed, since doubling is exact. But the right side is added up in the same way, and its numbers grow and are rounded. At the end one gets the unknowns back by subtracting large numbers that are nearly equal, and then small errors of these large numbers can spoil everything.

We let it run. We chose a solution for $60$ rows and calculated the right side from it. The error of the answer was longer than [half of the solution that we had chosen][^run]. Yet the condition number of this matrix is only about $27$.

[^run]: The relative error was about $0.555$. With $50$ rows it was about $0.0012$, and with $40$ rows about $9.4 \cdot 10^{-8}$. The program is `library/evidence/replays/lin.numeric.calculated-answers.py`, and its output is in the file `lin.numeric.calculated-answers.json` beside it.

Should one be afraid? Elimination with the largest pivot has been in daily use for many decades, and such growth is hardly ever met. That is experience. Theorems about random matrices explain a part of it. The example shows that a proof for *all* matrices is impossible.

:::note
*Two kinds of trust.* For a method like this one can test the single answer. The residual $b - Ay$ costs little, and it shows whether the calculated $y$ solves a nearby system. Here it would have told us.
:::

:::recall guess
Compare your place with the one we found. Which two numbers were rounded away, and which number stood beside them?
:::

:::write whole-proof proof | Read it backwards
Let $a \ne 0$ and $d \ne 0$. A machine solves $dy = q$ and $ax + cy = p$, and each of its operations gives the exact result times a factor $1 + \delta$ with $|\delta| \le u < 1$. Show that the calculated numbers $x$ and $y$ are the exact solution of a triangular system with the same right sides. By how much, at most, does each coefficient differ from the given one?
+++ hint
Write down the calculated $y$ and the calculated $x$ with a new $\delta$ for each operation.
+++ hint
Divide by the factors, and leave $p$ and $q$ alone.
+++
For some $\delta_1, \dots, \delta_4$ with $|\delta_i| \le u$ we have
$$\begin{gathered} y = \frac qd(1 + \delta_1), \\ x = \frac{\bigl(p - cy(1 + \delta_2)\bigr)(1 + \delta_3)}{a}(1 + \delta_4) . \end{gathered}$$
As $u < 1$, no factor is $0$. So
$$\begin{gathered} \frac{d}{1 + \delta_1}\,y = q, \\ \frac{a}{(1 + \delta_3)(1 + \delta_4)}\,x + c(1 + \delta_2)\,y = p . \end{gathered}$$
The coefficient $c$ changed by at most $u|c|$. For $d$ the change is at most $\frac{u}{1 - u}|d|$, because $\bigl|\frac{1}{1 + \delta} - 1\bigr| = \frac{|\delta|}{1 + \delta} \le \frac{u}{1 - u}$. For $a$ the new factor lies between $\frac{1}{(1 + u)^2}$ and $\frac{1}{(1 - u)^2}$, so the change is at most $\left(\frac{1}{(1 - u)^2} - 1\right)|a|$, which is about $2u|a|$ if $u$ is small.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One rounding is a small *relative* error. The danger begins when a large number is added to a small one that is still needed.
- Push the errors back into the data. An exact statement about a changed question can be proved when no statement about the answer is in sight.
- Look at the size of what comes up on the way. A method is in danger when its intermediate numbers are much larger than the data.
- A rule that works in practice may still have no proof, and one example can show that a certain proof cannot exist.
:::

## Problems

::problem x.lin.numeric.cancellation

::problem x.lin.numeric.summation

::problem x.lin.numeric.growth
