---
id: dev.lin.numeric.repetition.two-people
title: Can a poor guess repair itself?
status: draft
commission: the reading "without-touching-matrix" of the inquiry "numerics" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.lin.numeric.repetition.two-people/checks/
mathematics: dev.lin.numeric.repetition.two-people/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Two people want to find two numbers $x$ and $y$. Each of them knows one equation and has never seen the other one.

- Clara knows $4x + y = 9$. Told a value of $y$, she can say what $x$ must be.
- Hugo knows $x + 3y = 5$. Told a value of $x$, he can say what $y$ must be.

They have no idea where to begin, so they begin with $y = 0$. Clara answers $x = \frac94$. Hugo takes this and answers $y = \frac{11}{12}$. Clara corrects her number, then Hugo his:

| round | $x$ | $y$ |
|---|---|---|
| 1 | $2.25$ | $0.9167$ |
| 2 | $2.0208$ | $0.9931$ |
| 3 | $2.0017$ | $0.9994$ |
| 4 | $2.0001$ | $0.99995$ |

They [come to the solution][^stairs] $x = 2$, $y = 1$. Nobody has ever put the two equations together.

[^stairs]: ![stairs]
  The point begins at $(0, 0)$. Clara moves it sideways to her line, and Hugo moves it up or down to his. It climbs a staircase between the two lines.

:::write guess line
Would this work with every pair of equations? Try to say what could go wrong.
:::

## Follow the error

Look at how wrong they are. Suppose that $y$ is wrong by $d$. Then Clara's $x = \frac{9 - y}{4}$ is wrong by $-\frac d4$. And Hugo's next $y = \frac{5 - x}{3}$ is wrong by $\frac{d}{12}$.

So [each round divides the error by $12$][^start]. It does not matter how poor the first guess was. It does not even matter whether $9$ and $5$ are the right numbers on the right side. The error follows a rule of its own, in which they do not occur.

[^start]: In the table $1 - y$ is $\frac1{12}, \frac1{144}, \dots$, since the first guess $y = 0$ was wrong by $1$.

With more unknowns every person knows one equation and is responsible for one unknown. There are two ways to organise the work.

- *Jacobi's method*: all answer at the same time, using the values of the last round.
- The *method of Gauss and Seidel*: they answer one after the other, and each uses the newest values.

When does the error shrink? Person $i$ solves for $x_i$ and divides by $a_{ii}$. The new error is a sum: the error of each other person $j$ comes in with the factor $-\frac{a_{ij}}{a_{ii}}$. So it is at most as large as the greatest of the errors that come in, times the sum of the *absolute values* of these factors. If this sum is less than $1$, person $i$ is less wrong than the worst of the others, unless all of them are right.

:::atom lin.numeric.dominant | When the diagonal outweighs the rest
Let $A$ be an $n$ by $n$ matrix with nonzero diagonal entries, and

$$q = \max_i \frac{1}{|a_{ii}|}\sum_{j \ne i}|a_{ij}| .$$

If $q < 1$, then $Ax = b$ has exactly one solution. In both methods the largest error of an unknown is after $k$ rounds at most $q^k$ times what it was at the start.
:::

:::pause
For the method of Gauss and Seidel person $i$ uses some errors from this round and some from the last one. Why is the new error still at most $q$ times the largest old one?
+++
Go through the people in order. Let $d$ be the largest old error. The errors of this round that person $i$ uses are at most $qd$, as we already know for the people before, and $qd \le d$. So all errors that come in are at most $d$, and what goes out is at most $qd$.
:::

There is even no need to assume that a solution exists. One round makes the largest difference between two points at most $q$ times as large, and a step of this kind [has a point that it leaves alone][^banach].

[^banach]: This is the theorem of Banach, from [When does repeating a step lead to a solution?](/read/dev.ana.contract.banach.repeating-a-step) A point stays where it is exactly if it satisfies all equations.

::drills rounds

## A slow pair

Now give Clara and Hugo two equations whose lines are nearly parallel:

$$x + 0.99\,y = 1.98, \qquad 0.99\,x + y = 2 .$$

The solution is $(0, 2)$. Here $q = 0.99$, so all is well in theory. An error of one of them becomes an error of the other that is $0.99$ times as large. We let a machine count. From $(0, 0)$ it takes $757$ rounds of Jacobi's method until both numbers are right to $0.001$, and $379$ rounds of the other one.

In the method of Gauss and Seidel [the staircase is the same as before][^narrow]. But the lines are so close to each other that after the first move every step is small beside the way that is left. In Jacobi's method the point jumps to and fro in long steps. What goes slowly in both is that the error becomes smaller.

[^narrow]: ![narrow]
  When the lines are close together, the staircase has many small steps. In the picture they are less close than in the text.

:::pause no
In the method of Gauss and Seidel one can also exchange the roles: Clara solves her equation for $y$, and Hugo his for $x$. Does this still lead to the solution of the slow pair from every start?
+++
No. An error $d$ in $x$ becomes the error $-\frac{d}{0.99}$ in Clara's $y$, and Hugo's $x$ is then wrong by $\frac{d}{0.9801}$. So every round makes this error larger, if it is not $0$. The staircase is the same, and they walk down it. Only somebody who begins with the right value $x = 0$ gets the solution, and after one round.
:::

::live lin-numeric/two-people

## What decides in general

One round is a step $x \mapsto Gx + c$ with a fixed matrix $G$ and a fixed vector $c$. Suppose first that there is a solution $x$. Then $x = Gx + c$, and by subtraction

$$x_k - x = G^k(x_0 - x) .$$

So the question is whether the powers of $G$ go to zero. If $v$ is an eigenvector for $\lambda$, then $G^k v = \lambda^k v$. So every $\lambda$ must have $|\lambda| < 1$. And then the powers do go to zero, for [every matrix, with a basis of eigenvectors or without][^powers].

Is there a solution at all? If the sequences have a limit, [it is one][^limit]. And if every $|\lambda| < 1$, then $1$ is not an eigenvalue of $G$. So $1 - G$ is invertible, and $x = (1 - G)^{-1}c$ is the only solution of $x = Gx + c$.

[^powers]: The theorem is [here](/atom/lin.positive.powers-vanish). In a basis of eigenvectors it is clear at once. Complex eigenvalues must be counted too, even if $G$ is real.

[^limit]: If $x_k \to x$, then $x_{k+1} = Gx_k + c$ goes to $Gx + c$. But it also goes to $x$.

:::atom lin.numeric.iteration | When a repetition comes to one end
Let $G$ be a complex $n$ by $n$ matrix, $c \in \mathbb{C}^n$ and $x_{k+1} = Gx_k + c$. The sequences from all starts $x_0$ converge to one and the same limit if and only if $|\lambda| < 1$ for every eigenvalue $\lambda$ of $G$. The limit is then the only solution of $x = Gx + c$.
:::

For the slow pair $G$ has the eigenvalues $0.99$ and $-0.99$ in Jacobi's method, and $0.9801$ and $0$ in the other. Now $0.9801$ is $0.99^2$. In the long run one round of the other method does the work of two rounds of Jacobi's. This is why Jacobi's method needed about twice as many.

It is tempting to conclude more.

:::atom lin.numeric.false-each-step | Does every step help if the repetition converges?
Let $G$ be a real matrix all of whose eigenvalues have absolute values less than $1$. Then $\|Gx\| \le \|x\|$ for every $x$, with the usual length.
:::

Take $G = \begin{pmatrix} \frac12 & 100 \\ 0 & \frac12 \end{pmatrix}$. Both eigenvalues are $\frac12$. The vector $(0, 1)$ goes to $(100, \frac12)$, then to $(100, \frac14)$, then to $(75, \frac18)$. After twenty rounds it is shorter than $0.004$. [First it gets worse][^hump], and in the end it gets better. The eigenvalues speak about the end only.

[^hump]: ![hump]
  The length of $G^k(0, 1)$ for $k = 0, 1, \dots, 12$.

::drills longrun

## A mistake fades

So far everybody calculated exactly. Now Clara rounds, and Hugo even makes a mistake: in some round he writes $7$ where he should have written $1$.

What happens? The number $7$ is simply another poor guess. The next rounds start from it, and they do not care where a guess comes from. A mistake is a new start. If all later rounds are exact, or if each of them makes the same error that it would have made without the mistake, then the difference that the mistake has caused is multiplied by $G$ in each round. So it goes to zero if the powers of $G$ do.

But Clara's rounding depends on the number that she has before her. What can one say then?

:::atom lin.numeric.self-correction | Errors that are forgotten
Let $\|Gx\| \le q\|x\|$ for all $x$, with $q < 1$, and $x = Gx + c$. In each round let an error of length at most $\eta$ be made: $y_{k+1} = Gy_k + c + e_k$. Then

$$\|y_k - x\| \le q^k\,\|y_0 - x\| + \frac{\eta}{1 - q} .$$
:::

After $k$ rounds the error $e_{k-1}$ of the last one counts fully. The one before has become $Ge_{k-2}$ and is at most $q\eta$ long, the one before that has become $G^2e_{k-3}$ and is at most $q^2\eta$ long, and so on. So together they are at most $\eta(1 + q + q^2 + \cdots)$ long, however long one goes on. What is left of the first guess comes on top.

So in the end they are not much farther than $\frac{\eta}{1 - q}$ from the solution, whatever mistakes were made long ago. This does not mean that [a mistake leaves no trace][^trace] when the later rounds are rounded.

[^trace]: Take the slow pair. Let Clara answer first and round to two decimals, and let Hugo take her number and calculate exactly. If they begin at the solution $(0, 2)$, they stay there. Now let Hugo once write $1.9901$ in place of $2$. Then Clara finds $1.98 - 0.99 \cdot 1.9901 = 0.009801$ and writes $0.01$, and Hugo finds $2 - 0.99 \cdot 0.01 = 1.9901$ again. So it goes on for ever.

::live lin-numeric/two-people show=mistake

Compare this with elimination. There an error made at the beginning is worked into all that follows, and nobody comes back to it. Here the matrix is never changed. In each round it is asked again, with all its digits.

:::note
*Slow can also mean inexact.* For $q = 0.99$ the errors of all rounds together may come close to a hundred times the error of one, if they all point the same way and nothing shrinks faster than it must. A difficult problem cannot be made easy by asking it often.
:::

::drills forget

## A walk between two doors

Here is a system that fails the test on the diagonal. Five places stand in a row. The two ends have fixed numbers, say $0$ and $8$. Each of the three places between them wants to be the average of its two neighbours:

$$\begin{gathered} x_1 = \frac{0 + x_2}{2}, \qquad x_2 = \frac{x_1 + x_3}{2}, \\ x_3 = \frac{x_2 + 8}{2} . \end{gathered}$$

Now $q = 1$, because in the middle equation the two factors $\frac12$ add up to $1$. The theorem on the diagonal says nothing. Yet the solution $2, 4, 6$ is found by repetition. Why?

Think of a walker who stands at one of the three inner places and moves to the left or to the right with the chance $\frac12$ each. The ends are doors, and who comes there leaves. For Jacobi's method the matrix is

$$G = \begin{pmatrix} 0 & \frac12 & 0 \\ \frac12 & 0 & \frac12 \\ 0 & \frac12 & 0 \end{pmatrix}.$$

Its entry in row $i$ and column $j$ is the chance to go from $i$ to $j$ in one step. The entries of $G^k$ are [the chances for $k$ steps][^paths] without having left.

[^paths]: To go from $i$ to $j$ in two steps, one passes through some $m$. The chances $g_{im}g_{mj}$ are added over all $m$. This is the product of matrices.

:::pause
What is the chance that the walker is still inside after two steps?
+++
It is $\frac12$ from each place. From the middle the first step is safe, and the second leads out with the chance $\frac12$. From a side place the first step leads out with the chance $\frac12$, and otherwise the walker is in the middle and the second step is safe.
:::

So the entries in each row of $G^2$ add up to $\frac12$, and every two rounds halve the largest error, at least. The error of a guess leaves through the doors, together with the walker. With more places it takes longer to find a door, and the repetition is slower.

:::recall guess
Two things can go wrong. Which of them did you name?
:::

:::write whole-proof proof | At most $q$ times as wrong
Let $A$ be an $n$ by $n$ matrix with nonzero diagonal entries and $q < 1$, where $q$ is the largest of the numbers $\frac{1}{|a_{ii}|}\sum_{j \ne i}|a_{ij}|$. Let $x$ be a solution of $Ax = b$. Prove for the method of Gauss and Seidel that the largest error after one round is at most $q$ times the largest error before.
+++ hint
Subtract the $i$th equation for the solution from the one for the new value $x_i'$.
+++ hint
Induction on $i$. What do you know about the errors of $x_1', \dots, x_{i-1}'$?
+++
Let $d_j$ be the error of the old and $d_j'$ that of the new value of the $j$th unknown, and $d = \max_j|d_j|$. Subtracting the equations gives
$$d_i' = -\frac{1}{a_{ii}}\Bigl(\sum_{j < i}a_{ij}d_j' + \sum_{j > i}a_{ij}d_j\Bigr) .$$
We show $|d_i'| \le qd$ by induction on $i$. Suppose that this holds for all $j < i$. As $q < 1$, these $|d_j'|$ are at most $d$, and so are all $|d_j|$. So
$$|d_i'| \le \frac{1}{|a_{ii}|}\sum_{j \ne i}|a_{ij}|\,d \le qd .$$
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To understand a repetition $x \mapsto Gx + c$, follow the difference from the solution. It is multiplied by $G$ in each round, and $c$ is gone.
- If every round makes the largest error smaller by a fixed factor, the effect of a single mistake fades when the later rounds are exact. When they are rounded, one still comes near the solution, up to a bound that depends on the factor and on the size of the rounding.
- Eigenvalues less than $1$ in absolute value decide what happens in the end. They do not say what happens on the way.
- One can often read a sum of products of numbers between $0$ and $1$ as a chance, and a power of a matrix as a long walk.
:::

## Problems

::problem x.lin.numeric.seidel-rate

:::write long-row proof | How often does a round halve the error?
Let $n \ge 1$. In a row of $n + 2$ places the ends are fixed, and each of the $n$ inner places should be the average of its two neighbours. Show that the vector with the entries $\sin\frac{i\pi}{n+1}$ for $i = 1, \dots, n$ is an eigenvector of the matrix $G$ of Jacobi's method. What is its eigenvalue? What does this say about long rows?
+++ hint
$\sin(s - t) + \sin(s + t) = 2\sin s\cos t$.
+++
Let $t = \frac{\pi}{n+1}$ and $v_i = \sin(it)$. This formula also gives $0$ for $i = 0$ and $i = n + 1$, so at the ends nothing is missing, and
$$\begin{aligned} (Gv)_i &= \tfrac12\bigl(\sin((i - 1)t) + \sin((i + 1)t)\bigr) \\ &= \cos t\,\sin(it) . \end{aligned}$$
So $v$ is an eigenvector with the eigenvalue $\cos\frac{\pi}{n+1}$. An error of this form is multiplied by $\cos t$ in each round. For $n = 1$ this is $0$, and one round is enough.

Let $n \ge 2$. The error is at most half as large as soon as $\cos^kt \le \frac12$, that is, for $k \ge \frac{\log2}{-\log\cos t}$. For small $t$ we have $1 - \cos t = 2\sin^2\frac t2$, and the quotient of this and $\frac{t^2}2$ tends to $1$. The quotient of $-\log\cos t$ and $1 - \cos t$ tends to $1$ too. So for large $n$ one needs about $\frac{2\log2}{t^2} = \frac{2\log2}{\pi^2}(n+1)^2$ rounds, and this grows like $n^2$.
:::
