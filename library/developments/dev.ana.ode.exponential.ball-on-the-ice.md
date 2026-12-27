---
id: dev.ana.ode.exponential.ball-on-the-ice
title: How is a linear law of change solved?
status: draft
commission: the reading "how-linear-law-change-solved" of the inquiry "exponential" in docs/proposals/levels (issue 1651)
checks: dev.ana.ode.exponential.ball-on-the-ice/checks/
mathematics: dev.ana.ode.exponential.ball-on-the-ice/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

[Three motions][^three].

Money in a bank that pays at every moment grows faster and faster. A horse on a carousel comes back again and again. A ball rolls over ice, and in each second it goes the same way as in the second before.

One and the same formula describes all three: $e^{tA}x_0$. For the money $A$ is a number. For the horse $A$ is a quarter turn, and [the exponential of a quarter turn is a turn](/read/dev.ana.operators.exponential.carousel). For the ball take its place $x$ and its velocity $v$. The place changes with the velocity, and the velocity does not change:

$$x' = v, \qquad v' = 0 .$$

This too is a law $u' = Au$, with $u = (x, v)$. So its solution is an exponential. But a rolling ball does not grow exponentially, and it does not turn. Where is the $e$ in the ball on the ice?

[^three]: ![laws]
  At each place the arrow of the change: every number grows in proportion to itself, a turn, and the ball. For the ball the place is drawn to the right and the velocity upwards.

:::write guess line | Write your guess
Which functions of $t$ can occur in the solutions of a law $u' = Au$ with finitely many numbers? Write down all kinds that you expect.
:::

## The series stops

Let $A$ be a square matrix of complex numbers. We know that $e^{tA} = 1 + tA + \frac{t^2}2A^2 + \cdots$ converges and that it solves the law.

:::atom ana.ode.exponential | The exponential of a matrix
Let $A$ be a complex $n$ by $n$ matrix.

(a) $\frac d{dt}e^{tA} = Ae^{tA} = e^{tA}A$ for real $t$.

(b) For each $x_0$ in $\mathbb{C}^n$ and each real $t_0$ the function $x(t) = e^{(t - t_0)A}x_0$ is the only differentiable function on $\mathbb{R}$ with $x' = Ax$ and $x(t_0) = x_0$.

(c) If $AB = BA$, then $e^{A + B} = e^Ae^B$. So $e^A$ is invertible, with the inverse $e^{-A}$.

(d) $e^{SAS^{-1}} = Se^AS^{-1}$ for every invertible matrix $S$.
:::

:::aloud
$e^{(t - t_0)A}x_0$ | e to the t minus t nought, times A, applied to x nought
$Se^AS^{-1}$ | S, e to the A, S inverse
:::

(The proofs are [on the page with the carousel](/read/dev.ana.operators.exponential.carousel). If $A$ and $B$ do not commute, (c) can fail. Part (d) one sees term by term, because $(SAS^{-1})^k = SA^kS^{-1}$.)

This is a complete answer, and still one does not see much in it. What does the motion look like? To see it, one must add up the series.

:::pause
Do it for the ball: $N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. What is $e^{tN}$? Is it right?
+++
$N^2 = 0$. So the series stops after two terms:

$$e^{tN} = 1 + tN = \begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix} .$$

From $(x, v)$ the ball comes to $(x + tv, v)$ in the time $t$. This is right: the place changes by velocity times time.
:::

An operator $N$ with a power that is $0$ is called *nilpotent*. For it $e^{tN}$ is a polynomial in $t$. That is one answer to our question: the series of the ball is so short that nothing exponential can be seen. The other answer is that the $e$ is there, but it is $e^{0t} = 1$. We shall see it when we give the ball an eigenvalue.

## A number and something nilpotent

If $A$ has a basis of eigenvectors, everything is easy. Along an eigenvector with $Av = \lambda v$ the law is $x' = \lambda x$, and

$$e^{tA}v = e^{\lambda t}v .$$

For a complex number $\lambda = \alpha + i\beta$ this is $e^{\alpha t}(\cos\beta t + i\sin\beta t)$: the real part makes it grow or die, and the imaginary part turns it.

But the ball has only one line of eigenvectors, the line $v = 0$. So eigenvectors are not enough. What do we do with a vector that is not an eigenvector, but only nearly one? Suppose that not $A - \lambda$, but some power $(A - \lambda)^m$ sends $v$ to $0$.

:::pause
Write $A = \lambda + (A - \lambda)$. The number $\lambda$ commutes with everything. Use this to calculate $e^{tA}v$.
+++
$e^{tA} = e^{\lambda t}\,e^{t(A - \lambda)}$, and applied to $v$ the second series stops:

$$\begin{aligned} e^{tA}v = e^{\lambda t}\Bigl(v &+ t(A - \lambda)v + \cdots \\ &+ \frac{t^{m - 1}}{(m - 1)!}(A - \lambda)^{m - 1}v\Bigr) . \end{aligned}$$
:::

This is nearly everything. For over the complex numbers [every vector is a sum of such vectors][^primary], one for each eigenvalue. *So there is a recipe: split the starting vector, let each part move by itself, and add.*

[^primary]: On $\mathbb{C}^n$ let $(t - \lambda_1)^{m_1}\cdots(t - \lambda_r)^{m_r}$ be a polynomial that gives $0$ at $A$, with different $\lambda_i$. Then the space is the direct sum of the kernels of the $(A - \lambda_i)^{m_i}$. [How do the factors of a polynomial split a space?](/read/dev.lin.canonical.primary.four-derivatives)

For size two one need not even split. If the matrix has one eigenvalue $\lambda$ only, then [$(A - \lambda)^2 = 0$][^hamilton], and if it has two, $\lambda$ and $\mu$, then $P = \frac{A - \mu}{\lambda - \mu}$ is $1$ on the first line of eigenvectors and $0$ on the second. So

$$\begin{aligned} e^{tA} &= e^{\lambda t}\bigl(1 + t(A - \lambda)\bigr), \\ e^{tA} &= e^{\lambda t}P + e^{\mu t}(1 - P) \end{aligned}$$

in the two cases.

[^hamilton]: A matrix satisfies its own characteristic polynomial, and here this is $(t - \lambda)^2$. [Why does an operator satisfy its own polynomial?](/read/dev.lin.annihilate.own.four-zeros)

:::pause
Two rooms exchange heat, and each also loses heat to the street: $x' = -2x + y$ and $y' = x - 2y$, if the street has the temperature $0$. At the beginning the first room has $20$ degrees and the second $0$. Find both temperatures at the time $t$. What do you see after a long time?
+++
The matrix has the eigenvector $(1, 1)$ with $-1$ and the eigenvector $(1, -1)$ with $-3$. Split the start: $(20, 0) = 10(1, 1) + 10(1, -1)$. So

$$\begin{aligned} x &= 10e^{-t} + 10e^{-3t}, \\ y &= 10e^{-t} - 10e^{-3t} . \end{aligned}$$

The difference of the two rooms dies out much faster than their mean. After some time both are nearly equally warm, and they cool down together.
:::

::drills solve

:::recall guess
Now we can say which functions occur. This was your list:
:::

*In every solution stand only sums of functions $t^ke^{\lambda t}$*, where $\lambda$ is an eigenvalue and $k$ is smaller than the size of the matrix. In real terms these are $t^ke^{\alpha t}\cos\beta t$ and $t^ke^{\alpha t}\sin\beta t$. No $\frac1t$ can occur, no $\sqrt t$, no $e^{t^2}$, and no end after a finite time. If you see one of these in nature, the law was not linear, or it changed with time, or there were infinitely many numbers.

::live ana-ode/own-law

## What the exponential keeps

The splitting can be said for the whole operator at once. Let $D$ be the operator that is $\lambda$ on the part that belongs to $\lambda$. Then $T = D + N$ with a nilpotent $N$, and the two commute.

:::atom lin.further.exponential-parts | The two parts of the exponential
Let $T$ be an operator on a complex vector space of finite dimension, and let $T = D + N$ with $DN = ND$, $D$ diagonalisable and $N$ nilpotent.

(a) The splitting of $e^T$ into a diagonalisable and a nilpotent part that commute is $e^T = e^D + e^D(e^N - 1)$.

(b) $T$ is diagonalisable if and only if $e^T$ is.

(c) For $\mu \ne 0$ and $m \ge 1$ the number of Jordan blocks of $e^T$ of size $m$ for $\mu$ is the number of all Jordan blocks of $T$ of size $m$ for eigenvalues $\lambda$ with $e^\lambda = \mu$.
:::

The reason is one line: $e^N - 1 = N\bigl(1 + \frac N2 + \frac{N^2}6 + \cdots\bigr)$, and the second factor is $1$ plus something nilpotent, so it is [invertible](/read/dev.lin.annihilate.nilpotent.hundredth-power). So $e^N - 1$ is $0$ only if $N$ is. More is true. On the part of $\lambda$ the operator $e^T - e^\lambda$ is $N$ times an invertible operator that commutes with $N$. So $(e^T - e^\lambda)^k$ has the same kernel there as $N^k$, for every $k$, and [the dimensions of these kernels count the blocks of each size](/read/dev.lin.canonical.jordan.one-tiny-entry).

So whoever knows the whole map $e^T$, that is where every start has gone after one unit of time, still knows the sizes of the blocks. What they do not know is how often everything has turned in between, because $e^{\lambda + 2\pi i} = e^\lambda$. Two different eigenvalues of $T$ can even become one for $e^T$, and then their parts can no longer be told apart. This becomes a question of its own: [Can every movement be stopped half way?](/read/dev.ana.ode.logarithm.wheels-that-turn-back)

## A cloud of balls

Now let not one point move, but a whole set. Take many balls on the ice with different places and velocities, so that in the plane of place and velocity they fill a square. After the time $t$ the fast ones have gone far. The square has become a slanted parallelogram, longer and longer, thinner and thinner. What happens to its area?

:::pause
And for the carousel? And if two numbers grow, one like $e^t$ and the other like $e^{-t}$?
+++
In all three cases it stays the same. The determinants of $e^{tA}$ are

$$\begin{aligned} &\begin{vmatrix} 1 & t \\ 0 & 1 \end{vmatrix} = 1, \qquad \cos^2t + \sin^2t = 1, \\ &e^t \cdot e^{-t} = 1 . \end{aligned}$$
:::

[The determinant is the factor for areas and volumes](/read/dev.lin.det.maps.same-factor). There is a formula for it that needs no solution at all.

:::atom ana.ode.determinant | Volume and trace
For every complex $n$ by $n$ matrix $A$

$$\det e^A = e^{\operatorname{tr}A} .$$
:::

:::aloud
$\det e^A = e^{\operatorname{tr}A}$ | the determinant of e to the A is e to the trace of A
:::

Look at a very short time $h$. Then $e^{hA}$ is nearly $1 + hA$, and [for a map so close to $1$ the percents add](/read/dev.ana.linearise.determinant.percents-add): the determinant is nearly $1 + h\operatorname{tr}A$. All that goes on between different coordinates is too small to be seen.

:::write determinant short | From a moment to all times
Let $d(t) = \det e^{tA}$. The slope of $d$ at $0$ is $\operatorname{tr}A$. Find $d(t)$ for all $t$.
+++ hint
What is $d(t + h)$?
+++
$e^{(t + h)A} = e^{tA}e^{hA}$, so $d(t + h) = d(t)\,d(h)$. So the slope at $t$ is $d'(t) = d(t)\operatorname{tr}A$. This is the law of the bank. With $d(0) = 1$ it gives $d(t) = e^{t\operatorname{tr}A}$.
:::

For a real matrix $A$ the number $e^{t\operatorname{tr}A}$ is the factor by which $e^{tA}$ changes volumes. *The trace of a real law is the relative rate at which volume grows*, everywhere and at all times: in a short time $h$ about the part $h\operatorname{tr}A$ is added. (With eigenvalues there is a second proof: the determinant is the product of all $e^{\lambda_i}$, and the trace is the sum of all $\lambda_i$, both counted with multiplicity.)

::drills volume

::live ana-ode/own-law show=cloud

:::write whole-proof proof | All solutions
Let $A$ be a complex $n$ by $n$ matrix. Prove without looking back that each component of each solution of $x' = Ax$ is a sum of functions $c\,t^ke^{\lambda t}$ with constants $c$, eigenvalues $\lambda$ of $A$ and $k < n$. You may use that $e^{tA}x_0$ is the solution, that $e^{B + C} = e^Be^C$ if $B$ and $C$ commute, and that every vector is a sum of vectors $v$ with $(A - \lambda)^nv = 0$ for eigenvalues $\lambda$.
+++ hint
Let $(A - \lambda)^nv = 0$ and write $tA = \lambda t + t(A - \lambda)$.
+++
Let $x(t) = e^{tA}x_0$ and $x_0 = v_1 + \cdots + v_r$ with $(A - \lambda_i)^nv_i = 0$ for eigenvalues $\lambda_i$. Then $x(t)$ is the sum of the $e^{tA}v_i$. As $\lambda_i$ commutes with $A - \lambda_i$,

$$\begin{aligned} e^{tA}v_i &= e^{\lambda_it}e^{t(A - \lambda_i)}v_i \\ &= e^{\lambda_it}\sum_{k = 0}^{n - 1}\frac{t^k}{k!}(A - \lambda_i)^kv_i . \end{aligned}$$

The series stops, because all later terms contain $(A - \lambda_i)^nv_i = 0$. The vectors $\frac1{k!}(A - \lambda_i)^kv_i$ are constant, and their components are the constants $c$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $e^{tA}x_0$ is the solution. To see it, split $x_0$ into parts that are killed by powers of $A - \lambda$. On such a part the series stops, up to the factor $e^{\lambda t}$.
- In finite dimension only functions $t^ke^{\lambda t}$ and their sums occur. The ball on the ice is the case $\lambda = 0$, $k \le 1$.
- For size two: $e^{\lambda t}(1 + t(A - \lambda))$ for one eigenvalue, and $e^{\lambda t}P + e^{\mu t}(1 - P)$ for two.
- $\det e^{tA} = e^{t\operatorname{tr}A}$. For real $A$ this is the factor for volumes, and one knows it without solving anything.
:::

## Problems

:::write no-loss proof | Nothing is lost
Three boxes hold together one litre of water. In every moment water flows from box $j$ to box $i$ at the rate $a_{ij} \ge 0$ times the content of box $j$, for $i \ne j$. So $x' = Ax$ with $a_{jj} = -\sum_{i \ne j}a_{ij}$.

(a) Prove from the law that the total content does not change.

(b) Show that no entry of $e^{tA}$ is negative for $t \ge 0$. Write $A = B - c$ with a number $c$ and a matrix $B$ without negative entries.

(c) What do the columns of $e^{tA}$ mean?

(d) Show that $0$ is an eigenvalue of $A$. What does this say about the water?
+++ hint
(a) What is $(1, 1, 1)A$? (b) $e^{tA} = e^{-ct}e^{tB}$. (d) A matrix and its transpose have the same eigenvalues.
+++
(a) The columns of $A$ have the sum $0$, that is $(1, 1, 1)A = 0$. So the slope of $x_1 + x_2 + x_3 = (1, 1, 1)x$ is $(1, 1, 1)Ax = 0$.

(b) Let $c$ be so large that all entries of $B = A + c$ are at least $0$. The number $c$ commutes with $B$. So $e^{tA} = e^{-ct}e^{tB}$. In the series of $e^{tB}$ all terms have entries that are at least $0$.

(c) The column $j$ is $e^{tA}e_j$, the distribution at the time $t$ if all the water was in box $j$ at the beginning. By (a) and (b) its entries are at least $0$ and have the sum $1$. One can also read them as chances for a single drop.

(d) $(1, 1, 1)A = 0$ says that $A^{\mathsf T}$ has the eigenvalue $0$. So $\det A = 0$, and there is $w \ne 0$ with $Aw = 0$. As $A$ is real, we can take $w$ real. It may have negative entries, but then we replace each entry by its absolute value and call the result $|w|$. With $B$ and $c$ from (b) we have $Bw = cw$, so in every entry $B|w|$ is at least $|Bw| = c|w|$. But all columns of $B$ have the sum $c$, so $B|w|$ and $c|w|$ have the same total. So they are equal, and $A|w| = 0$. Divide $|w|$ by its total: this content of one litre does not change. *So there is a distribution of the water that looks the same for ever, although everything flows.*
:::

:::write periods proof | When does everything come back?
Let $A$ be a complex $n$ by $n$ matrix.

(a) Suppose that $e^{TA} = 1$ for some $T > 0$. Show that $A$ is diagonalisable. What are its eigenvalues?

(b) Show the converse: if $A$ is diagonalisable and all its eigenvalues are of the form $\frac{2\pi i}Tk$ with integers $k$, then $e^{TA} = 1$.

(c) Two swings that do not influence each other swing with $x'' = -x$ and $y'' = -2y$. Does the whole ever come back exactly to its beginning, for every beginning?
+++ hint
(a) Use (b) of "The two parts of the exponential". (c) What would the periods have to satisfy?
+++
(a) $1$ is diagonalisable, so $TA$ is, by the theorem, and $A$ too. If $Av = \lambda v$ with $v \ne 0$, then $v = e^{TA}v = e^{T\lambda}v$. So $T\lambda = 2\pi ik$ with an integer $k$.

(b) In a basis of eigenvectors $e^{TA}$ is diagonal with the entries $e^{2\pi ik} = 1$.

(c) No. The four numbers $x, x', y, y'$ obey a linear law with the eigenvalues $\pm i$ and $\pm\sqrt2\,i$. If everything came back after the time $T > 0$, then $T = 2\pi k$ and $\sqrt2\,T = 2\pi l$ with integers $k, l$, and $k \ne 0$. Then $\sqrt2 = \frac lk$, which is impossible. *Each of the two swings has a period, but no time is a period for both.*
:::
