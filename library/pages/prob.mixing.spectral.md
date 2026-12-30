---
id: prob.mixing.spectral
status: draft
reading:
  - id: dev.prob.chains.slowest.last-memory
    says: Waves on a ring, and which of them is forgotten last.
  - id: dev.prob.chains.backwards.two-dogs
    says: What it means that a walk is in balance.
says: |-
  *In a walk that is in balance each eigenfunction is a memory that fades like $\lambda^t$.* The slowest one decides the time. If $\lambda$ is the greatest absolute value of an eigenvalue apart from one $1$, the time is about $\frac1{1 - \lambda}$, up to a logarithm.
needs: 'Balance between every two states, $\pi_xp_{xy} = \pi_yp_{yx}$, the distance of two distributions, and that a symmetric operator has an orthonormal basis of eigenvectors.'
techniques:
  - name: Test with one function
    says: 'A function that is only multiplied by a number in each step bounds the time from below.'
  - name: Go from sums of absolute values to sums of squares
    says: 'By the inequality of Cauchy and Schwarz the distance is bounded by a sum of squares. The squares can be calculated, because the eigenfunctions are orthogonal.'
neighbours:
  same:
    items:
      - atom: prob.chains.reversible
        name: The formula for the powers
        says: 'It writes each entry of $P^t$ as a sum over the eigenfunctions.'
  stronger:
    items:
      - atom: prob.mixing.hypercube
        name: Switches
        says: 'Here all eigenvalues together give the time without a superfluous factor.'
  weaker:
    items:
      - atom: ana.finfourier.random-walk
        name: A walk on a ring
        says: 'The eigenfunctions are waves, and everything can be calculated.'
  elsewhere:
    items:
      - atom: prob.mixing.conductance
        name: Narrow doors
        how: the same number, seen in the network
        says: 'The second eigenvalue is near to $1$ exactly if there is a narrow door between two parts.'
  confused:
    items:
      - atom: prob.mixing.time
        name: The mixing time
        says: 'It is the time after which the distance is at most $\frac14$. The relaxation time is a number made from an eigenvalue. The two can differ by a logarithm.'
  next:
    items:
      - atom: prob.mixing.path-coupling
        name: Without eigenvalues
        says: 'For most large sets nobody knows the eigenvalues. Two walkers from neighbouring states can still give a bound.'
---

## What an eigenvalue tells

A symmetric matrix of chances has its eigenvalues between $-1$ and $1$. The same holds for every walk that is in balance. Where such a number lies says what kind of memory it is.

| Eigenvalue | The memory | An example |
|---|---|---|
| $1$, a second time | it never fades | two cities without a street between them |
| near to $1$ | on which side of a narrow door one began | the king on a chessboard, $0.93$ |
| $0$ | it is gone after one step | a card that is drawn anew each time |
| near to $-1$ | nearly "even or odd" | a ring with $101$ places |
| $-1$ | "even or odd", for ever | the knight on a chessboard |

So one must look at both ends. The number $1 - \lambda_2$, made from the second largest eigenvalue, is not enough.

::drills which

## The distance and the way back

The theorem uses only the largest $|\lambda_j|$ and the smallest share $\pi_x$. It is easy to use, and often it promises much less than what is true. There is a better bound that needs no eigenvalues at all. *It asks only for the chance to be back.*

:::claim back | How far one still is, seen from the start
Let a walk be in balance with $\pi$, and let all $\pi_x$ be positive. Let $d$ be the distance between $\pi$ and the distribution after $t$ steps from $x$. Then
$$4d^2 \le \frac{(P^{2t})_{xx}}{\pi_x} - 1 .$$
+++
Write $u_y = (P^t)_{xy}$. The distance is $d = \frac12\sum_y|u_y - \pi_y|$. By the inequality of Cauchy and Schwarz
$$4d^2 = \Bigl(\sum_y\sqrt{\pi_y}\cdot\frac{|u_y - \pi_y|}{\sqrt{\pi_y}}\Bigr)^2 \le \sum_y\pi_y\cdot\sum_y\frac{(u_y - \pi_y)^2}{\pi_y} .$$
The first sum is $1$. In the second one the square gives $\sum_y\frac{u_y^2}{\pi_y} - 2\sum_yu_y + \sum_y\pi_y$, and this is $\sum_y\frac{u_y^2}{\pi_y} - 1$.

Balance also holds for the powers, $\pi_x(P^t)_{xy} = \pi_y(P^t)_{yx}$. So $\frac{u_y}{\pi_y} = \frac{(P^t)_{yx}}{\pi_x}$, and
$$\sum_y\frac{u_y^2}{\pi_y} = \frac1{\pi_x}\sum_y(P^t)_{xy}(P^t)_{yx} = \frac{(P^{2t})_{xx}}{\pi_x} .$$
:::

*If after $2t$ steps one is back with nearly the right chance, then after $t$ steps the whole distribution is nearly right.* One place says something about all places. Balance makes this possible: the way to $y$ and the way back from $y$ can be put together.

With the eigenfunctions the right side is $\sum_{j \ge 2}\lambda_j^{2t}f_j(x)^2$. If all places look alike, it is the same for all $x$, and so it is the mean over all $x$. As $f_j$ has the length $1$, one gets
$$4d^2 \le \lambda_2^{2t} + \cdots + \lambda_n^{2t} .$$

## What the better bound is worth

:::note
![three-bounds]
*A hundred switches.* The distance (green), the bound of the claim with all eigenvalues (brown) and with the largest one only (dashed). To the right the number of steps. At each mark there are ten times as many.
:::

There are $100$ switches. In each step one of them is chosen by chance and set by the toss of a coin. The eigenvalues are $1 - \frac k{100}$, each of them $\binom{100}k$ times. When is the distance at most $0.01$?

| Walk | by the theorem | by the claim, with $\lambda$ alone | with all eigenvalues | in truth |
|---|---|---|---|---|
| $100$ switches | $7392$ steps | $3838$ | $619$ | $596$ |
| a ring with $101$ places | $19\,062$ steps | $12\,845$ | $8802$ | $8585$ |

For the third column each $\lambda_j^{2t}$ is replaced by $\lambda^{2t}$, so that the right side of the claim is $\lambda^{2t}\bigl(\frac1{\pi_x} - 1\bigr)$. The last two columns come from a computer.

With $\lambda$ alone one pays as if all $2^{100} - 1$ memories of the switches were as slow as the slowest one. But only $100$ of them are, one for each switch. The others fade much faster.

*So the largest eigenvalue says how fast the end goes, and all eigenvalues together say when the end begins.*

::drills bounds

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write even proof | When is minus one an eigenvalue?
Consider an irreducible walk on finitely many places. Show that $-1$ is an eigenvalue exactly if the places can be divided into two classes such that each step leads from one class to the other. (Balance is not needed.)
+++ hint
Take a function with $Pf = -f$, and a place where $|f|$ is largest.
+++
*If there are two such classes,* let $f$ be $1$ on one and $-1$ on the other. One step later the value has the other sign. So $Pf = -f$.

*Let $Pf = -f$ with $f \ne 0$.* As $P$ is real, we may take the real or the imaginary part, so let $f$ be real. Let $M$ be the largest value of $|f|$, taken at $x$, say $f(x) = M$ (otherwise take $-f$). The average of $f$ one step later is $-M$, and no value is below $-M$. So *all* places that can follow on $x$ have the value $-M$. In the same way all places that can follow on these have the value $M$, and so on. As every place can be reached from $x$, there are only the values $M$ and $-M$, and each step changes the sign. These are the two classes.
:::

:::write rest proof | Whoever never rests
A walk on $n \ge 2$ places is in balance with $\pi$, all $\pi_x$ are positive, and $p_{xx} = 0$ for all $x$. Let $\lambda$ be the greatest $|\lambda_j|$ with $j \ge 2$. Show that $\lambda \ge \frac1{n-1}$. For which walks does equality hold?
+++ hint
The trace is the sum of the eigenvalues. If all $\lambda_j$ with $j \ge 2$ are equal, one knows the whole matrix.
+++
The trace is $0$, so the $n - 1$ numbers $\lambda_2, \ldots, \lambda_n$ have the sum $-1$. So the sum of their absolute values is at least $1$, and one of them is at least $\frac1{n-1}$.

Equality holds only if all of them are equal to $-\frac1{n-1}$. Then $P$ is the identity on the functions with the eigenvalue $1$, and $-\frac1{n-1}$ on the functions $f$ with $\sum\pi_xf(x) = 0$. Let $\Pi$ be the matrix with the row $\pi$ in each line. It keeps the constant functions and sends the others to $0$. So
$$P = \Pi - \frac1{n-1}(I - \Pi) = \frac{n\Pi - I}{n - 1} .$$
From $p_{xx} = 0$ we get $\pi_x = \frac1n$, and then $p_{xy} = \frac1{n-1}$ for $x \ne y$. *So it is only the walk that goes to each of the other places with the same chance.* And this walk has these eigenvalues.
:::

:::write crowd proof | A crowd of walkers
A walk is in balance with $\pi$, and all $\pi_x$ are positive. Now $k$ walkers move at the same time, each by this rule and independently of the others. Let $s$ be the number $\frac{(P^{2t})_{xx}}{\pi_x} - 1$ for one walker who began at $x$. Show that for $k$ walkers who all began at $x$ the distance of the whole crowd from equilibrium satisfies $4d^2 \le (1 + s)^k - 1$. What does this say about the time for a million walkers?
+++ hint
Use the claim for the walk of the whole crowd. What is its chance to be back?
+++
A state of the crowd is a list of $k$ places. In equilibrium its chance is the product of the $\pi$ of these places, and the chances of a step are products, too. So the walk of the crowd is in balance. The chance that all are back after $2t$ steps is the $k$-th power of the chance for one, and the share of the start is $\pi_x^k$. So the quotient is $(1 + s)^k$, and the claim gives the bound.

We have $(1 + s)^k \le e^{ks}$. So it is enough that $s$ is small compared with $\frac1k$. If $\lambda < 1$, then $s$ is at most a constant times $\lambda^{2t}$. So for a million walkers one needs about $\frac{\log10^6}{2(1 - \lambda)}$ steps more than for one, about seven times $\frac1{1 - \lambda}$. *The time grows only like the logarithm of their number.*
:::
