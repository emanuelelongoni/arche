---
id: dev.top.fixed.eigenvalues.beyond-a-million
title: What do the eigenvalues promise for a map?
status: draft
commission: the reading "what-eigenvalues-promise" of the inquiry "fixed" in docs/proposals/levels
checks: dev.top.fixed.eigenvalues.beyond-a-million/checks/
mathematics: dev.top.fixed.eigenvalues.beyond-a-million/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Repeat the step $(x, y) \mapsto \bigl(\frac x2 + 100y,\ \frac y2\bigr)$, starting at $(0, 1)$:
$$(0, 1),\ \ (100, \tfrac12),\ \ (100, \tfrac14),\ \ (75, \tfrac18),\ \ (50, \tfrac1{16}),\ \dots$$
The matrix of this step has only the eigenvalue $\frac12$. So [in the end everything dies out](/read/dev.ana.ode.stability.worse-before-better), although the first step makes the vector a hundred times as long.

Now add one small term and repeat
$$(x, y) \mapsto \bigl(\tfrac x2 + 100y,\ \tfrac y2 + x^2\bigr) .$$
At $(0, 0)$ the derivative is the same as before. But from $(0, 1)$ the third step leads already beyond a million, and the numbers explode. From $(0, 0.00001)$ the orbit dies out.

:::write guess line
What do the two eigenvalues $\frac12$ still promise for the second step, and what do they not promise?
:::

## One number is not enough

[On the line](/read/dev.top.fixed.multiplier.cosine-key) one number decides: near the fixed point $p$ each step multiplies the error by nearly $f'(p)$. In the plane, or in $\mathbb R^n$, the error is a vector, and near $p$ each step multiplies it by nearly a matrix, the derivative $A = DF(p)$:
$$F(p + v) = p + Av + R(v) , \qquad \frac{|R(v)|}{|v|} \to 0 .$$
Which property of $A$ takes the place of "$|\lambda| < 1$"?

The first idea is: $A$ makes every vector shorter. Then the proof from the line works word for word. But our matrix does not do this. It sends $(0, 1)$ to $(100, \frac12)$. The rest $R(v)$ is small compared with $v$. Is it also small compared with what a hundredfold enlargement does with it later? One would have to follow the whole orbit.

## Another ruler

For a matrix alone, [one can wait until its powers are small](/read/dev.ana.ode.stability.worse-before-better). Here the rest $R$ interferes in every step, so we need a gain in *every* step. The way out is not to change the matrix but to change what *long* means. Give the second coordinate more weight and take
$$|(x, y)|' = \max\bigl(|x|,\ 1000\,|y|\bigr) .$$

:::pause weight
Let $|(x, y)|' \le 1$. How long is the image $\bigl(\frac x2 + 100y, \frac y2\bigr)$ at most, in this new length?
+++
We have $|x| \le 1$ and $|y| \le \frac1{1000}$. So $\bigl|\frac x2 + 100y\bigr| \le \frac12 + \frac1{10} = 0.6$, and $1000\,\bigl|\frac y2\bigr| \le \frac12$. The image has at most the length $0.6$.
:::

In the new ruler every step makes every vector shorter, at least by the factor $0.6$. The start $(0, 1)$ is not short here. It has the length $1000$, and the ruler has known from the beginning what this vector was going to become.

::live top-fixed/box

Is there such a ruler for each matrix with small eigenvalues? Here is an idea that needs no luck. Measure not only the vector but *its whole future*:
$$|v|' = |v| + |Av| + |A^2v| + |A^3v| + \cdots$$

:::write future proof | Measure the whole future
Suppose that this sum is finite for every $v$. Show that $|Av|' \le |v|'$, and that the inequality is strict for $v \ne 0$. Then find a change that gives a fixed factor $s < 1$, if all eigenvalues of $A$ are smaller than $s$ in absolute value.
+++ hint
Which summands does $|Av|'$ have? For the second part look at $\frac1sA$.
+++
$|Av|' = |Av| + |A^2v| + \cdots = |v|' - |v|$. This is less than $|v|'$ if $v \ne 0$. One step removes exactly the first summand.

Now let $D = \frac1sA$. Its eigenvalues have absolute values less than $1$. So [its powers tend to zero](/atom/lin.positive.powers-vanish): in $D^k$ stand sums of terms like $k^j\mu^k$ with an eigenvalue $\mu$, and $\mu^k$ wins against $k^j$. They do so even so fast that the sum $|v|' = \sum_k|D^kv|$ is finite: some power satisfies $|D^Nv| \le \frac12|v|$ for all $v$, and then each block of $N$ summands is at most half of the one before. With this length $|Dv|' \le |v|'$, that is, $|Av|' \le s\,|v|'$.
:::

The sum is at least $|v|$ and at most a fixed multiple of $|v|$. So both rulers agree about what *tends to zero* means, and they differ only by a constant factor $C$.

:::atom top.fixed.fitting-norm | A ruler that fits the matrix
Let $V$ be a real vector space of finite dimension with a norm, let $B : V \to V$ be linear, and let $s > 0$ be larger than the absolute value of every complex eigenvalue of $B$. There are a norm $|\cdot|'$ on $V$ and a number $C \ge 1$ with
$$|Bx|' \le s\,|x|' , \qquad |x| \le |x|' \le C\,|x| .$$
So $|B^kx| \le C\,s^k|x|$ for all $k$.
:::

::drills norm

## The promise

With the right ruler the plane is as easy as the line.

:::write proof-in proof | As on the line
Let $F(0) = 0$, let $F$ be differentiable at $0$ with the derivative $A$, and let all eigenvalues of $A$ be smaller than $s$ in absolute value, where $s < 1$. Show that there are $\delta > 0$ and $C$ with $|F^k(x)| \le C\,s^k|x|$ for $|x| < \delta$.
+++ hint
Take a number $s_0 < s$ that is still larger than all these absolute values. What is left over for the rest $R$?
+++
Choose $s_0 > 0$ with $s_0 < s$ that is still larger than all absolute values of eigenvalues, and a norm with $|Ax|' \le s_0|x|'$. As $\frac{|R(x)|'}{|x|'} \to 0$, there is $r > 0$ with $|R(x)|' \le (s - s_0)|x|'$ for $|x|' < r$. So for these $x$
$$|F(x)|' \le s_0|x|' + (s - s_0)|x|' = s\,|x|' .$$
As $s < 1$, the point $F(x)$ is again closer than $r$ to $0$, and one can go on. So $|F^k(x)|' \le s^k|x|'$, and in the old norm $|F^k(x)| \le |F^k(x)|' \le s^kC|x|$. The condition $|x|' < r$ holds if $|x| < \frac rC = \delta$.
:::

What if one eigenvalue lies outside the unit circle? Then there are directions in which $A$ enlarges, and others in which it need not. Split the space: $V$ for the eigenvalues with $|\mu| > 1$ and $W$ for the others. Each vector is $x = v + w$. In rulers that fit, $A$ makes $v$ at least $a$ times as long, and $w$ at most $b$ times as long, with $1 < b < a$.

[Look at the vectors in which the part $v$ is at least as long as the part $w$][^cone]. They form a double cone around $V$. The step keeps them in the cone, because $v$ grows faster than $w$. The small rest $R$ cannot spoil this as long as one is near $0$. And in the cone $v$ grows by a factor that is larger than one. So whatever starts in the cone, as near to $0$ as you like, must leave the neighbourhood.

[^cone]: ![cone]
  A point of the double cone stays in the cone and moves outwards, as long as it is near.

:::atom top.fixed.eigenvalues | What the eigenvalues promise
Let $F : \mathbb R^n \to \mathbb R^n$ have the fixed point $p$ and be differentiable at $p$, and let $A = DF(p)$. The eigenvalues are complex numbers.

If all of them have an absolute value less than $s$, where $s < 1$, there are $\delta > 0$ and $C \ge 1$ with $|F^k(x) - p| \le C\,s^k|x - p|$ for $|x - p| < \delta$ and all $k$. So $p$ is asymptotically stable.

If one of them has an absolute value greater than $1$, then $p$ is not stable. There is a distance that some orbits reach however near to $p$ they start.

If all of them have an absolute value greater than $1$, then $p$ is repelling.
:::

:::recall guess
This was your guess about the promise. Compare:
:::

They promise that near $(0, 0)$ everything dies out, and even at a geometric rate, after a first growth by a constant factor $C$. They say nothing about how near. For our map from $(0, y)$ with $y = 0.00002$ the orbit still dies out, with $y = 0.00003$ it explodes. The large entry $100$ has nothing to do with *whether* the point attracts, but much to do with *how far*.

If the largest absolute value is exactly $1$, the eigenvalues need not decide, as on the line. Then one has to find [something else to watch](/read/dev.top.fixed.watching.water-in-a-bowl).

::drills decide

## Round trips

On the line [a cycle has one multiplier](/read/dev.top.fixed.multiplier.cosine-key), the product of the slopes. In the plane one multiplies the derivatives, which are matrices. Suppose that at both points of a cycle with two points all eigenvalues are $0$. Smaller they cannot be. So the cycle attracts, one would think.

:::pause zero
Let the derivatives be $A = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 0 \\ 2 & 0 \end{pmatrix}$. What are their eigenvalues, and what are those of $BA$?
+++
$A$ and $B$ have only the eigenvalue $0$, since $A^2 = B^2 = 0$. But $BA = \begin{pmatrix} 0 & 0 \\ 0 & 4 \end{pmatrix}$ has the eigenvalue $4$. The first step doubles $(0, 1)$ and turns it into the direction that the second step doubles again.
:::

There is [a map given by polynomials](/atom/top.fixed.false-cycle-eigenvalues) with such a cycle. So for a round trip the rule is: *multiply first, and then ask for the eigenvalues.*

Eigenvalues promise something about the repetition of *one* matrix. They do not promise that a single step shrinks anything, and so they promise nothing about a mixture of different steps.

::drills round

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If all eigenvalues lie inside the unit circle, everything near comes in, after a possible growth at the beginning.
- One can choose the ruler. In the length that counts the whole future, each step shrinks every vector.
- One eigenvalue outside is enough to spoil stability. The picture is a cone from which nobody turns back.
- Along a cycle multiply the matrices first.
:::

## Problems

:::write small-entries proof | How far does the promise reach?
Let $F(x, y) = \bigl(\frac x2 + 100y,\ \frac y2 + x^2\bigr)$. Use the length $\max(|x|, 1000|y|)$ to show that every orbit that starts with $|x| \le 0.0004$ and $|y| \le 0.0000004$ tends to $(0, 0)$.
+++ hint
If the length of the point is at most $m$, how large is the second coordinate of its image at most?
+++
Let $m$ be the length of $(x, y)$, with $m \le 0.0004$. The first coordinate of the image is at most $\frac m2 + \frac{100\,m}{1000} = 0.6\,m$. For the second one $1000\,\bigl|\frac y2 + x^2\bigr| \le \frac m2 + 1000\,m^2 \le \frac m2 + 0.4\,m = 0.9\,m$. So each step multiplies the length by at most $0.9$, and the length stays below $0.0004$. After $k$ steps it is at most $0.9^k \cdot 0.0004$.
:::

:::write rotation proof | A spiral
Let $a$ and $b$ be real numbers and $F(x, y) = (ax - by + x^2,\ bx + ay - xy)$. For which $a$ and $b$ do the eigenvalues promise that $(0, 0)$ is asymptotically stable, and for which that it is not stable? What does the linear part do with a point?
+++ hint
Read $(x, y)$ as the complex number $x + iy$.
+++
The derivative at $(0, 0)$ is $\begin{pmatrix} a & -b \\ b & a \end{pmatrix}$, with the eigenvalues $a \pm ib$ of the absolute value $\sqrt{a^2 + b^2}$. So the point is asymptotically stable for $a^2 + b^2 < 1$, and for $a^2 + b^2 > 1$ it is even repelling, since both eigenvalues lie outside the unit circle. The linear part multiplies $x + iy$ by $a + ib$: it turns by the angle of this number and stretches by $\sqrt{a^2 + b^2}$. The orbits near $(0, 0)$ are nearly spirals. For $a^2 + b^2 = 1$ the eigenvalues say nothing.
:::

:::write triangular proof | One after the other
Let $F(x, y) = \bigl(f(x),\ g(x, y)\bigr)$ be differentiable at $(0, 0)$ with $F(0, 0) = (0, 0)$. Show that one needs only two numbers to apply the theorem, and say which. Where does the size of $\frac{\partial g}{\partial x}$ enter?
+++ hint
What is the form of the matrix?
+++
The derivative is $\begin{pmatrix} f'(0) & 0 \\ \ast & \frac{\partial g}{\partial y}(0, 0) \end{pmatrix}$. Its eigenvalues are the numbers on the diagonal, $f'(0)$ and $\frac{\partial g}{\partial y}(0, 0)$. The entry $\ast = \frac{\partial g}{\partial x}(0, 0)$ does not change them. It enters only into the constant $C$ and into the size of the neighbourhood.
:::

::problem x.top.fixed.last-years-food
