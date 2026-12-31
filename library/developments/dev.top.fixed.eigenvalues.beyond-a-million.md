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
The matrix of this step has only the eigenvalue $\frac12$. So [in the end everything dies out](/read/dev.ana.ode.stability.worse-before-better), although the first step makes the vector more than a hundred times as long.

Now add one small term and repeat
$$(x, y) \mapsto \bigl(\tfrac x2 + 100y,\ \tfrac y2 + x^2\bigr) .$$
At $(0, 0)$ the derivative is the same as before. But from $(0, 1)$ the third step leads already beyond a million, and the numbers grow beyond every bound. From $(0, 0.00001)$ the orbit dies out. [Both can be proved][^scaled].

[^scaled]: Let $X = 400x$ and $Y = 80000y$. In these numbers the step is $(X, Y) \mapsto \bigl(\frac{X + Y}2, \frac{Y + X^2}2\bigr)$. If no number is negative, larger numbers give larger images. From $(0, y)$ the first image has $X = Y = t$ with $t = 40000y$, and the second is $\bigl(t, \frac{t + t^2}2\bigr)$. For $0 < t < 1$ this is not larger than $(t, t)$ in either coordinate, so from there on both coordinates never grow. For $t > 1$ they never fall. If they stay bounded, they tend to a point that the step does not move, and in this quarter of the plane these are only $(0, 0)$ and $(1, 1)$. So for $0 \le t < 1$ the orbit tends to $(0, 0)$, and for $t > 1$ it is unbounded. Here $t = 0.4$ and $t = 40000$.

:::write guess line
What do the two eigenvalues $\frac12$ still promise for the second step, and what do they not promise?
:::

## One number is not enough

[On the line](/read/dev.top.fixed.multiplier.cosine-key) one number decides, unless its size is exactly $1$: near the fixed point $p$ each step multiplies the error by nearly $f'(p)$. In the plane, or in $\mathbb R^n$, the error is a vector, and near $p$ each step multiplies it by nearly a matrix, the derivative $A = DF(p)$:
$$F(p + v) = p + Av + R(v) , \qquad \frac{|R(v)|}{|v|} \to 0 .$$
Which property of $A$ takes the place of "$|\lambda| < 1$"?

The first idea is: $A$ makes every vector other than $0$ shorter. Then [there is one factor $q < 1$ for all vectors][^factor], and the proof from the line works with $q$ in place of $|f'(p)|$. But our matrix does not do this. It sends $(0, 1)$ to $(100, \frac12)$. The rest $R(v)$ is small compared with $v$. Is it also small compared with what a hundredfold enlargement does with it later? One would have to follow the orbit over many steps.

[^factor]: For $n = 0$ take $q = 0$. Otherwise the vectors of the length $1$ in $\mathbb R^n$ form a compact set that is not empty. The continuous function $|Av|$ has a greatest value $q$ there, and $q < 1$. So $|Av| \le q\,|v|$ for all $v$.

## Another ruler

For a matrix alone, [one can wait until its powers are small](/read/dev.ana.ode.stability.worse-before-better). Here the rest $R$ interferes in every step. One could take many steps together and control what happens in between. It is simpler to have a gain in *every* step. For this one does not change the matrix but what *long* means. Give the second coordinate more weight and take
$$|(x, y)|' = \max\bigl(|x|,\ 1000\,|y|\bigr) .$$

:::pause weight
Let $|(x, y)|' \le 1$. How long is the image $\bigl(\frac x2 + 100y, \frac y2\bigr)$ at most, in this new length?
+++
We have $|x| \le 1$ and $|y| \le \frac1{1000}$. So $\bigl|\frac x2 + 100y\bigr| \le \frac12 + \frac1{10} = 0.6$, and $1000\,\bigl|\frac y2\bigr| \le \frac12$. The image has at most the length $0.6$.
:::

In the new ruler the image of a vector has at most $0.6$ times the length of the vector. The start $(0, 1)$ is not short here. It has the length $1000$, and the ruler has known from the beginning what this vector was going to become.

::live top-fixed/box

Is there such a ruler for each matrix with small eigenvalues? Here is an idea that needs no luck. Measure not only the vector but *its whole future*:
$$|v|' = |v| + |Av| + |A^2v| + |A^3v| + \cdots$$

:::write future proof | Measure the whole future
Suppose that this sum is finite for every $v$. Show that $|Av|' \le |v|'$, and that the inequality is strict for $v \ne 0$. Now let $0 < s < 1$, and let all eigenvalues of $A$ be smaller than $s$ in absolute value. Find a change that gives the fixed factor $s$.
+++ hint
Which summands does $|Av|'$ have? For the second part look at $\frac1sA$.
+++
$|Av|' = |Av| + |A^2v| + \cdots = |v|' - |v|$. This is less than $|v|'$ if $v \ne 0$. One step removes exactly the first summand.

Now let $D = \frac1sA$. Its eigenvalues have absolute values less than $1$. So [its powers tend to zero](/atom/lin.positive.powers-vanish): an eigenvalue $\mu \ne 0$ contributes terms like $k^j\mu^k$ to $D^k$, and $\mu^k$ wins against $k^j$. What belongs to the eigenvalue $0$ is exactly zero from some power on. They do so even so fast that the sum $|v|' = \sum_k|D^kv|$ is finite: some power satisfies $|D^Nv| \le \frac12|v|$ for all $v$, and then each block of $N$ summands is at most half of the one before. With this length $|Dv|' = |v|' - |v| \le |v|'$, that is, $|Av|' = s\,(|v|' - |v|) \le s\,|v|'$.
:::

The sum is at least $|v|$ and at most a fixed multiple of $|v|$. So both rulers agree about what *tends to zero* means, and for every $v \ne 0$ the quotient of the two lengths lies between $1$ and a constant $C$.

:::atom top.fixed.fitting-norm | A ruler that fits the matrix
Let $V$ be a real vector space of finite dimension with a norm, let $B : V \to V$ be linear, and let $s > 0$ be larger than the absolute value of every complex eigenvalue of $B$. There are a norm $|\cdot|'$ on $V$ and a number $C \ge 1$ with
$$|Bx|' \le s\,|x|' , \qquad |x| \le |x|' \le C\,|x| .$$
So $|B^kx| \le C\,s^k|x|$ for all $k$.
:::

::drills norm

## The promise

With the right ruler the plane is as easy as the line.

:::write proof-in proof | As on the line
Let $F(0) = 0$, let $F$ be differentiable at $0$ with the derivative $A$, and let all eigenvalues of $A$ be smaller than $s$ in absolute value, where $0 < s < 1$. Show that there are $\delta > 0$ and $C$ with $|F^k(x)| \le C\,s^k|x|$ for $|x| < \delta$.
+++ hint
Take a number $s_0 < s$ that is still larger than all these absolute values. What is left over for the rest $R$?
+++
Choose $s_0 > 0$ with $s_0 < s$ that is still larger than all absolute values of eigenvalues, and a norm with $|Ax|' \le s_0|x|'$. As $\frac{|R(x)|'}{|x|'} \to 0$, there is $r > 0$ with $|R(x)|' \le (s - s_0)|x|'$ for $|x|' < r$. So for these $x$
$$|F(x)|' \le s_0|x|' + (s - s_0)|x|' = s\,|x|' .$$
As $s < 1$, the point $F(x)$ is again closer than $r$ to $0$, and one can go on. So $|F^k(x)|' \le s^k|x|'$, and in the old norm $|F^k(x)| \le |F^k(x)|' \le s^kC|x|$. The condition $|x|' < r$ holds if $|x| < \frac rC = \delta$.
:::

What if one eigenvalue lies outside the unit circle? Split the space: $V$ for the eigenvalues with $|\mu| > 1$ and $W$ for the others. In $V$ there is more than $0$, while $W$ may consist of $0$ alone. Each vector is $x = v + w$. In rulers that fit, $A$ makes $v$ at least $a$ times as long, and $w$ at most $b$ times as long, with $1 < b < a$.

[Look at the vectors in which the part $v$ is at least as long as the part $w$][^cone]. They form a double cone around $V$. As the length of the whole vector take the larger one of the two lengths. In the cone this is $|v|$. So near $0$ both parts of the small rest $R$ have at most the length $\varepsilon|v|$, where $\varepsilon > 0$ is chosen with $b + \varepsilon < a - \varepsilon$. After the step the first part has at least the length $(a - \varepsilon)|v|$, and the second one at most $b|w| + \varepsilon|v| \le (b + \varepsilon)|v|$. So the step keeps the vector in the cone and makes its part in $V$ at least $a - \varepsilon$ times as long. This is a fixed factor larger than one. Hence whatever starts in the cone near $0$, but not at $0$ itself, must leave the neighbourhood at some time. What it does afterwards is not said.

[^cone]: ![cone]
  A point of the double cone other than $0$ stays in the cone as long as it is near, and its part $v$ becomes longer by at least a fixed factor at each step.

:::atom top.fixed.eigenvalues | What the eigenvalues promise
Let $F : \mathbb R^n \to \mathbb R^n$ have the fixed point $p$ and be differentiable at $p$, and let $A = DF(p)$. The eigenvalues are complex numbers.

If all of them have an absolute value less than $s$, where $0 < s < 1$, there are $\delta > 0$ and $C \ge 1$ with $|F^k(x) - p| \le C\,s^k|x - p|$ for $|x - p| < \delta$ and all $k$. So $p$ is asymptotically stable.

If one of them has an absolute value greater than $1$, then $p$ is not stable. There is an $r > 0$ such that arbitrarily near to $p$ there are points $x$ with $|F^k(x) - p| \ge r$ for some $k$.

If all of them have an absolute value greater than $1$, then $p$ is repelling.
:::

:::recall guess
This was your guess about the promise. Compare:
:::

They promise that near $(0, 0)$ everything dies out, and even at a geometric rate: after $k$ steps the length is at most $Cs^k$ times what it was. A single step may make it longer. They say nothing about how near. For our map from $(0, y)$ with $y = 0.00002$ the orbit still dies out, with $y = 0.00003$ it is unbounded. For $y \ge 0$ the border is at $y = \frac1{40000}$, and with $h > 0$ in place of $100$ [it would be at $\frac1{4h^2}$][^border]. The large entry $100$ has nothing to do with *whether* the point attracts, but much to do with *how far*.

[^border]: Take $X = 4hx$ and $Y = 8h^2y$. Then the step is again $(X, Y) \mapsto \bigl(\frac{X + Y}2, \frac{Y + X^2}2\bigr)$, and $t = 4h^2y$. At the border itself $t = 1$, and the orbit comes to rest at $X = Y = 1$ after one step.

If the largest absolute value is exactly $1$, the eigenvalues need not decide, as on the line. Then one has to find [something else to watch](/read/dev.top.fixed.watching.water-in-a-bowl).

::drills decide

## Round trips

On the line [a cycle has one multiplier](/read/dev.top.fixed.multiplier.cosine-key), the product of the slopes. In the plane one multiplies the derivatives, which are matrices. Suppose that at both points of a cycle with two points all eigenvalues are $0$. Smaller they cannot be. So the cycle is asymptotically stable, one would think.

:::pause zero
Let the derivatives be $A = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 0 \\ 2 & 0 \end{pmatrix}$. What are their eigenvalues, and what are those of $BA$?
+++
$A$ and $B$ have only the eigenvalue $0$, since $A^2 = B^2 = 0$. But $BA = \begin{pmatrix} 0 & 0 \\ 0 & 4 \end{pmatrix}$ has the eigenvalues $0$ and $4$. So the first point is not stable under two steps together. The first step doubles $(0, 1)$ and turns it into the direction that the second step doubles again.
:::

There is [a map given by polynomials](/atom/top.fixed.false-cycle-eigenvalues) with such a cycle. So for a round trip the rule is: *multiply first, and then ask for the eigenvalues.*

Eigenvalues promise something about the repetition of *one* matrix. Small eigenvalues do not promise that a single step shrinks *every* vector other than $0$ in the usual length, and they do not promise that a product of different matrices of this kind has small eigenvalues again.

::drills round

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If all eigenvalues lie inside the unit circle, everything near comes in. After $k$ steps the error is at most $Cs^k$ times what it was, but a single step may make it longer.
- One can choose the ruler. If all eigenvalues are smaller than $s$ in absolute value, where $0 < s < 1$, there is a length in which the matrix makes every vector at most $s$ times as long.
- One eigenvalue outside is enough to spoil stability. The picture is a cone: whatever starts in it near the point, but not at the point, must leave the neighbourhood at some time. It may come back later.
- Along a cycle multiply the matrices first.
:::

## Problems

:::write small-entries proof | How far does the promise reach?
Let $F(x, y) = \bigl(\frac x2 + 100y,\ \frac y2 + x^2\bigr)$. Use the length $\max(|x|, 1000|y|)$ to show that every orbit that starts with $|x| \le 0.0004$ and $|y| \le 0.0000004$ tends to $(0, 0)$.
+++ hint
If the length of the point is at most $m$, how large is the second coordinate of its image at most?
+++
Let $m$ be the length of $(x, y)$, with $m \le 0.0004$. For the first coordinate of the image $\bigl|\frac x2 + 100y\bigr| \le \frac m2 + \frac{100\,m}{1000} = 0.6\,m$. For the second one $1000\,\bigl|\frac y2 + x^2\bigr| \le \frac m2 + 1000\,m^2 \le \frac m2 + 0.4\,m = 0.9\,m$. So each step multiplies the length by at most $0.9$, and the length is never more than $0.0004$. After $k$ steps it is at most $0.9^k \cdot 0.0004$.
:::

:::write rotation proof | A spiral
Let $a$ and $b$ be real numbers and $F(x, y) = (ax - by + x^2,\ bx + ay - xy)$. For which $a$ and $b$ do the eigenvalues promise that $(0, 0)$ is asymptotically stable, and for which that it is not stable? What does the linear part do with a point?
+++ hint
Read $(x, y)$ as the complex number $x + iy$.
+++
The derivative at $(0, 0)$ is $\begin{pmatrix} a & -b \\ b & a \end{pmatrix}$, with the eigenvalues $a \pm ib$ of the absolute value $\sqrt{a^2 + b^2}$. So the point is asymptotically stable for $a^2 + b^2 < 1$, and for $a^2 + b^2 > 1$ it is even repelling, since both eigenvalues lie outside the unit circle. The linear part multiplies $z = x + iy$ by $a + ib$. If this number is not $0$, the point is turned by the angle of $a + ib$, and its distance is multiplied by $\sqrt{a^2 + b^2}$. If it is $0$, every point goes to $(0, 0)$. The whole step sends $z$ to $(a + ib)z + x\bar z$, so for $z \ne 0$ near $0$ one step multiplies $z$ by nearly $a + ib$. If $b \ne 0$, each step near $(0, 0)$ turns the point by nearly the same angle. For $b = 0$ the linear part keeps each ray from $(0, 0)$ if $a > 0$. If $a < 0$, it makes half a turn and sends each ray to the opposite one. If $a = 0$, it sends everything to $(0, 0)$. For $a^2 + b^2 = 1$ the eigenvalues do not decide.
:::

:::write triangular proof | One after the other
Let $F(x, y) = \bigl(f(x),\ g(x, y)\bigr)$ be differentiable at $(0, 0)$ with $F(0, 0) = (0, 0)$. Show that one needs only two numbers to apply the theorem, and say which. Where does the size of $\frac{\partial g}{\partial x}$ enter?
+++ hint
What is the form of the matrix?
+++
The derivative is $\begin{pmatrix} f'(0) & 0 \\ \ast & \frac{\partial g}{\partial y}(0, 0) \end{pmatrix}$. Its eigenvalues are the numbers on the diagonal, $f'(0)$ and $\frac{\partial g}{\partial y}(0, 0)$. The entry $\ast = \frac{\partial g}{\partial x}(0, 0)$ does not change them. If both numbers have absolute values less than $1$, the point is asymptotically stable whatever $\ast$ is. In the bound $Cs^k$ of the theorem the same numbers $s$ are allowed for every $\ast$, but $C$ and the neighbourhood may depend on it. The rate of a single orbit may depend on it too: for $(x, y) \mapsto \bigl(\frac x4, \frac y2 + cx\bigr)$ the orbit of $(1, 0)$ shrinks like $4^{-k}$ if $c = 0$, and only like $2^{-k}$ if $c \ne 0$. If one of them has the absolute value $1$, it can matter more: $(x, y) \mapsto (x, y + cx)$ is stable at $(0, 0)$ for $c = 0$ and not for $c \ne 0$.
:::

::problem x.top.fixed.last-years-food
