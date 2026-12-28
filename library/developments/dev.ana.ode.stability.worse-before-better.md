---
id: dev.ana.ode.stability.worse-before-better
title: What do the powers of a matrix do in the long run?
status: draft
commission: the reading "what-powers-matrix-long-run" of the inquiry "exponential" in docs/proposals/levels (issue 1651)
checks: dev.ana.ode.stability.worse-before-better/checks/
mathematics: dev.ana.ode.stability.worse-before-better/mathematics.yaml
assumes: []
---

A machine has two faults, $x$ and $y$. Left alone, each of them dies out by itself. But as long as the second is there, it feeds the first:

$$x' = -x + 10y, \qquad y' = -y .$$

Everything decays here, one would say. So begin with $x = 0$ and a second fault of size $1$. [The solution is][^solution]

$$x = 10te^{-t}, \qquad y = e^{-t} .$$

At the time $t = 1$ the first fault has the size $\frac{10}e$, nearly four. A disturbance of size one has grown to almost four times its size, in a machine in which everything decays. Then it dies out.

It gets worse before it gets better. How can one know that it gets better? And could one have looked at the machine in such a way that it never gets worse?

[^solution]: The matrix is $-1 + N$ with $N^2 = 0$, so $e^{tA} = e^{-t}(1 + tN)$. [How is a linear law of change solved?](/read/dev.ana.ode.exponential.ball-on-the-ice)

:::write guess line | Write your guess
Let $A$ be a square matrix. What must one know about $A$ to say that all entries of $A^k$ tend to $0$ as $k$ grows? Is it enough that all entries of $A$ are small, or is something else decisive?
:::

## Steps

Begin with a law in steps: from one day to the next the state $x$ becomes $Ax$. After $k$ days it is $A^kx$.

One half is easy. If $Av = \lambda v$ with $v \ne 0$, then $A^kv = \lambda^kv$. So if all states die out, every eigenvalue satisfies $|\lambda| < 1$. Is this enough?

:::pause
[Write $A = D + N$][^parts] with a diagonalisable $D$, a nilpotent $N$ and $DN = ND$. The eigenvalues of $D$ are those of $A$. Expand $A^k = (D + N)^k$. How many terms are there, if $N^n = 0$? How large are they?
+++
The binomial theorem holds, because $D$ and $N$ commute:

$$A^k = \sum_{j = 0}^{n - 1}\binom kjD^{k - j}N^j \qquad (k \ge n) .$$

There are never more than $n$ terms. In a basis of eigenvectors $D^{k - j}$ is diagonal with the entries $\lambda^{k - j}$. The number $\binom kj$ is at most $k^j$. And $k^j|\lambda|^k$ tends to $0$ if $|\lambda| < 1$: an exponential beats a power.
:::

[^parts]: Every complex matrix can be written so. [How do the factors of a polynomial split a space?](/read/dev.lin.canonical.primary.four-derivatives)

:::atom lin.positive.powers-vanish | When the powers tend to zero
Let $A$ be a complex $n$ by $n$ matrix. All entries of $A^k$ tend to $0$ as $k \to \infty$ if and only if every eigenvalue $\lambda$ of $A$ satisfies $|\lambda| < 1$.
:::

:::recall guess
The eigenvalues decide, and not the size of the entries alone:
:::

Small entries are enough only if "small" is measured by the size $n$ of the matrix. If $c$ is the largest absolute value of an entry of $A$ and $nc < 1$, then no entry of $Ax$ is larger in absolute value than $nc$ times the largest one of $x$, so the powers tend to $0$. But the $n$ by $n$ matrix whose entries are all $\frac1n$ leaves the vector $(1, \dots, 1)$ as it is. And small entries are not needed: the square of $\begin{pmatrix} 0 & 1000 \\ 0 & 0 \end{pmatrix}$ is $0$.

The factor $k^j$ is what can make it worse before it gets better. In the end it loses, but nobody says when. For $A = \begin{pmatrix} \frac12 & 1000 \\ 0 & \frac12 \end{pmatrix}$ the upper right entry of $A^k$ is $1000\,k\,2^{1 - k}$, and only from $k = 15$ on it is smaller than $1$.

::drills steps

## Time without steps

For a law $x' = Ax$ everything is similar. In $e^{tA}$ stand sums of functions $t^je^{\lambda t}$, and $|e^{\lambda t}| = e^{t\operatorname{Re}\lambda}$. So now the real part decides: the eigenvalue $e^\lambda$ of the map after one unit of time satisfies $|e^\lambda| < 1$ exactly if $\operatorname{Re}\lambda < 0$.

:::atom ana.ode.stability | When everything dies out
Let $A$ be a complex $n$ by $n$ matrix. The following are equivalent.

(1) Every eigenvalue of $A$ has a negative real part.

(2) There are $C, \alpha > 0$ with $\|e^{tA}\| \le Ce^{-\alpha t}$ for all $t \ge 0$.

(3) $x(t) \to 0$ for $t \to \infty$ for every solution of $x' = Ax$.

If they hold and $A$ is real, then $P = \int_0^\infty e^{tA^{\mathsf T}}e^{tA}\,dt$ is a symmetric matrix with $x^{\mathsf T}Px > 0$ for all real $x \ne 0$, and $A^{\mathsf T}P + PA = -I$.
:::

The constant $C$ is the price for the beginning. In our machine it must be more than $3$, if one measures with the usual length.

The last sentence of the theorem looks like an appendix. It is the best part.

## Another ruler

We measured the state with the length $|x|$. From $(0, 1)$ it falls for a very short moment, and then it rises to almost four. Is this the fault of the machine or the fault of the ruler?

Let us look for a better one. It should fall along *every* solution other than $0$, from the first moment on. Here is an idea. What is certainly less tomorrow than today, if everything dies out? *What is still to come.* So add up the squares of all lengths in the whole future:

$$V(x_0) = \int_0^\infty|x(t)|^2\,dt ,$$

where $x(t)$ is the solution that begins in $x_0$. The integral is finite, because $|x(t)|$ dies out like $e^{-\alpha t}$.

:::pause
Follow a solution $x(t)$. What is $V(x(t))$? How fast does it change?
+++
From the state $x(t)$ on, the future is what comes after the time $t$. So

$$V(x(t)) = \int_t^\infty|x(s)|^2\,ds ,$$

and the slope of this is $-|x(t)|^2$. It is negative as long as $x(t) \ne 0$. *The future gets less by what has just passed.*
:::

And if $A$ and the states are real, $V$ is a quadratic form. For $x(t) = e^{tA}x_0$ we have $|x(t)|^2 = x_0^{\mathsf T}e^{tA^{\mathsf T}}e^{tA}x_0$, so $V(x_0) = x_0^{\mathsf T}Px_0$ with the $P$ of the theorem. It is positive for $x_0 \ne 0$. So $\sqrt{V}$ is a length too, [for another inner product][^product].

[^product]: A symmetric form that is positive for every vector other than $0$ measures lengths and angles as well as the usual one. [What does positivity add?](/read/dev.lin.nearest.length.at-most-three)

For the machine one can calculate it. The solution from $(x, y)$ is $e^{-t}(x + 10ty, y)$, and the integral gives

$$\begin{aligned} V &= \tfrac12\bigl(x^2 + 10xy + 51y^2\bigr) \\ &= \tfrac12\bigl((x + 5y)^2 + 26y^2\bigr) . \end{aligned}$$

:::pause
Test it without integrals: calculate the slope of $x^2 + 10xy + 51y^2$ along a solution of $x' = -x + 10y$, $y' = -y$.
+++
$$\begin{aligned} &2xx' + 10x'y + 10xy' + 102yy' \\ &= -2x^2 + 20xy - 10xy + 100y^2 \\ &\qquad - 10xy - 102y^2 \\ &= -2x^2 - 2y^2 . \end{aligned}$$

So $V$ has the slope $-(x^2 + y^2)$.
:::

[The curves on which $V$ has a constant positive value are ellipses][^ellipse]. Every solution other than $0$, followed through all times before and after, crosses each of them once, from the outside to the inside. Circles around $0$ are crossed outwards too by some solutions, such as the one from $(0, 1)$. *It never got worse. We had the wrong ruler.*

[^ellipse]: ![ellipse]
  The solution that begins in $(0, 1)$, the circle through this point, and the ellipse through it on which $V$ is constant. The solution goes inside the circle for a very short moment, too short to be seen here, and then far outside, before it comes back. For $t > 0$ it is always inside the ellipse.

One need not know the solutions to find $P$. The equation $A^{\mathsf T}P + PA = -I$ is a system of linear equations for the entries of $P$. The idea is due to Lyapunov.

:::note
*For steps too.* If the powers of $A$ tend to $0$, then $\sum_{k \ge 0}|A^kx|^2$ is such a ruler: each step takes away the first term. The sum is finite, because some power $A^m$ at least halves every length, and so do the next $m$ steps, and the next. There is also a way without sums. Take a complex basis in which the matrix of $A$ has only $0$ below the diagonal, and multiply its $j$-th vector by $\varepsilon^j$. For small $\varepsilon > 0$ the entries above the diagonal become as small as one likes, and the entries on the diagonal are smaller than one in absolute value. So for the length that belongs to this basis every step shrinks. If $A$ is real, use this length for the real vectors only.
:::

::drills ruler

## Nearly linear

Why should one want a ruler that always falls, if one already knows that everything dies out? Because no machine is exactly linear. The true law is perhaps

$$x' = Ax + r(x) ,$$

where $r(x)$ is small in comparison with $x$, if $x$ is small. In general we cannot solve this, and a solution of the linear law $x' = Ax$ need not solve the true one. But the eigenvalues of $A$ are still known, and so is the ruler that the linear law has given us.

:::atom ana.ode.linearise | Stability near a point of rest
Let $U$ be an open set of $\mathbb{R}^n$ with $0$ in $U$, let $f \colon U \to \mathbb{R}^n$ be continuously differentiable with $f(0) = 0$, and let all eigenvalues of $A = Df(0)$ have negative real parts. There are $\delta, C, \beta > 0$ such that each solution of $x' = f(x)$ with $|x(0)| \le \delta$ exists for all $t \ge 0$ and satisfies $|x(t)| \le Ce^{-\beta t}|x(0)|$.
:::

[Write $f(x) = Ax + r(x)$][^best]. Then $\frac{|r(x)|}{|x|} \to 0$ for $x \to 0$. Take the ruler $V(x) = x^{\mathsf T}Px$ of the *linear* law and use it for the true one.

[^best]: This is what the derivative says: $Ax$ is the best linear approximation of $f$ at $0$. [The slope becomes a map](/read/dev.ana.linearise.derivative.step-that-vanished)

:::pause
Let the size be at least one. What is the slope of $V$ along a solution of the true law? Show that it is at most $-\frac12|x|^2$, as long as $|x|$ is small enough.
+++
$$\begin{aligned} \tfrac d{dt}V &= x^{\mathsf T}(A^{\mathsf T}P + PA)x + 2x^{\mathsf T}Pr(x) \\ &\le -|x|^2 + 2\|P\|\,|x|\,|r(x)| . \end{aligned}$$

If $|x|$ is so small that $|r(x)| \le \frac{|x|}{4\|P\|}$, the last term is at most $\frac12|x|^2$.
:::

The rest is a story about a bowl. Let $c_1, c_2 > 0$ be the smallest and the largest value of $V$ for $|x| = 1$. Then $c_1|x|^2 \le V(x) \le c_2|x|^2$. Let $\varepsilon > 0$ be such that the closed ball $|x| \le \varepsilon$ lies in $U$ and the estimate of the slope holds there. If we begin so near to $0$ that $|x(0)| < \varepsilon$ and $V(x(0)) < c_1\varepsilon^2$, for example with $|x(0)| \le \frac\varepsilon2\sqrt{c_1/c_2}$, then $V$ falls, so it stays below $c_1\varepsilon^2$. And where $|x| = \varepsilon$, $V$ is at least $c_1\varepsilon^2$. So the solution never comes to the border where the estimate would end. [It exists for ever][^ever], and

$$\tfrac d{dt}V \le -\tfrac12|x|^2 \le -\frac1{2c_2}V .$$

So $V$ falls at least as fast as $e^{-t/(2c_2)}$, and $|x|$ too, up to a constant and with half the exponent.

[^ever]: Quoted from the theory of existence: near each start there is a solution for a short time, and as long as the solution stays in a closed ball in which $f$ is defined, this time does not become shorter and shorter. [When does a law of change fix the future?](/read/dev.ana.contract.picard.one-future)

With the usual length this proof can fail. It may go up for some time, and nobody could say how far the small terms would carry the solution before it comes back. *One finds the right ruler for the simple law and then trusts it for the true one.*

::drills nearly

:::write whole-proof proof | A falling form is enough
Let $A$ be a real square matrix, and let $P$ be a real symmetric matrix with $x^{\mathsf T}Px > 0$ for all $x \ne 0$ and $A^{\mathsf T}P + PA = -I$. Prove without looking back that every real solution of $x' = Ax$ tends to $0$.
+++ hint
Compare $V(x) = x^{\mathsf T}Px$ with $|x|^2$ on the unit sphere.
+++
If the size is $0$ there is nothing to show. Let $c_1$ and $c_2$ be the smallest and the largest value of $V$ on the unit sphere, which is closed and bounded. Both are positive, and $c_1|x|^2 \le V(x) \le c_2|x|^2$ for all $x$. For a solution $x(t)$

$$\begin{aligned} \tfrac d{dt}V(x(t)) &= x^{\mathsf T}(A^{\mathsf T}P + PA)x \\ &= -|x|^2 \le -\frac1{c_2}V(x(t)) . \end{aligned}$$

So the slope of $e^{t/c_2}V(x(t))$ is at most $0$, and $V(x(t)) \le e^{-t/c_2}V(x(0))$ for $t \ge 0$. As $|x(t)|^2 \le \frac1{c_1}V(x(t))$, the solution tends to $0$.
:::

## A number that pushes away

So far everything died out. Now let $A$ have an eigenvalue with a positive real part. The starts from which the solution of $x' = Ax$ stays bounded for $t \ge 0$ form a subspace, and it is not the whole space. So nearly every start leaves.

Put a rubber band round a book and throw it up, spinning about its axis of middle length as well as you can. It spins quietly, then it suddenly turns over, and then it spins quietly again. No hand throws exactly about the axis. Let the spin be tilted a little towards the short axis, and let $x$ be its small part about that axis. [In the first approximation][^euler]

$$x'' = \lambda^2x \qquad\text{with a number } \lambda > 0 .$$

With $y = \frac1\lambda x'$ this is $x' = \lambda y$, $y' = \lambda x$. The matrix has the eigenvalues $\lambda$ and $-\lambda$.

[^euler]: This comes from Euler's equations, taken about the centre of mass. Gravity pulls on the book but does not turn it, and the air is neglected. If the moments of inertia about the long, the middle and the short axis are $I_1 < I_2 < I_3$ and the book spins at the rate $\omega$, then $\lambda^2 = \omega^2\frac{(I_2 - I_1)(I_3 - I_2)}{I_1I_3}$. In a spin about the long or the short axis each small part obeys $x'' = -\mu^2x$ instead, with a number $\mu > 0$ that belongs to the axis: there the tilt only sways.

:::pause
Which starts of this law tend to $0$? And let all others begin ten times nearer to $0$, in the same direction. How much longer do they need until $|x + y|$ has a given size, larger than it had at the beginning?
+++
Add and subtract the two equations. With $u = x + y$ and $v = x - y$ they say $u' = \lambda u$ and $v' = -\lambda v$, so

$$u = e^{\lambda t}u(0), \qquad v = e^{-\lambda t}v(0) .$$

A solution tends to $0$ for $t \to \infty$ exactly if $u(0) = 0$. This is one line in the plane, and a throw that meets it exactly would be a miracle. If $u(0) \ne 0$ is made ten times smaller, $e^{\lambda t}$ has to be ten times larger. This takes the time $\frac{\ln 10}\lambda$ more, *whatever the size was before*.
:::

So the book does not wait ten times as long if it is thrown ten times better. As long as the tilt is small, the linear law is a good approximation, and by it the tilt needs only the time $\frac{\ln 10}\lambda$ longer to grow to the same small size. When the tilt is large, the linear law says nothing any more. For a small tilt towards the short axis, as here, the true law then brings the spin close to the middle axis again, in the opposite direction. On this way back the tilt dies down as it had grown. So from one turnover to the next one gains about twice as much, $\frac{2\ln 10}\lambda$.

::live ana-ode/spinning-book

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $A^k \to 0$ exactly if all eigenvalues satisfy $|\lambda| < 1$, and $e^{tA} \to 0$ for $t \to \infty$ exactly if all have a negative real part.
- Before the decay there may be a growth. It comes from the factors $k^j$ and $t^j$, or from eigenvectors that are not perpendicular. If they are nearly parallel, it can be large.
- If every solution of $x' = Ax$ dies out, the squares of the lengths in the whole future, added up, are a quadratic form that falls along every solution other than $0$.
- This form can be found from linear equations, and it also proves the decay for laws that are only nearly linear, near the point of rest.
- If a real eigenvalue $\lambda$ is positive, a small error along its eigenvector grows like $e^{\lambda t}$ in the linear law. Ten times more care at the beginning gains only the time $\frac{\ln 10}\lambda$ until the error has the same fixed size.
:::

## Problems

:::write each-alone proof | Each alone is harmless
Let $A = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 0 \\ 2 & 0 \end{pmatrix}$.

(a) What do the powers of $A$ do, and those of $B$? What happens if one applies $A$ and $B$ in turn?

(b) Let $A_1, \dots, A_m$ be real matrices of the same size, and suppose that there is one inner product with a length $\|x\|$ and one number $\rho < 1$ with $\|A_ix\| \le \rho\|x\|$ for all $x$ and all $i$. Show that then every product of $k$ of these matrices, in any order, tends to $0$ as $k$ grows.

(c) So can there be such an inner product for $A$ and $B$ in (a)? Is there one for $A$ alone?
+++ hint
(a) Calculate $AB$. (c) Try $x_1^2 + cx_2^2$ with a large number $c$.
+++
(a) $A^2 = 0$ and $B^2 = 0$. But $AB = \begin{pmatrix} 4 & 0 \\ 0 & 0 \end{pmatrix}$, so $(AB)^k$ has the entry $4^k$. *Two harmless days, taken in turn, make a disaster.*

(b) By induction the product of $k$ matrices sends $x$ to a vector of length at most $\rho^k\|x\|$. This tends to $0$, whatever the order.

(c) Not for both, because of (a) and (b). For $A$ alone yes: $Ax = (2x_2, 0)$. With $\|x\|^2 = x_1^2 + 16x_2^2$ we get $\|Ax\|^2 = 4x_2^2 \le \frac14\|x\|^2$. *Each matrix has its own good ruler. The disaster is possible because no ruler is good for both.*
:::

:::write on-the-border proof | On the border
Let $A$ be a complex matrix, and suppose that no eigenvalue has a positive real part, but some have the real part $0$.

(a) Give a matrix of size two for which all solutions of $x' = Ax$ stay bounded for $t \ge 0$, and one for which they do not.

(b) Show that all solutions stay bounded for $t \ge 0$ if and only if for every eigenvalue $\lambda$ with real part $0$ the kernels of $A - \lambda$ and $(A - \lambda)^2$ are equal.

(c) The laws $x' = x^3$ and $x' = -x^3$ on the line have the same derivative at $0$, namely $0$. What do their solutions do? What does this say about the theorem on nearly linear laws?
+++ hint
(b) Split the space into the parts for the single eigenvalues.
+++
(a) A quarter turn: $e^{tA}$ is a rotation. The ball on the ice: $e^{tN} = 1 + tN$ is not bounded.

(b) The space is the direct sum of the parts $V_\lambda$ on which $A - \lambda$ is nilpotent, and $e^{tA}v = e^{\lambda t}\sum_j\frac{t^j}{j!}(A - \lambda)^jv$ for $v$ in $V_\lambda$. If $\operatorname{Re}\lambda < 0$, this tends to $0$, so it is bounded for $t \ge 0$. Let $\operatorname{Re}\lambda = 0$, so $|e^{\lambda t}| = 1$. If the two kernels are equal, then all kernels of higher powers are equal to them too, so $A - \lambda = 0$ on $V_\lambda$, and $e^{tA}v = e^{\lambda t}v$ is bounded. If they are not equal, there is $v$ with $(A - \lambda)^2v = 0$ and $w = (A - \lambda)v \ne 0$. Then $e^{tA}v = e^{\lambda t}(v + tw)$ is not bounded.

(c) In both cases $x = 0$ is a solution. For every other solution of $x' = x^3$ the number $\frac1{x^2}$ has the slope $-2$. So $|x|$ grows beyond every bound as $t$ comes near to $\frac1{2x(0)^2}$, and the solution ends there. For $x' = -x^3$ the number $\frac1{x^2}$ has the slope $2$, so the solution tends to $0$. *So on the border the linear part does not decide, and the small terms do.*
:::
