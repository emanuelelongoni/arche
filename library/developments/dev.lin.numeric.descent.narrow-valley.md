---
id: dev.lin.numeric.descent.narrow-valley
title: How does one walk downhill without zigzagging?
status: draft
commission: the reading "how-large-system-solved-by" of the inquiry "numerics" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.lin.numeric.descent.narrow-valley/checks/
mathematics: dev.lin.numeric.descent.narrow-valley/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

You stand on the slope of a long narrow valley in thick fog. You cannot see where the lowest point is. You only feel in which direction the ground falls most steeply. So you walk in that direction until it no longer goes down, stop, feel again, and turn.

[You will cross the valley again and again][^zigzag]. The steepest way leads down to the bottom of the valley, not along it.

[^zigzag]: ![zigzag]
  The curves join points of equal height. Each part of the path ends where it touches such a curve, and the next part begins at a right angle.

For one particular valley and an unlucky start we let a machine count: after $688$ turns one is a thousand times nearer to the lowest point, in the measure that belongs to the valley. With another choice of the second direction, one is *there* after two.

:::write guess line
You have walked in one direction $p$ as far as it goes down. You now choose another direction. What could spoil the gain of the first walk?
:::

## A system is a valley

Let $A$ be a symmetric matrix whose eigenvalues are all positive, and look for the solution of $Ax = b$. Consider the function

$$f(x) = \tfrac12\langle x, Ax \rangle - \langle b, x \rangle .$$

If $x_*$ is the solution, then for every $x$

$$f(x) = f(x_*) + \tfrac12\langle x - x_*, A(x - x_*) \rangle .$$

:::pause
Check this. Where is it used that $A$ is symmetric, and where that its eigenvalues are positive?
+++
Put $b = Ax_*$. The right side is $f(x_*) + \frac12\langle x, Ax \rangle - \langle x, Ax_* \rangle + \frac12\langle x_*, Ax_* \rangle$. Here $\langle x_*, Ax \rangle = \langle x, Ax_* \rangle$ was used, which is the symmetry. And $f(x_*) = -\frac12\langle x_*, Ax_* \rangle$, so the last term cancels. Positive eigenvalues make $\langle z, Az \rangle > 0$ for $z \ne 0$, so $x_*$ is the lowest point, and the only one.
:::

So solving the system means finding the lowest point of a bowl. [Its axes are the eigenvectors][^axes], and it is narrow where the eigenvalue is large. The direction of steepest descent at $x$ is $b - Ax$, the residual.

[^axes]: A symmetric matrix has an orthonormal basis of eigenvectors, by [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.symmetric.tilted-ellipse) In this basis $f$ is a sum of parabolas.

An old method appears in a new light. In the method of Gauss and Seidel one goes through the equations and solves each for the unknown on its diagonal.

:::atom lin.numeric.gauss-seidel | Gauss and Seidel walk along the axes
Let $A$ be a real symmetric matrix with $\langle x, Ax \rangle > 0$ for all $x \ne 0$. Solving the $i$th equation for the $i$th unknown leads to the lowest point of $f$ on the line through $x$ in the direction of the $i$th axis. The method of Gauss and Seidel converges to the solution of $Ax = b$ from every start.
:::

Nothing is assumed about the size of the diagonal. Every step goes down, or stays if its equation is already satisfied. For Jacobi's method, where all unknowns are changed at the same time, this can fail:

:::atom lin.numeric.false-jacobi | Does Jacobi's method converge for every such matrix?
Let $A$ be a real symmetric matrix with $\langle x, Ax \rangle > 0$ for every $x \ne 0$. Then Jacobi's method for $Ax = b$ converges from every start.
:::

[Three corrections, each of them sensible, can together go too far][^three].

[^three]: Take $1$ on the diagonal, $\frac45$ elsewhere, three rows and $b = 0$. From $(1, 1, 1)$ each person goes to $-\frac85$. The next round leads to $\frac{64}{25}$, and so on.

::drills lowest

## The second direction

Suppose you have found the lowest point $x$ on a line with the direction $p$. There $f$ neither rises nor falls along $p$, so the residual $r = b - Ax$ is perpendicular to $p$. Now you go on, to $x + tq$. The new residual is $r - tAq$. It is still perpendicular to $p$ for all $t$ if and only if

$$\langle p, Aq \rangle = 0 .$$

This is the condition for not spoiling anything. Such directions are called *conjugate*. It is perpendicularity, only for [another inner product][^inner]:

$$\langle p, q \rangle_A = \langle p, Aq \rangle .$$

[^inner]: ![conjugate]
  In the narrow bowl two conjugate directions need not look perpendicular. Stretch the picture until the curves are circles, and they are.

Steepest descent does something else. Its next direction is perpendicular to the last one in the *usual* sense. That is the wrong right angle.

With conjugate directions $p_0, p_1, \dots$ each walk is made once and never repaired. In $n$ dimensions there is no direction left after $n$ walks, so you have arrived.

::live lin-numeric/second-walk

But where do such directions come from? One could take any basis and make it perpendicular for $\langle\ ,\ \rangle_A$ step by step. For this one would have to keep all earlier directions, and correct each new one by all of them. Here is the small miracle: if each new vector is the residual, one correction is enough.

:::atom ana.optimisation.conjugate | Conjugate gradients
Let $A$ be a symmetric real $n$ by $n$ matrix whose eigenvalues lie between $m$ and $L$, with $0 < m < L$, and $Ax_* = b$. Let $x_0 = 0$, $r_0 = p_0 = b$, and as long as $r_k \ne 0$

$$\begin{aligned} x_{k+1} &= x_k + \alpha_k p_k, & \alpha_k &= \frac{|r_k|^2}{\langle p_k, Ap_k \rangle}, \\ r_{k+1} &= r_k - \alpha_k Ap_k, & \beta_k &= \frac{|r_{k+1}|^2}{|r_k|^2}, \\ p_{k+1} &= r_{k+1} + \beta_k p_k . \end{aligned}$$

Then $x_k$ is the lowest point of $f$ in the span of $b, Ab, \dots, A^{k-1}b$. For some $k \le n$ we have $x_k = x_*$.
:::

Why is one correction enough? All directions up to $p_{k-1}$ lie in the span $K$ of $b, \dots, A^{k-1}b$. The residual $r_k$ is perpendicular to $K$, because $x_k$ is the lowest point there. If $i \le k - 2$, then $Ap_i$ still lies in $K$. So $\langle r_k, Ap_i \rangle = 0$, and [$r_k$ is conjugate to $p_i$ already][^symmetry]. Only the last direction $p_{k-1}$ needs care.

[^symmetry]: This uses $\langle r_k, Ap_i \rangle = \langle Ar_k, p_i \rangle$, that is, the symmetry of $A$. Without the symmetry this argument no longer shows that one correction is enough.

Try it by hand on $2x + y = 3$, $x + 2y = 0$. From $x_0 = (0, 0)$ the first direction is $b = (3, 0)$. With $Ap_0 = (6, 3)$ one gets $\alpha_0 = \frac{9}{18}$, so $x_1 = (\frac32, 0)$ and $r_1 = (0, -\frac32)$.

:::pause
Do the second step. Which direction do you take, and where does it end?
+++
$\beta_0 = \frac{9/4}{9} = \frac14$, so $p_1 = (0, -\frac32) + \frac14(3, 0) = (\frac34, -\frac32)$. Now $Ap_1 = (0, -\frac94)$ and $\alpha_1 = \frac{9/4}{27/8} = \frac23$. So $x_2 = (\frac32, 0) + (\frac12, -1) = (2, -1)$, which is the solution.
:::

::drills conjugate

## A question about polynomials

For a million unknowns nobody wants to make a million steps. How good is $x_k$ after a few?

A point in the span of $b, Ab, \dots, A^{k-1}b$ is $s(A)b$ with a polynomial $s$ of degree less than $k$. As $b = Ax_*$, its error is

$$\begin{gathered} x_* - s(A)Ax_* = Q(A)\,x_*, \\ Q(t) = 1 - t\,s(t) . \end{gathered}$$

So $Q$ can be any polynomial of degree at most $k$ with $Q(0) = 1$. We measure errors by $|z|_A = \sqrt{\langle z, Az \rangle}$. The point $x_k$ is the lowest one in the span, so the method finds, without being told, a polynomial for which $|Q(A)\,x_*|_A$ is smallest. In a basis of eigenvectors $Q(A)$ multiplies each part of $x_*$ by $Q(\lambda)$. So we get

$$|x_k - x_*|_A \le \max_\lambda|Q(\lambda)| \cdot |x_*|_A$$

for *every* such $Q$, where $\lambda$ runs through the eigenvalues. So we ask for a polynomial that is $1$ at $0$ and [small at all eigenvalues][^poly].

[^poly]: ![poly]
  The value at $0$ is $1$. The eigenvalues are the marks on the line. This polynomial has the degree $3$. Each of the first two zeros lies between two marks of a close pair, and here the polynomial is small at all four of them. If there were only three marks, it could be zero at all of them. For steepest descent one has no such choice.

The best case is a polynomial that is *zero* at all of them.

:::atom lin.numeric.few-eigenvalues | Few eigenvalues, few steps
Let $A$ be a symmetric real matrix whose eigenvalues are all positive, and let $d$ be the number of its different eigenvalues. In exact calculation the method of conjugate gradients from $x_0 = 0$ reaches the solution after at most $d$ steps.
:::

The size of the matrix does not occur. A million equations with three different eigenvalues need at most three steps, and exactly three if $b$ has a part in each of the three eigenspaces. For then $x_*$ has one too, and an exact answer means that $Q$ is zero at all three eigenvalues. A polynomial of degree two with $Q(0) = 1$ cannot do that.

::live lin-numeric/three-zeros

And if one knows nothing but the smallest eigenvalue $m$ and the largest $L$? Then one wants a polynomial that is small on the whole interval from $m$ to $L$. [The best ones are Chebyshev's][^cheb]. With $\kappa = \frac Lm > 1$ they give

$$|x_k - x_*|_A \le 2\left(\frac{\sqrt\kappa - 1}{\sqrt\kappa + 1}\right)^k|x_*|_A .$$

For steepest descent the factor for each step is $\frac{\kappa - 1}{\kappa + 1}$ in the worst case. With $\kappa = 10\,000$ these are $0.9802$ and $0.9998$. So to make the error smaller by a given factor, a number of steps of the order of $\sqrt\kappa$ is always enough, and often far fewer will do. Steepest descent may need a number of the order of $\kappa$.

[^cheb]: Stretched to this interval and divided by its value at $0$, such a polynomial $P$ of degree $k$ takes the values $\pm M$ in turn at $k + 1$ points, where $M$ is its greatest absolute value there. Suppose that another polynomial $Q$ of degree at most $k$ with $Q(0) = 1$ had $|Q(t)| < M$ on the whole interval. Then $P - Q$ would change its sign from each of these points to the next. It would have $k$ zeros between them and one more at $0$, which is too many for its degree. The proof of the estimate is [here](/atom/ana.optimisation.conjugate.proof).

::drills polynomials

## What rounding does to it

On paper the method ends after at most $n$ steps. For this reason it was first seen as a rival of elimination. With rounding the directions slowly lose their conjugacy, and the promise is broken.

We took twelve unknowns and [eigenvalues from $1$ to $10^8$][^twelve]. After twelve steps the error should be $0$. It was still $0.0008$ of its first size. After $31$ steps it was about $10^{-14}$ of it. So the method took longer than allowed, and arrived all the same.

[^twelve]: The matrix was diagonal with the entries $10^{8j/11}$ for $j = 0, \dots, 11$, all entries of $x_*$ were $1$, and the start was $0$. The machine kept about sixteen digits, and the error was measured by $|\cdot|_A$.

It has a second life as a method that *comes near*. One stops when the residual is small enough, often long before $n$ steps. In each step the matrix is only asked for one product $Ap$. A matrix with millions of rows may have a few entries in each, and then this product is cheap.

:::note
*Help the eigenvalues.* If they are spread badly, one looks for another system that gives the same solution, again with a symmetric matrix and positive eigenvalues. Its largest eigenvalue should be a smaller multiple of the smallest one, or its eigenvalues should crowd together around a few numbers, closely in comparison with their distance from zero. To find such a system for a given problem is an art of its own.
:::

:::recall guess
And how does one choose the direction so that this cannot happen?
:::

:::write whole-proof proof | The lowest point stays the lowest
Let $A$ be symmetric with positive eigenvalues, and let $p_0, \dots, p_{k-1}$ be vectors different from $0$ with $\langle p_i, Ap_j \rangle = 0$ for $i \ne j$. Start at $x_0$ and walk along $p_0$ to the lowest point, from there along $p_1$ to the lowest point, and so on. Show that $x_k$ is the lowest point of $f$ among all points $x_0 + \sum t_ip_i$.
+++ hint
Write $f(x_0 + \sum t_ip_i)$ as a function of the numbers $t_i$. Which products $t_it_j$ occur?
+++
Let $r_0 = b - Ax_0$. As $A$ is symmetric,
$$\begin{aligned} &f\Bigl(x_0 + \sum_i t_ip_i\Bigr) \\ &\quad = f(x_0) - \sum_i t_i\langle r_0, p_i \rangle \\ &\qquad + \tfrac12\sum_{i,j}t_it_j\langle p_i, Ap_j \rangle . \end{aligned}$$
All terms with $i \ne j$ vanish. So
$$f = f(x_0) + \sum_i\Bigl(\tfrac12t_i^2\langle p_i, Ap_i \rangle - t_i\langle r_0, p_i \rangle\Bigr) .$$
This is a sum of functions of one variable each, and every one of them is a parabola that opens upwards. So the whole sum is least exactly if each $t_i$ is chosen best, and the best $t_i$ does not depend on the others. The walk along $p_i$ chooses this $t_i$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A symmetric system with positive eigenvalues is the search for the lowest point of a bowl. Then "a better point" has a meaning.
- When progress in one direction keeps spoiling another, look for the inner product in which the right directions are perpendicular.
- If a method builds its answer from $b, Ab, A^2b, \dots$, its error is $Q(A)\,x_*$ with a polynomial $Q$ and $Q(0) = 1$. If $Q$ is small at all eigenvalues, the answer is good.
- An algorithm that is exact on paper may be used as one that comes near. The estimate for $k$ steps then matters more than the theorem about $n$.
:::

## Problems

::problem x.ana.optimisation.zigzag

::problem x.lin.numeric.rank-one
