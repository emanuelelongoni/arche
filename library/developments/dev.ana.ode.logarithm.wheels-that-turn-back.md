---
id: dev.ana.ode.logarithm.wheels-that-turn-back
title: Can every movement be stopped half way?
status: draft
commission: the reading "can-every-map-be-stopped-half-way" of the inquiry "exponential" in docs/proposals/levels (issue 1651)
checks: dev.ana.ode.logarithm.wheels-that-turn-back/checks/
mathematics: dev.ana.ode.logarithm.wheels-that-turn-back/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

In films the wheels of a coach sometimes turn backwards, although the coach goes forward.

[A film is a row of still pictures][^spokes], usually $24$ in a second. From one picture to the next a spoke has gone nearly to the place where its neighbour was. The eye does not see the way. It sees two pictures and takes the shortest way between them, and that way leads backwards.

Now let somebody give you a linear map $M$: the change from one picture to the next. You suspect that between the pictures there is a law $x' = Bx$ that never changes. Can one find $B$? Is there always one? And what did the world look like half way?

[^spokes]: ![spokes]
  A spoke in one picture, the same spoke in the next, and the two ways between them. All spokes look alike. So the eye takes the light spoke for one that has turned back a little.

:::write guess line | Write your guess
Let $M$ be an invertible real matrix. Is there a real matrix $B$ with $e^B = M$? If not always, what could prevent it?
:::

## Many laws, one picture

If $e^B = M$, then $B$ is called a *logarithm* of $M$. The map after half the time is $e^{B/2}$, and its square is $M$.

Take a rotation of the plane by the angle $\varphi$. It is $e^{\varphi J}$ with [the quarter turn $J$](/read/dev.ana.operators.exponential.carousel). But it is also $e^{(\varphi + 2\pi)J}$ and $e^{(\varphi - 2\pi)J}$. That is the coach. *From one picture to the next one can never see full turns.* So there are infinitely many laws for the same two pictures, and half way these rotations give two different maps: the turn by the angle $\frac\varphi2$ or by the angle $\frac\varphi2 + \pi$.

:::aloud
$e^{\varphi J}$ | e to the phi J
$e^{B/2}$ | e to the B over 2
:::

A logarithm of a matrix of size at least one, if there is one, is not the only one, at least over the complex numbers: with $B$ also $B + 2\pi i$ is a logarithm.

::drills pictures

::live ana-ode/coach

## A logarithm for every invertible matrix

$M$ must be invertible, because $e^{-B}$ undoes $e^B$. Over the complex numbers this is all that is needed.

If $M$ is diagonal with entries $\mu_i \ne 0$, one takes a logarithm of each number: [every complex number other than $0$ is $e^\lambda$ for some $\lambda$][^number]. If $M$ has a basis of eigenvectors, one does the same in this basis.

[^number]: $\mu = re^{i\varphi}$ with $r > 0$, so $\lambda = \ln r + i\varphi$ will do. The angle is known only up to full turns, and this is the coach once more.

The hard case is a matrix with too few eigenvectors. Take $M = 1 + N$ with a nilpotent $N$.

:::pause
For small numbers $z$ we have $\ln(1 + z) = z - \frac{z^2}2 + \frac{z^3}3 - \cdots$. What happens if one puts $N$ in the place of $z$? What about convergence? Test it with $N^2 = 0$.
+++
The series stops, because a power of $N$ is $0$. There is no question of convergence. For $N^2 = 0$ it gives $B = N$, and indeed $e^N = 1 + N$.

In general $B = N - \frac{N^2}2 + \frac{N^3}3 - \cdots$ satisfies $e^B = 1 + N$. For if one puts the one series into the other and multiplies out, one gets the same coefficients as for numbers. There the result is $1 + z$, so all other coefficients are $0$.
:::

:::atom ana.ode.logarithm | Every invertible matrix is an exponential
(a) For every invertible complex $n$ by $n$ matrix $M$ there is a complex matrix $B$ with $e^B = M$.

(b) (Floquet) Let $A(t)$ for real $t$ be complex $n$ by $n$ matrices that depend continuously on $t$, with $A(t + T) = A(t)$ for some $T > 0$. Let $X(t)$ be the matrix with $X' = A(t)X$ and $X(0) = 1$. Then $X(t) = Q(t)e^{tB}$ with a constant matrix $B$ and a function $Q$ with invertible values and $Q(t + T) = Q(t)$.
:::

For (a) one puts the two cases together. On the part of the space that belongs to the eigenvalue $\mu$ we have $M = \mu(1 + N)$ with a nilpotent $N$. There take $B = \lambda + \bigl(N - \frac{N^2}2 + \cdots\bigr)$ with $e^\lambda = \mu$.

So over the complex numbers every invertible movement can be stopped half way, and after a third of the time, and at every other moment. And [with half of a logarithm one has a square root](/read/dev.lin.canonical.squares.a-few-zeros), for every invertible matrix.

## Without complex numbers

The coach is real. So let $M$ be a real matrix, and look for a real $B$.

$\det e^B = e^{\operatorname{tr}B}$ is positive. So a reflection can never be reached: [on the way from $1$ to a map with negative determinant volume would have to become $0$](/read/dev.ana.ode.exponential.ball-on-the-ice). This is one thing that prevents it. Is it the only one?

:::pause
Try three matrices with positive determinant:

$$\begin{gathered} \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}, \quad \begin{pmatrix} -1 & 0 \\ 0 & -2 \end{pmatrix}, \\ \begin{pmatrix} -1 & 1 \\ 0 & -1 \end{pmatrix} . \end{gathered}$$

Which of them has a real square root? Remember that $R$ commutes with $R^2$.
+++
The first is half a turn, so a quarter turn is a root, and $\pi J$ is a logarithm.

Let $R^2 = M$ be the second. Then $R$ commutes with $M$, so $R$ keeps the two lines of eigenvectors of $M$, which are the axes. So $R$ is diagonal, and its first entry satisfies $r^2 = -1$. No real number does.

Let $R^2 = M = -1 + N$ be the third. $R$ commutes with $N$, and so it has the form $r + sN$. Then $R^2 = r^2 + 2rsN$, and again $r^2 = -1$.

So the second and the third have no real square root. Then they have no real logarithm either, because $e^{B/2}$ would be a root.
:::

*So a positive determinant is not enough.* To turn two directions round, one must turn them together, in their plane. This works only if both are stretched by the same factor.

:::write real-two proof | The real maps of the plane
Show that a real $2$ by $2$ matrix $M$ is $e^B$ with a real $B$ if and only if $\det M > 0$ and one of the following holds: $M$ has no negative eigenvalue, or $M = -r$ with a number $r > 0$.
+++ hint
For one direction use $R = e^{B/2}$ as in the last question. For the other go through the kinds of eigenvalues.
+++
Let $M = e^B$. Then $\det M > 0$. Suppose that $M$ has a negative eigenvalue. As the determinant is positive, both eigenvalues are negative, say $-p$ and $-q$. The real matrix $R = e^{B/2}$ satisfies $R^2 = M$ and commutes with $M$. If $p \ne q$, then $R$ keeps the line of eigenvectors for $-p$, so it multiplies it by a real number $r$ with $r^2 = -p$, which is impossible. If $p = q$ and $M \ne -p$, then $M = -p + N$ with $N \ne 0$ and $N^2 = 0$. A matrix that commutes with $N$ keeps the kernel of $N$, a line. So $R$ has a real eigenvalue $r$ there, and $r^2 = -p$ again. So $M = -p$.

Conversely let $\det M > 0$. If $M = -r$ with $r > 0$, take $B = \ln r + \pi J$. Now let $M$ have no negative eigenvalue. If the eigenvalues are real, they are positive. If $M$ has a basis of real eigenvectors, take the logarithms in this basis. If not, $M = \mu(1 + N)$ with $\mu > 0$ and $N^2 = 0$, and $B = \ln\mu + N$ will do. If the eigenvalues are not real, they are $re^{\pm i\varphi}$, and [$M = S\,re^{\varphi J}S^{-1}$ with a real $S$](/read/dev.lin.invariant.field.quarter-turn). Take $B = S(\ln r + \varphi J)S^{-1}$.
:::

:::recall guess
Two things can prevent a real logarithm in the plane: a determinant that is not positive, and negative eigenvalues, unless the map multiplies everything by the same negative number:
:::

::drills real

::live ana-ode/half-way

## A law that comes round

So far the law did not change. But many laws do, and in a regular way: a house loses its heat faster every night, when the windows are open, and a child on a swing who bends and stretches the knees changes the law of the swing again and again. Let $x' = A(t)x$ with $A(t + T) = A(t)$.

Such a law can in general not be solved by a formula. One is tempted to write $e^{H(t)}$ with $H(t) = \int_0^tA(s)\,ds$. This is right if $A(t)$ commutes with $H(t)$ for every $t$. In general it is wrong: the slope of $H^2$ is $AH + HA$, and not $2AH$. What can one still say?

Look at it only once in each period, as the film does. Let $X(t)$ be the matrix whose columns are the solutions that start in the vectors of the standard basis. So $X(t)x_0$ is the state at the time $t$. ([It exists for all times and is invertible][^exists].)

[^exists]: Quoted here. It is proved with the same step that was repeated for [one future](/read/dev.ana.contract.picard.one-future). It is invertible, because a solution that is $0$ at one time is $0$ at all times.

:::pause
Compare $X(t + T)$ and $X(t)X(T)$. Which law do both satisfy? What are they at $t = 0$?
+++
The slope of $X(t + T)$ is $A(t + T)X(t + T) = A(t)X(t + T)$. The slope of $X(t)X(T)$ is $A(t)X(t)X(T)$. So both satisfy $Y' = A(t)Y$, and at $t = 0$ both are $X(T)$. So they are equal:

$$X(t + T) = X(t)X(T) .$$

In particular $X(kT) = X(T)^k$.
:::

*If one looks only at the times $0, T, 2T, \dots$, the world is moved from one look to the next by one and the same matrix $X(T)$.* Now the theorem on logarithms does its work. Choose $B$ with $e^{TB} = X(T)$, and compare the true motion with the constant law $B$. The quotient $Q(t) = X(t)e^{-tB}$ has the period $T$:

$$\begin{aligned} Q(t + T) &= X(t)X(T)e^{-TB}e^{-tB} \\ &= Q(t) . \end{aligned}$$

So every such law is a constant law, seen from a place that itself moves to and fro and is back after each period. The constant law $B$ may be complex even if everything else is real. Whether all solutions tend to $0$ can be seen from $X(T)$ alone. For $X(kT + s) = X(s)X(T)^k$, and $X(s)$ and its inverse are bounded for $0 \le s \le T$. So all solutions tend to $0$ exactly if the powers of $X(T)$ do, and this happens exactly if [all eigenvalues of $X(T)$ are smaller than one in absolute value](/read/dev.ana.ode.stability.worse-before-better).

::drills periods

:::write whole-proof proof | A logarithm
Prove without looking back that every invertible complex matrix $M$ has a logarithm. You may use that the space is a direct sum of subspaces $V_\mu$, one for each eigenvalue $\mu$, which $M$ keeps and on which $M - \mu$ is nilpotent, and that $L = N - \frac{N^2}2 + \frac{N^3}3 - \cdots$ satisfies $e^L = 1 + N$ for nilpotent $N$.
+++ hint
On $V_\mu$ write $M = \mu(1 + N)$. Where do you use that $M$ is invertible?
+++
It is enough to find a logarithm on each $V_\mu$. Together they give an operator $B$ on the whole space that keeps each $V_\mu$, and $e^B$ is then $M$ on each of them.

As $M$ is invertible, $\mu \ne 0$. So on $V_\mu$ we may write $M = \mu(1 + N)$ with $N = \frac1\mu(M - \mu)$, which is nilpotent. Let $\lambda$ be a complex number with $e^\lambda = \mu$, and let $L = N - \frac{N^2}2 + \cdots$, a finite sum, with $e^L = 1 + N$. The number $\lambda$ commutes with $L$. So $e^{\lambda + L} = e^\lambda e^L = \mu(1 + N) = M$ on $V_\mu$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Over the complex numbers every invertible matrix is an exponential. So there is a constant law that leads there, and a state half way. For size at least one the law is never the only one.
- For $1 + N$ with a nilpotent $N$ the series of the logarithm stops.
- For real matrices of size two a real logarithm exists if the determinant is positive and no eigenvalue is negative, or if the matrix is a negative number times $1$. In all other cases there is none.
- For a linear law with the period $T$ one matrix $X(T)$ leads from each of the times $0, T, 2T, \dots$ to the next, and this matrix decides whether all solutions tend to $0$.
:::

## Problems

:::write swing proof | How to pump a swing
Let $q$ be a continuous real function with $q(t + T) = q(t)$, $T > 0$, and look at $x'' + q(t)x = 0$. A child on a swing changes $q$ by bending the knees. Write the equation as a law for $(x, x')$, and let $X(T)$ be the matrix of one period.

(a) Show that $\det X(T) = 1$. You may use that $d = \det X(t)$ satisfies $d' = \operatorname{tr}(A(t))\,d$.

(b) Let $\tau$ be the trace of $X(T)$. Show that all solutions stay bounded for all $t$ if $|\tau| < 2$.

(c) Show that some solution is not bounded if $|\tau| > 2$.

(d) For $q = 1$ and any $T$ the trace is $2\cos T$. For which $T$ do you expect that a small change of $q$ with the period $T$ can make the swing go higher and higher? What does this say to the child?
+++ hint
(b) What is the characteristic polynomial of $X(T)$? (b) and (c): $X(kT) = X(T)^k$.
+++
(a) $A(t) = \begin{pmatrix} 0 & 1 \\ -q(t) & 0 \end{pmatrix}$ has the trace $0$. So $d$ is constant, and $d(0) = 1$.

(b) The characteristic polynomial is $\lambda^2 - \tau\lambda + 1$. For $|\tau| < 2$ it has two different roots that are not real and conjugate to each other, with the product $1$. So both have the absolute value $1$, and $X(T)$ is diagonalisable. So the entries of all powers $X(T)^k$, with $k$ any integer, are bounded. Write $t = kT + s$ with $0 \le s < T$. Then $X(t) = X(s)X(T)^k$, and $X(s)$ is bounded for these $s$, because it is continuous.

(c) For $|\tau| > 2$ both roots are real and different, with the product $1$. One of them has $|\lambda| > 1$. Take an eigenvector $v$. Then $X(kT)v = \lambda^kv$ is not bounded. As $x$ and $x'$ are the two components, one of them is not bounded. If $x$ were bounded, $x'' = -qx$ would be bounded, say $|x| \le K$ and $|x''| \le L$. Between $t$ and $t + 1$ there is a place where the slope $x'$ is $x(t + 1) - x(t)$, so it is at most $2K$ in absolute value there. From there to $t$ it changes by at most $L$. So $|x'| \le 2K + L$, and both components would be bounded. So $x$ is not bounded.

(d) We quote that for a fixed $T$ the matrix $X(T)$ changes as little as one likes if $q$ changes little enough at all times. If $|2\cos T| < 2$, a small enough change keeps $|\tau| < 2$. So only for $\cos T = \pm1$ can changes as small as one likes do it, that is for $T = \pi, 2\pi, 3\pi, \dots$ The swing itself has the period $2\pi$. *So the quickest rhythm that can work is $T = \pi$: bend and stretch twice in each full swing.* (That a small change can really do it for these $T$ needs a calculation.)
:::

:::write roots-of-one proof | How many ways to stand still
(a) Find all complex matrices $B$ of size $n$ with $e^B = 1$. You may use that $e^B$ is diagonalisable only if $B$ is.

(b) For which $n$ is there a real $B \ne 0$ of size $n$ with $e^B = 1$?

(c) Show that a real matrix of size two has either no real logarithm, or exactly one, or infinitely many. Give an example for each case.
+++ hint
(c) Compare $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ with a rotation.
+++
(a) $1$ is diagonalisable, so $B$ is. For an eigenvalue $\lambda$ we need $e^\lambda = 1$, so $\lambda = 2\pi ik$ with an integer $k$. Conversely every diagonalisable matrix with such eigenvalues will do.

(b) For $n \ge 2$: take $2\pi J$ in the first two coordinates and $0$ in the others. For $n = 1$ the only real number with $e^B = 1$ is $0$, and for $n = 0$ there is only one matrix.

(c) None: a reflection. Infinitely many: a rotation by $\varphi$, with $(\varphi + 2\pi k)J$. Any number $r > 0$ as well, with $\ln r + 2\pi kJ$, and $-r$ with $\ln r + (2k + 1)\pi J$.

If $M$ has a real logarithm and is of none of these kinds, then by "The real maps of the plane" there are three cases. If the eigenvalues are not real, $M$ is a rotation times a number, in another basis, and there are infinitely many logarithms. If they are two different positive numbers, $B$ commutes with $M$, so it is diagonal in the basis of eigenvectors, with real entries whose exponentials are given. So there is exactly one. If $M = \mu(1 + N)$ with $\mu > 0$, $N \ne 0$ and $N^2 = 0$, then $B$ commutes with $N$, so $B = r + sN$ and $M = e^r(1 + sN)$. So $r = \ln\mu$ and $s = 1$, and there is exactly one. *Two positive stretchings that are different leave no room for a hidden turn.*
:::
