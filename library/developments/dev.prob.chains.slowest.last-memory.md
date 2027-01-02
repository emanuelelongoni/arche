---
id: dev.prob.chains.slowest.last-memory
title: What does it forget last?
status: draft
commission: the reading "how-long-take" of the inquiry "chains" in docs/proposals/levels (issue 3234)
mathematics: dev.prob.chains.slowest.last-memory/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.prob.chains.backwards.two-dogs, dev.prob.chains.shuffle.lowest-card]
---

A walker goes round on a ring of places. They begin at a place that we know, and in each step a new toss of a fair coin decides whether they go to the left or to the right.

On a ring with $5$ places they still know something after $4$ steps: they are at their start with the chance $\frac6{16}$, and at each neighbour of it with $\frac1{16}$ only. But the number of places is odd, so [the start is forgotten little by little](/read/dev.prob.chains.forget.six-starts): the chances of all places come as near to $\frac15$ as one likes, though they are never exactly equal.

Now take a ring with $101$ places.

*After how many steps is the start nearly forgotten, so that for every set of places the chance to be there differs by at most one percentage point from its share of the ring?*

:::write guess line | Write your guess
How many steps does it take on $101$ places? And how many on $201$?
:::

::live prob-chains/own-ring

## A number for each place

Up to now we have asked for chances. Now we give each place $x$ a number $f(x)$, a prize for whoever stands there. *What is the average prize one step later?* If one stands at $x$ now, it is
$$(Pf)(x) = \sum_yp_{xy}f(y) .$$
So the matrix $P$ takes a function, written as a column, and makes a new one from it. After $t$ steps the average prize is $(P^tf)(x)$.

For most functions this becomes complicated. But some of them keep their shape.

:::pause
In the [chain with two rooms](/read/dev.prob.chains.forget.six-starts) one goes from the first room to either room with the chance $\frac12$, and from the second one always to the first. Give the first room the number $1$ and the second one $-2$. What is the average one step later, from each room?
+++
From the first room it is $\frac12 \cdot 1 + \frac12 \cdot (-2) = -\frac12$. From the second it is $1$. So $Pf = -\frac12f$. *The function keeps its shape and is multiplied by $-\frac12$.*
:::

If $Pf = \lambda f$ and $f$ is not $0$ everywhere, we call $f$ an *eigenfunction* with the eigenvalue $\lambda$. Then the average after $t$ steps is $\lambda^tf(x)$.

This is one line, and it says a great deal. If the start were forgotten, this average could not depend on $x$. But it is $\lambda^tf(x)$. For two starts $x$ and $y$ the averages differ by $\lambda^t\bigl(f(x) - f(y)\bigr)$. *So as long as $\lambda^t$ is not small, $f$ still tells starts apart at which it has different values.* A constant function tells nothing apart.

:::pause
Let $\lambda \ne 1$, let $\pi$ be stationary, and let $d$ be the distance between the chances after $t$ steps from $x$ and $\pi$. Let $|f|$ be largest at $x$, with the value $M > 0$. The average of $f$ for $\pi$ is $0$. (Why?) How large must $d$ be at least?
+++
The average of $f$ for $\pi$ does not change in a step, and it is multiplied by $\lambda$. So it is $0$. The two averages, $\lambda^tf(x)$ and $0$, differ by $|\lambda|^tM$. But they also differ by at most $M\sum_y|(P^t)_{xy} - \pi_y| = 2dM$. So $d \ge \frac12|\lambda|^t$. *One eigenfunction is enough for a bound from below.*
:::

::drills functions

## Waves on the ring

Which functions on the ring keep their shape? One step later stands the average of the two neighbours. Take a wave that goes round $k$ times, $f(x) = \cos\frac{2\pi kx}n$.

:::pause
Calculate $\frac12\bigl(f(x + 1) + f(x - 1)\bigr)$ with $\cos(a + b) + \cos(a - b) = 2\cos a\cos b$.
+++
It is $\cos\frac{2\pi k}n \cdot \cos\frac{2\pi kx}n$. *So every wave keeps its shape. It is multiplied by $\lambda_k = \cos\frac{2\pi k}n$.* The same holds for the waves with the sine.
:::

The number of the wave runs through $k = 0, 1, \ldots, \frac{n-1}2$. For $k = 0$ the function is constant, with $\lambda = 1$. This one is never forgotten, but it knows nothing about the start.

:::pause
Which of the others lasts longest on an odd ring? Look for the $\lambda_k$ whose absolute value is nearest to $1$. One thinks at once of $k = 1$, the smoothest wave. Try $n = 5$.
+++
For $n = 5$ we have $\lambda_1 = \cos72° \approx 0.31$ and $\lambda_2 = \cos144° \approx -0.81$. So *the fastest wave lasts longest*. In general it is $k = \frac{n-1}2$ with $\lambda = -\cos\frac\pi n$.
:::

:::figure waves
Three waves on a ring with 11 places, now and after 5 steps. The smooth wave has faded to less than half. The one that changes its sign from place to place, except at one spot, is still large.
:::

This wave changes its sign from place to place, except at one spot. For a while it can still say whether the walker is an even or an odd number of steps away from the start. *What is forgotten last is nearly "even or odd".* On an even ring this is not forgotten at all, and there $\lambda = -1$.

For large $n$ we have $\cos\frac\pi n \approx 1 - \frac{\pi^2}{2n^2}$. So one needs a multiple of $n^2$ steps until $\lambda^t$ is small. [And a multiple of $n^2$ is enough for all waves together][^all].

[^all]: Let the walk begin at $0$. The function that is $1$ at $0$ and $0$ elsewhere is $\frac1n\sum_{k=0}^{n-1}\cos\frac{2\pi kx}n$. The waves $k$ and $n - k$ are equal. So after $t$ steps the chance to be at $x$ is $\frac1n + \frac2n\sum_{k=1}^{(n-1)/2}\lambda_k^t\cos\frac{2\pi kx}n$. The distance $d$ from the uniform distribution is half the sum over $x$ of the absolute differences from $\frac1n$, so $d \le \sum_{k=1}^{(n-1)/2}|\lambda_k|^t$. The numbers $|\lambda_k|$ are $\cos\frac{\pi j}n$ with $j = 1, \ldots, \frac{n-1}2$, in another order. As $\cos u \le e^{-u^2/2}$ for $0 \le u < \frac\pi2$, we get for $t \ge 1$ that $d \le \sum_{j\ge1}e^{-\pi^2j^2t/(2n^2)}$. The right side depends only on $\frac t{n^2}$, and it is as small as one likes if this quotient is large.

:::atom ana.finfourier.random-walk | A random walk on a ring
On a ring with an odd number $n \ge 3$ of places let $\rho = \cos\frac\pi n$. After $t$ steps the distance $d$ from the uniform distribution satisfies $\rho^t \le 2d \le \sqrt n\,\rho^t$.
:::

For $n = 101$ a computer finds $8585$ steps until $d \le 0.01$, and for $n = 201$ it finds $34\,004$. *Nearly twice as many places need nearly four times as many steps.* (Exactly twice as many would be an even ring, and there the start is never forgotten.)

Why is it a square? "After $101$ steps the walker has been everywhere" sounds good, but steps to the left and to the right cancel. Count on an endless line, each step to the right as $1$ and to the left as $-1$. The average of the square of the sum after $t$ steps is only $t$. (In $(s_1 + \cdots + s_t)^2$ each $s_i^2$ is $1$, and each product of two different steps is $0$ on average.) So after $101$ steps one is typically ten places away. To come about $n$ places far one needs about $n^2$ steps. ([A gambler who begins in the middle](/read/dev.prob.chains.first.last-hour) finds the same square.)

::drills ring

## All functions together

One eigenfunction gives a bound from below. A bound from above by eigenfunctions must take care of all of them. When are there enough?

Here [the balance between every two states](/read/dev.prob.chains.backwards.two-dogs) helps. Let the chain be in balance with $\pi$, and let all $\pi_x$ be positive. For two functions let
$$\langle f, g\rangle = \sum_x\pi_xf(x)g(x) .$$
This is an inner product, because the weights are positive.

:::pause
Write $\langle f, Pg\rangle$ as a sum over $x$ and $y$. What does the balance $\pi_xp_{xy} = \pi_yp_{yx}$ say about it?
+++
$\langle f, Pg\rangle = \sum_{x, y}\pi_xp_{xy}f(x)g(y)$. As $\pi_xp_{xy}$ is symmetric in $x$ and $y$, one may exchange $f$ and $g$. So $\langle f, Pg\rangle = \langle Pf, g\rangle$. *Balance means that $P$ is a symmetric operator for this inner product.*
:::

And [a symmetric operator has an orthonormal basis of eigenvectors](/read/dev.lin.spectral.symmetric.tilted-ellipse). Every function is a sum of such functions, and each of them is multiplied by its own number.

:::atom prob.chains.reversible | Chains that look the same backwards
Let a chain on $n$ states be in balance with $\pi$, and let all $\pi_x$ be positive. Then there are functions $f_1 = 1, f_2, \ldots, f_n$, orthonormal for $\langle\ ,\ \rangle$, with $Pf_j = \lambda_jf_j$ and real numbers $\lambda_1 = 1$ and $-1 \le \lambda_j \le 1$. For all $k \ge 0$
$$(P^k)_{xy} = \pi_y\sum_{j=1}^n\lambda_j^k\,f_j(x)f_j(y) .$$
:::

The first term of the sum is $\pi_y$. *All that the walk still knows of its start after $k$ steps stands in the other terms.* A term with $|\lambda_j| < 1$ fades at its own rate. One with $\lambda_j = 1$ stays, and one with $\lambda_j = -1$ changes its sign for ever. If all of them fade, the largest $|\lambda_j|$ with $j \ge 2$ decides in the long run for the worst start. From a given start $x$ only the terms with $f_j(x) \ne 0$ count. With one state there is nothing to forget. So let $n \ge 2$, and let $\lambda$ be the largest of the numbers $|\lambda_j|$ with $j \ge 2$.

:::atom prob.mixing.spectral | The time until it is forgotten
Let $n \ge 2$ and $\lambda < 1$, let $\pi_{\min}$ be the smallest $\pi_x$ and $0 < \varepsilon < \frac12$. After $t \ge \frac1{1 - \lambda}\log\frac1{\varepsilon\pi_{\min}}$ steps the distance from $\pi$ is at most $\varepsilon$, for every start. And if it is at most $\varepsilon$ for every start, then $t \ge \left(\frac1{1 - \lambda} - 1\right)\log\frac1{2\varepsilon}$.
:::

The number $\frac1{1 - \lambda}$ is called the *relaxation time*. It decides the time from both sides, up to a logarithm.

:::pause
For the knight and the king on the empty chessboard a computer finds the eigenvalues. The knight has $1$ and $-1$, and all others have an absolute value of at most $0.72$. For the king the largest absolute value apart from $1$ is about $0.930$. Who forgets faster?
+++
The king forgets everything, but slowly. The knight never forgets the colour, because of $-1$. *But apart from the colour the knight forgets much faster than the king.* It makes larger jumps. The computer also shows what the slowest functions of the king look like. There are two independent ones. One is positive on the left half of the board and negative on the right half, and the other one does the same with top and bottom. *So the king forgets last on which side of the board it began.*
:::

For chains that are not in balance there may be too few eigenfunctions, or the numbers $\lambda$ may be complex. But a single eigenfunction still gives the bound from below.

::drills together

:::write whole-proof proof | It cannot be forgotten sooner
Let $\pi$ be a stationary distribution of a chain on finitely many states with the matrix $P$, let $Pf = \lambda f$ with a real number $\lambda \ne 1$ and a real function $f \ne 0$. Prove that for every $t \ge 0$ there are a start $x$ and an event whose chance after $t$ steps differs from the chance for $\pi$ by at least $\frac12|\lambda|^t$.
+++ hint
First calculate the average of $f$ for $\pi$. Then choose $x$ such that $|f(x)|$ is largest.
+++
*The average for $\pi$.* Since $\pi P = \pi$, we have $\sum_x\pi_xf(x) = \sum_x\pi_x(Pf)(x) = \lambda\sum_x\pi_xf(x)$. As $\lambda \ne 1$, this sum is $0$.

*A start.* Let $M$ be the largest value of $|f|$, and $|f(x)| = M > 0$. From $P^tf = \lambda^tf$ we get
$$\lambda^tf(x) = \sum_y(P^t)_{xy}f(y) = \sum_y\bigl((P^t)_{xy} - \pi_y\bigr)f(y) .$$
The absolute value of the right side is at most $M\sum_y|(P^t)_{xy} - \pi_y|$. So this sum is at least $|\lambda|^t$.

*An event.* Half of the sum $\sum_y|(P^t)_{xy} - \pi_y|$ is the distance of the two distributions, and this is the largest difference that an event has. So some event has a difference of at least $\frac12|\lambda|^t$.
:::

:::recall guess
On $101$ places it takes $8585$ steps, and on $201$ places $34\,004$, nearly four times as many. Whoever guessed about as many steps as places has forgotten that left and right cancel. Whoever thought of a square was right. One single wave explains it: the one that changes its sign from place to place, except at one spot. The exact numbers were found by calculating all the chances step by step. This was your guess:
:::

For a ring one can write down all eigenfunctions. For most large sets nobody can. Then one has to bound the time in another way. Often it is enough to [look at two walkers at neighbouring states](/read/dev.prob.chains.sample.hundred-cells). For this one joins pairs of states by lines, such that one can get from every state to every other one, and measures a way by its number of lines. If for every pair of neighbours one step can be connected so that their way is afterwards at most $r$ on average, with one $r < 1$ for all pairs, then all pairs come nearer.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A matrix of chances acts on two sides: on distributions, written as rows, and on prizes, written as columns.
- A function that is not constant and is only multiplied by $\lambda$ in each step is a memory of the start. If $|\lambda| < 1$, it fades like $\lambda^t$.
- Look at negative eigenvalues, too. The last memory can be "even or odd".
- Balance makes the table of the numbers $\pi_xp_{xy}$ symmetric. If all $\pi_x$ are positive, there is a basis of eigenfunctions, orthonormal for the weights $\pi_x$, and these tell everything.
- On a line a fair walk is typically about $\sqrt t$ away from its start after $t$ steps. So it takes about $n^2$ steps to come about $n$ places far.
:::

## Problems

:::write lazy proof | Rest now and then
Let a chain be in balance with $\pi$, let all $\pi_x$ be positive, and suppose that at every state one stays with a chance of at least $\frac12$. Show that no eigenvalue is negative. What is forgotten last on a ring with an odd number $n \ge 3$ of places, if in each step the walker first tosses a fair coin and rests for heads?
+++ hint
Look at the matrix $2P - I$.
+++
The matrix $R = 2P - I$ has the entries $2p_{xy} \ge 0$ for $x \ne y$ and $2p_{xx} - 1 \ge 0$, and its rows have the sum $1$. It is in balance with $\pi$, too. So its eigenvalues are at least $-1$. If $Pf = \lambda f$, then $Rf = (2\lambda - 1)f$. So $2\lambda - 1 \ge -1$ and $\lambda \ge 0$.

If the walker rests with the chance $\frac12$, the waves on the ring keep their shape, with the numbers $\frac12(1 + \lambda_k)$. Now the largest one below $1$ belongs to $k = 1$. *So the smoothest wave is the last memory: on which side of the ring one began.* "Even or odd" is lost quickly.
:::

:::write cube proof | Switches
There are $n \ge 1$ switches. In each step one of them is chosen, each with the same chance, and set by a new toss of a fair coin, on or off. For a set $A$ of switches let $f_A = 1$ if an even number of the switches in $A$ is on, and $f_A = -1$ otherwise. Show that $Pf_A = \left(1 - \frac{|A|}n\right)f_A$. What is forgotten last?
+++ hint
What happens to the average of $f_A$ if a switch in $A$ is set by a coin?
+++
With the chance $1 - \frac{|A|}n$ a switch outside of $A$ is chosen, and $f_A$ does not change. If a switch in $A$ is chosen, the coin makes the number even or odd with the same chance, and the average is $0$. So the average one step later is $\left(1 - \frac{|A|}n\right)f_A$.

These functions are orthogonal for equal weights on all states. For $A \ne B$ there is a switch that is in exactly one of the two sets. If one turns it, the product $f_Af_B$ changes its sign. So the states come in pairs with opposite products, and the sum is $0$. None of the functions is $0$, and there are $2^n$ of them, as many as states. So they form a basis. The largest number below $1$ is $1 - \frac1n$, for the sets with one element. *Forgotten last is the position of a single switch, and there are $n$ memories that fade equally slowly.*
:::

:::write door proof | A narrow door
Let a chain on finitely many states have the stationary distribution $\pi$, and let $A$ be a set of states with $0 < \pi(A) \le \frac12$. Let $q$ be the chance that a walker who is in $A$ with the distribution $\pi$ leaves $A$ in the next step, so $q = \frac1{\pi(A)}\sum_{x \in A,\,y \notin A}\pi_xp_{xy}$. Show that for some start the distance from $\pi$ after $t$ steps is at least $\frac12 - tq$.
+++ hint
Let the walk begin in $A$, distributed like $\pi$ there. Bound the chance to have left $A$ by the time $t$.
+++
Begin at $x \in A$ with the chance $\frac{\pi_x}{\pi(A)}$. At each time the chance to be at $x$ is at most $\frac{\pi_x}{\pi(A)}$. This is true at the beginning. And if it is true at one time for all $x$, then one step later the chance to be at $y$ is at most $\sum_x\frac{\pi_x}{\pi(A)}p_{xy} = \frac{\pi_y}{\pi(A)}$.

So in each step the chance to go from $A$ to the outside is at most $q$. After $t$ steps the walker is outside with a chance of at most $tq$. In equilibrium the chance to be outside is $1 - \pi(A) \ge \frac12$. The difference is at least $\frac12 - tq$. This walk is a mixture of walks that begin at the single places of $A$. So at least one of these has a difference that is as large. *A narrow door makes the memory long: which side one began on.*
:::
