---
id: dev.ana.operators.exponential.carousel
title: What can one do in a space whose points are maps?
status: draft
commission: the reading "maps-as-points" of the inquiry "operators" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.operators.exponential.carousel/checks/
mathematics: dev.ana.operators.exponential.carousel/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

What is $e$ to the power of a quarter turn?

One can multiply $e$ by itself three times, but surely not "a quarter turn" times. And yet you have sat inside the answer, as a child.

Stand on [a carousel][^ride] that turns steadily, to the left if one looks from above. Let $x$ be the arrow from the centre to you. In every moment you move at a right angle to $x$, and the farther out you stand, the faster. In suitable units your velocity is the arrow $x$ itself, given a quarter turn to the left. Write $J$ for this quarter turn. So

$$x' = Jx .$$

[^ride]: ![ride]
  At each place the arrow of the velocity is the place itself, turned by a quarter and here drawn shorter. In red one rider and the velocity of this rider.

Now compare this with money in [a generous bank][^bank]. There the growth in every moment is the money itself, times a number $a$. The law is $x' = ax$, and we know what comes out: $x(t) = e^{ta}x(0)$.

[^bank]: The bank that pays at every moment: [What is $e$?](/read/dev.ana.series.e.the-generous-bank) That up to a factor $e^t$ is the only function that is its own slope, we saw [with the sign of slopes](/read/dev.ana.deriv.sign.under-your-feet).

It is the same law. Only the number $a$ has become a map.

:::write guess line
Suppose that one may write $x(t) = e^{tJ}x(0)$ for the ride on the carousel. What must the map $e^{tJ}$ do with the plane? And for which $t > 0$ is it for the first time the map that does nothing?
:::

## Steps at right angles

The number $e^a$ is the sum of the series $1 + a + \frac{a^2}2 + \frac{a^3}6 + \cdots$. In it one multiplies, takes multiples and adds. All this one can do with the map $tJ$, too. To multiply means to do one after the other, and $1$ is the map that does nothing. So let us try

$$e^{tJ}x = x + tJx + \frac{t^2}2J^2x + \frac{t^3}6J^3x + \cdots$$

:::aloud
$x' = Jx$ | x prime is J x
$e^{tJ}x$ | e to the t J, applied to x
$L(V, W)$ | L of V and W
:::

Every $J$ is a quarter turn more. So for $t > 0$ this is [a way of straight pieces][^steps], and at each corner one turns to the left by a right angle. The pieces have the lengths $1, t, \frac{t^2}2, \frac{t^3}6, \dots$, if $x$ has the length $1$.

[^steps]: ![steps]
  The way for $t = 1.2$. The first piece leads from the centre to the place $x$. The arc belongs to the circle of radius $1$, and the red line leads to the end of the way.

:::pause
In the picture the way ends on the circle. Why, and where? Two quarter turns are a half turn, $J^2 = -1$. Collect the pieces in the direction of $x$ and the pieces in the direction of $Jx$.
+++
$J^2 = -1$, $J^3 = -J$, $J^4 = 1$, and then it begins again. So

$$e^{tJ}x = \Bigl(1 - \frac{t^2}2 + \frac{t^4}{24} - \cdots\Bigr)x + \Bigl(t - \frac{t^3}6 + \cdots\Bigr)Jx .$$

The second is [the series of the sine](/read/dev.ana.deriv.taylor.wandering-centre), and the first is its slope, the cosine. So $e^{tJ}x = \cos t \cdot x + \sin t \cdot Jx$. This is the arrow $x$, turned by the angle $t$.
:::

:::recall guess
$e^{tJ}$ turns the plane by the angle $t$. For the first time everybody is back after $t = 2\pi$.
:::

::live ana-operators/pieces

So $e$ to the power of a quarter turn, $e^J$, is a turn by the angle $1$, a little less than a sixth of a round. One full round is $e^{2\pi J} = 1$, and half a round is $e^{\pi J} = -1$. If one writes $i$ for the quarter turn, this is [the famous formula][^euler] $e^{\pi i} = -1$.

[^euler]: One may read the plane as the complex numbers. Then $i(a + bi) = -b + ai$, so multiplying by $i$ is the quarter turn to the left. What the quarter turn (there it goes to the right) has to do with $i$ even without this reading: [What does an eigenvalue depend on?](/read/dev.lin.invariant.field.quarter-turn)

But we have been bold. We added infinitely many *maps*. What does it mean that a series of maps converges? And why should the sum solve the equation?

## Maps with a length

For limits one needs distances. A map $T$ that is [linear and continuous][^bounded] has a length, its norm $\|T\|$: the least factor with $\|Tx\| \le \|T\|\,\|x\|$ for all $x$. So two maps are close if they do nearly the same to *all* vectors of length at most $1$.

[^bounded]: For a linear map this means that there is such a factor at all. One calls it *bounded*. [When is a linear map continuous?](/read/dev.ana.operators.bounded.hairs-breadth)

:::atom ana.operators.space | Maps as points
Let $U$, $V$ and $W$ be normed spaces. The bounded linear maps from $V$ to $W$ form a vector space $L(V, W)$, and $\|T\|$ is a norm on it.

- If $T$ goes from $U$ to $V$ and $S$ from $V$ to $W$, then $\|ST\| \le \|S\|\,\|T\|$.
- If $W$ is complete, so is $L(V, W)$.
:::

The first point has a proof in one line: $\|S(Tx)\| \le \|S\|\,\|Tx\| \le \|S\|\,\|T\|\,\|x\|$. It cannot be sharpened to an equation.

:::pause
Find two maps of the plane that are both not $0$, and whose product $ST$ is $0$.
+++
Let both be the map $N$ with $N(s, v) = (v, 0)$. It takes $(s, v)$ to $(v, 0)$, and this to $(0, 0)$. So $N \ne 0$, but $N^2 = 0$.
:::

The second point looks like work. But it is nearly known. [The bounded functions][^functions] on a set, with values in a complete space, form a complete space. Now a linear map is known by what it does to the vectors of length at most $1$, and there it is a bounded function. Its norm is the least upper bound of the lengths of its values there.

[^functions]: The distance of two of them is the least upper bound of all gaps. [A space made of maps](/read/dev.ana.exchange.limits.syrup-and-water)

:::pause
Let $T_1, T_2, \dots$ be bounded linear maps such that any two late ones are as close in this distance as we like. Then they have a limit among the bounded *functions* on the ball of the vectors of length at most $1$. What is still to be shown?
+++
That the limit comes from a *linear* map. For any $x$ take a small $r > 0$ such that $rx$ lies in the ball. So $T_nx = \frac1rT_n(rx)$ converges, too. Call the limit $Tx$. In

$$T_n(x + y) = T_nx + T_ny, \qquad T_n(cx) = c\,T_nx$$

let $n$ grow. An equation between limits stays an equation. So $T$ is linear. On the ball it is a bounded function, and there the $T_n$ converge to it uniformly, that is, in the norm.
:::

Nothing was asked of $V$. It is enough that the place where the values live is complete.

::drills length

## Three old tools

From here on let $V$ be a complete normed space, and $A$ a bounded linear map from $V$ to itself. We want to add $1 + A + \frac{A^2}2 + \frac{A^3}6 + \cdots$ Since $\|A^k\| \le \|A\|^k$, the lengths of the terms are at most those of the series of the *number* $e^{\|A\|}$. The sum of the lengths is finite, and the space is complete, so the series of maps [converges][^absolute], and the norm of its sum is at most $e^{\|A\|}$.

[^absolute]: In a complete space a series converges if the lengths of its terms have a finite sum. [May one add infinitely many numbers in any order?](/read/dev.ana.exchange.double-sum.coins-and-debts)

:::atom ana.operators.exponential | The exponential of a map
For a bounded linear map $A$ of a complete normed space $V$ let $e^A = 1 + A + \frac{A^2}2 + \frac{A^3}6 + \cdots$

- The series converges, and $\|e^A\| \le e^{\|A\|}$.
- If $AB = BA$, then $e^{A + B} = e^Ae^B$. So $e^{-A}$ undoes $e^A$.
- The slope of $e^{tA}$ as a function of $t$ is $Ae^{tA} = e^{tA}A$.
- For each $p$ in $V$ the function $x(t) = e^{tA}p$ is the only one on the whole line with $x' = Ax$ and $x(0) = p$.
:::

One series solves every law $x' = Ax$ with a bounded linear map $A$ that does not change in time. It does not matter whether $V$ is a plane or a space of functions.

::live ana-operators/pieces show=own

:::write exchanges proof | Three tools
Prove the last three points. All that you need are tools that you know. Say each time which one you use, and why it may be used.

1. Multiply out $e^Ae^B$. Which table of maps do you get? In what order must one add it to see $e^{A + B}$? Where does $AB = BA$ enter?
2. Differentiate $e^{tA}$ term by term. Why is this allowed?
3. Let $y$ be *any* solution with $y(0) = p$. Look at $z(t) = e^{-tA}y(t)$. What is its slope? What follows?
+++ hint
For the third part: the product rule holds here with its usual proof, because $\|Tv\| \le \|T\|\,\|v\|$.
+++
1. The table has in row $j$ and column $k$ the map $\frac{A^jB^k}{j!\,k!}$. Every finite part has a sum of lengths of at most $e^{\|A\|}e^{\|B\|}$. So [every order gives the same sum](/read/dev.ana.exchange.double-sum.coins-and-debts), also for vectors in a complete space. By rows it is $e^Ae^B$, because multiplying by a fixed map is continuous. By diagonals $j + k = n$ we get $\sum_{j + k = n}\frac{A^jB^k}{j!\,k!} = \frac{(A + B)^n}{n!}$, the binomial theorem. It collects for example $AB$ and $BA$ into $2AB$, and for this they must be equal. With $B = -A$ we get $e^Ae^{-A} = e^0 = 1$.
2. The first term does not change. For $k \ge 1$ the slope of $\frac{t^kA^k}{k!}$ is $\frac{t^{k - 1}A^k}{(k - 1)!}$. For $|t| \le R$ its length is at most $\frac{R^{k - 1}\|A\|^k}{(k - 1)!}$, and these numbers have a finite sum. So [one may differentiate term by term](/read/dev.ana.exchange.derivative.stairs-and-diagonal) between $-R$ and $R$, for every $R$. In all terms of the new series one can take out an $A$, on the left or on the right.
3. By part 2 $x(t) = e^{tA}p$ is a solution. For $z$ we get $z'(t) = -e^{-tA}Ay(t) + e^{-tA}Ay(t) = 0$. [A slope that is $0$ everywhere](/read/dev.ana.deriv.sign.under-your-feet) leaves $z$ constant, also for vectors: a bound $0$ for the speed bounds the way by $0$. So $e^{-tA}y(t) = z(0) = p$. Apply $e^{tA}$: by part 1, $y(t) = e^{tA}p$.
:::

::proofs only

The last step is worth a second look. We did not compare two solutions. We *undid* the motion: seen from the carousel, a rider does not move.

:::note
*Another way to the only solution.* In $\mathbb R^n$ [the present fixes the future](/read/dev.ana.contract.picard.one-future) for many laws that are not linear, too. There the solution is found by correcting a wrong motion again and again. Try it with $x' = Ax$, and begin with the motion that stands still at $p$. The corrected motions are $p$, then $p + tAp$, then $p + tAp + \frac{t^2}2A^2p$: the partial sums of our series.
:::

::drills exponential

## First the one, then the other

:::atom ana.operators.false-exponential | As for numbers?
For all real $2$ by $2$ matrices $A$ and $B$ we have $e^{A + B} = e^Ae^B$.
:::

:::pause
Test it with $A = \begin{pmatrix}0 & 1\\0 & 0\end{pmatrix}$ and $B = \begin{pmatrix}0 & 0\\1 & 0\end{pmatrix}$. You need not calculate $e^{A + B}$.
+++
$A^2 = 0$ and $B^2 = 0$. So the series stop: $e^A = 1 + A$ and $e^B = 1 + B$. Hence

$$e^Ae^B = \begin{pmatrix}2 & 1\\1 & 1\end{pmatrix}, \qquad e^Be^A = \begin{pmatrix}1 & 1\\1 & 2\end{pmatrix} .$$

If the claim were true, both would be $e^{A + B} = e^{B + A}$. But they are different.
:::

One can see what the claim forgets. $e^A$ is what the law $x' = Ax$ does in one unit of time. So $e^Ae^B$ says: first follow the law $B$ for one unit, and then the law $A$ for one unit. But $e^{A + B}$ says: follow *both at once*. After following $B$ you stand at another place. If $AB \ne BA$, what $A$ does there need not fit with what it would have done before.

And yet, what if one changes between the two very often, always for a very short time? The problem "A little of each" has the answer.

::live ana-operators/in-turn

::drills order

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Bounded linear maps are points of a normed space. It is complete if the values lie in a complete space.
- $\|ST\| \le \|S\|\,\|T\|$. So a series of numbers can bound a power series of maps.
- For a bounded linear map $A$ of a complete space $e^{tA}p$ is the only solution of $x' = Ax$ with $x(0) = p$.
- The proof puts together what we knew: adding a table in any order, differentiating term by term, the product rule, and that slope $0$ means constant.
- $e^{A + B} = e^Ae^B$ is true if $A$ and $B$ commute. In general it is false.
:::

## Problems

:::write forgets proof | Integrating again and again
Let $V$ be the space of the continuous functions on $0 \le x \le 1$, with the largest value $\|f\|$ of $|f(x)|$ as length. It is complete. Let $T$ be the map that takes $f$ to its area up to $x$, where what lies below the axis counts as negative: $(Tf)(x) = \int_0^xf(s)\,ds$.

1. Find $\|T\|$ and $\|T^2\|$, and then $\|T^n\|$ for all $n$.
2. Let $\lambda$ be any number, however large. Show that the series $S = 1 + \lambda T + \lambda^2T^2 + \cdots$ converges, and that $S(1 - \lambda T) = (1 - \lambda T)S = 1$.
3. Conclude that the equation $f(x) = g(x) + \lambda\int_0^xf(s)\,ds$ has exactly one solution $f$ in $V$ for every $g$ in $V$. Which one is it for $g = 1$?
+++ hint
How large can $(T^nf)(x)$ be if $f$ is never larger than $1$ in size? Try the constant function $1$.
+++
1. If $|f| \le 1$ everywhere, then $|(Tf)(x)| \le x$, then $|(T^2f)(x)| \le \int_0^xs\,ds = \frac{x^2}2$, and so on: $|(T^nf)(x)| \le \frac{x^n}{n!}$. The constant function $1$ reaches this. So $\|T^n\| = \frac1{n!}$. In particular $\|T\| = 1$ and $\|T^2\| = \frac12$, which is less than $\|T\|^2$.
2. The lengths are $\frac{|\lambda|^n}{n!}$, with the sum $e^{|\lambda|}$. So the series converges in the complete space $L(V, V)$. The product with a fixed bounded map is continuous, so one may multiply term by term. In $S - S\lambda T$ all terms but the first cancel, and in $S - \lambda TS$, too.
3. The equation says $(1 - \lambda T)f = g$. By part 2 it holds exactly if $f = Sg$. For $g = 1$ this is $\sum\lambda^n\frac{x^n}{n!} = e^{\lambda x}$. So the exponential function comes out of the equation $f = 1 + \lambda Tf$, that is $f' = \lambda f$ and $f(0) = 1$.
:::

:::write alternate proof | A little of each
Let $A$ and $B$ be bounded linear maps of a complete normed space, and $c = \|A\| + \|B\|$.

1. Let $n \ge 1$, and let $S$ and $T$ be bounded linear maps with $\|S\| \le e^{c/n}$ and $\|T\| \le e^{c/n}$. Show that $\|S^n - T^n\| \le n\,e^c\,\|S - T\|$.
2. Show that $(1 + \frac An)^n$ converges to $e^A$. You may use $0 \le e^s - 1 - s \le s^2e^s$ for $s \ge 0$.
3. Show that $(e^{A/n}e^{B/n})^n$ converges to $e^{A + B}$, whether $A$ and $B$ commute or not.
4. Say in words what the second and the third part mean for somebody who follows the laws $x' = Ax$ and $x' = Bx$.
+++ hint
Go from $S^n$ to $T^n$ by exchanging one factor at a time: $S^n - T^n$ is the sum of all $S^k(S - T)T^{n - 1 - k}$. In the third part compare both $e^{A/n}e^{B/n}$ and $e^{(A + B)/n}$ with $1 + \frac{A + B}n$.
+++
1. In $\sum_{k = 0}^{n - 1}S^k(S - T)T^{n - 1 - k}$ neighbours cancel, and $S^n - T^n$ is left. Each of the $n$ terms has at most the length $(e^{c/n})^{n - 1}\|S - T\| \le e^c\|S - T\|$.
2. Let $S = e^{A/n}$ and $T = 1 + \frac An$. Then $\|S\| \le e^{c/n}$, and $\|T\| \le 1 + \frac cn \le e^{c/n}$. In $S - T$ all terms from the third on are left, so with $s = \frac cn$ its length is at most $e^s - 1 - s \le \frac{c^2}{n^2}e^c$. By part 1 the distance of the powers is at most $\frac{c^2e^{2c}}n$, which goes to $0$.
3. Multiply out $e^{A/n}e^{B/n}$. The first terms are $1 + \frac{A + B}n$. All others together have at most the length $e^s - 1 - s$ with $s = \frac cn$, for this is what is left of $e^{\|A\|/n}e^{\|B\|/n}$. For $e^{(A + B)/n}$ the same is true. So the two maps differ by at most $\frac{2c^2}{n^2}e^c$. Both have at most the norm $e^{c/n}$. By part 1 their $n$-th powers differ by at most $\frac{2c^2e^{2c}}n$, and the second of these powers is $e^{A + B}$.
4. Part 2: move in $n$ straight steps, and look up the velocity anew before each step. With many short steps one comes close to the true way. Part 3: follow $A$ and $B$ in turn, each for the $n$-th part of the time. With many short turns one comes close to following both at once.
:::
