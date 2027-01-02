---
id: dev.top.functions.partition.hats
title: When do local choices give one choice for the whole space?
status: draft
commission: the reading "how-local-functions-added-up" of the inquiry "functions-enough" in docs/proposals/levels
mathematics: dev.top.functions.partition.hats/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

*Task one.* For each point $z$ of the circle $|z| = 1$ in the complex numbers choose a number $w$ with $w^2 = z$, so that $w$ changes continuously with $z$. Near each point this can be done, [in two ways][^near]. Now start at $z = 1$ with $w = 1$ and go round once. When $z$ has turned by the angle $t$, your $w$ has turned by $\frac t2$. So you come back with $w = -1$.

[^near]: For $u \ne -1$ on the circle let $F(u) = \frac{1 + u}{|1 + u|}$. Then $F(u)^2 = \frac{1 + u}{1 + \overline u} = u$. Near $-1$ take $i F(-u)$. On an arc, and also along a walk, the quotient of two continuous choices is $1$ or $-1$ and continuous, so it is constant. Hence there are exactly two choices, $w$ and $-w$, and the value at the start decides which one it is.

*Task two.* Walk round the circle in a corridor. At the point $z$ the floor has the height $g(z)$ and the ceiling the height $h(z)$. Both have steps at irregular places. Your head has to stay strictly between them, [at a height that changes continuously][^corridor]. Near each point some constant height will do.

[^corridor]: ![corridor]
  Floor and ceiling jump, the head does not. Near each point there is a constant height that fits.

Both tasks can be done near each point. Can they be done all the way round?

:::write guess line | What is the difference?
The first task fails, and the second always succeeds. What could be the reason? Write one line.
:::

## Why there is no root on the circle

First let us make sure that no clever choice helps in task one. Suppose that $w(z)$ is continuous on the whole circle with $w(z)^2 = z$. Compare the values at two opposite points, and let $q(z) = \frac{w(-z)}{w(z)}$. Then
$$q(z)^2 = \frac{-z}z = -1.$$
So $q(z)$ is $i$ or $-i$. It is continuous, and the circle is in one piece. So $q$ is *constant*. But $q(-z) = \frac{w(z)}{w(-z)} = \frac1{q(z)}$. If $q$ is constant, then $q^2 = 1$. This is a contradiction.

:::atom top.functions.false-local-choice | Not true
"If a continuous choice is possible near each point, it is possible on the whole space."
:::

## Averages

What does one do with several heights in the corridor? Near $p$ the height $1$ fits, and near $p'$ the height $2$. Where both fit, every height *between* them fits too. So on a stretch where both fit, one can go up gradually from $1$ to $2$. With roots this is hopeless. The mean of $w$ and $-w$ is $0$, and $0$ is a root of nothing on the circle.

Call a set of allowed values *convex* if with any two points it contains the segment between them. Then it contains [every average of finitely many of its points][^mean], with any positive weights whose sum is $1$. *This is the difference between the two tasks.*

[^mean]: For three points $a, b, c$ with the weights $\alpha, \beta, \gamma$ first take the average of $a$ and $b$ with the weights $\frac\alpha{\alpha + \beta}$ and $\frac\beta{\alpha + \beta}$. The average of all three lies on the segment from it to $c$. In the same way one goes on from three points to four, and so on.

So we want to average local choices, with weights that change from place to place. Let open sets $U_1, U_2, \dots$ cover the space, with a choice $s_i$ on each $U_i$. We need continuous functions $\rho_i \ge 0$ with $\rho_1 + \rho_2 + \dots = 1$ everywhere, and [each $\rho_i$ must be $0$ outside $U_i$][^outside], for there $s_i$ is not defined.

[^outside]: The average is then $\rho_1 s_1 + \rho_2 s_2 + \cdots$, where a term counts as $0$ outside its set $U_i$. If there are infinitely many sets, only finitely many weights may be positive at each point. For the average to be continuous we shall ask for more: around each point there has to be an open set on which only finitely many are at work.

## A hat for each set

Take the line and the three open sets $x < 1$, $0 < x < 3$ and $x > 2$. How deep does a point lie in an open set? A good measure is its distance from the outside, but not more than $1$. This gives three [continuous functions][^depth] $a_1, a_2, a_3$, each positive exactly on its set. The graph of such a function sits like a hat on its set. At each point at least one of them is positive. So divide by their sum, and the weights are found?

[^depth]: If a set is the whole space, let its function be $1$ everywhere.

Let us test this at the first two sets. For $0 < x < 1$ we get $a_1 = 1 - x$ and $a_2 = x$, with the sum $1$. Suppose that the choice on the second set is $s_2(x) = \frac1x$. This is allowed, for $s_2$ is defined only for $0 < x < 3$. Its share is $x \cdot \frac1x = 1$, up to the border $0$. And at $0$ it is gone at once. *The average jumps.*

The weight was too large near the border for this choice. And we do not know how fast the choices grow. We are safe with *every* continuous choice if the weight is $0$ not only outside $U_i$, but already some way before the border.

:::pause
How can one change the functions $a_i$, so that each becomes $0$ before it reaches the border of its set, and at each point one of them is still positive?
+++
Cut off what is small compared with the others. At each point let $a$ be the greatest of the $a_i$, and keep of each $a_i$ only what exceeds $\frac12 a$. The greatest one always survives. And near the border of $U_i$ the function $a_i$ is small while $a$ is not.
:::

So let $a(x)$ be the greatest of the numbers $a_i(x)$. It is positive and continuous. Let
$$\begin{aligned} b_i &= \max \left( 0, \; a_i - \tfrac12 a \right), \\ \rho_i &= \frac{b_i}{b_1 + b_2 + \cdots}. \end{aligned}$$

::live top-functions/hats

For example, at $x = 0.4$ we have $a_1 = 0.6$ and $a_2 = 0.4$, so $a = 0.6$. Then $b_1 = 0.3$ and $b_2 = 0.1$, and the weights are $\frac34$, $\frac14$ and $0$.

*Why does $\rho_i$ end before the border?* Where $\rho_i$ is not $0$, we have $a_i \ge \frac12 a$. The points with this property form a *closed* set, and as $a$ is positive, it lies inside $U_i$. So each point outside $U_i$ has an open set around it on which $\rho_i$ is $0$.

:::atom top.functions.partition | Weights with the sum one
Let open sets $U_i$ cover a space with a distance. There are continuous functions $\rho_i \ge 0$ with the sum $1$ such that

- the closure of the set where $\rho_i$ is not $0$ lies in $U_i$, and
- near each point only finitely many of the $\rho_i$ are at work: it has an open set around it on which all others are $0$.
:::

Such weights are called a *partition of unity*. Here it is *subordinate* to the covering by the sets $U_i$.

If there are finitely many sets, we have just proved it. If the space is compact, finitely many of the $U_i$ already cover it, and the others get the weight $0$. For all other spaces with a distance one first needs [smaller open sets of which only finitely many come near each point](/atom/top.metrisation.paracompact). They exist for every covering, and we use this without a proof. For each $i$ unite those of the smaller sets that were assigned to $U_i$, and call the union $V_i$. The sets $V_i \subseteq U_i$ are open and cover the space, and still only finitely many of them come near each point. For the $V_i$ the construction above works as it stands, since near each point the greatest depth and the sum are taken over finitely many functions.

::drills weights-at-a-point

## Now walk all the way round

:::atom top.functions.convex-choice | Local choices from convex sets
Let $X$ be a space with a distance, and for each $x$ let $C_x$ be a convex set of allowed values in $\mathbb R^m$. Suppose that each point has an open set around it with a continuous choice $s(x) \in C_x$ on it. Then there is a continuous choice on all of $X$.
:::

Take the open sets of the assumption as a covering, one $U_p$ for each point $p$, with a choice $s_p$, and weights $\rho_p$ for this covering. Let
$$s = \sum_p \rho_p s_p.$$
Each term is continuous on all of $X$: [inside $U_p$ this is clear, and around a point outside it is $0$][^glue]. Near each point only finitely many terms are at work, so the sum is continuous. And at each $x$ the value $s(x)$ is an average of finitely many points of $C_x$. So it lies in $C_x$.

[^glue]: Here we need that the weight ends before the border. With the first attempt the term could jump there.

In the corridor the allowed heights at $z$ are the numbers strictly between $g(z)$ and $h(z)$. They form an interval, and an interval is convex. *So one can always walk all the way round*, however irregular the steps are, if only near each point some constant height fits.

:::pause
Why is it important that near each *point* only finitely many weights are at work, and not only at each point? Take the interval from $0$ to $1$ and a row of hats with the height $1$ at $1, \frac12, \frac13, \dots$ Between $\frac1{n + 1}$ and $\frac1n$ one hat falls in a straight line from $1$ to $0$ and the next one rises from $0$ to $1$, and all others are $0$. At $0$ all hats are $0$. The weights are $1 - x$, with the choice $0$, and $x$ times each hat, with the choice $n$ for the hat at $\frac1n$.
+++
At each $x$ at most three weights are positive, and the sum of all is $1$. At $\frac1n$ the average is $\frac1n \cdot n = 1$. At $0$ it is $0$. So the average jumps, though every single term is continuous. Near $0$ infinitely many hats are at work.
:::

:::recall guess
The second task succeeds because the average of two allowed heights is allowed. The average of two different roots is not a root, so this way is closed for the first task. Whether there is a continuous root then depends on the space. On the whole circle there is none, but on the circle without one point there is.
:::

::drills may-one-average

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On a space with a distance, continuous local choices in $\mathbb R^m$ can be averaged to one continuous choice for the whole space if the sets of allowed values are convex.
- For every open covering of a space with a distance there are continuous weights with the sum $1$, each inside its own set.
- A weight that ends before the border of its set is safe for every local choice. If only finitely many sets come near each point, take the distance from the outside, at most $1$, and keep only what exceeds half of the greatest one. Then divide by the sum. For other coverings first choose smaller sets.
- Two different square roots of a number cannot be averaged to a root, and on the whole circle there is no continuous choice of roots.
:::

## Problems

:::write between proof | A continuous function between two others
Let $X$ be a space with a distance. The functions $g$ and $h$ need not be continuous.

(a) Each point of $X$ has an open set around it on which $g$ is bounded above. Show that there is a continuous function $f \ge g$.

(b) Let $g(x) < h(x)$ for all $x$, and for each number $c$ let the points with $g(x) < c$ and those with $h(x) > c$ form open sets. Show that there is a continuous $f$ with $g < f < h$.

(c) Suppose that $X$ is not compact. Show that there is a function $g$ as in (a) that is not bounded above on $X$.
+++ hint
What is allowed at $x$, and what is a very simple local choice?
+++
(a) Allowed at $x$ are all numbers $\ge g(x)$. They form a convex set. Around each point there is an open set on which $g$ is at most some $c$, and there the constant $c$ is an allowed choice. So there is a continuous choice on $X$.

(b) Allowed are the numbers strictly between $g(x)$ and $h(x)$, a convex set. Let $p$ be a point, and choose $c$ with $g(p) < c < h(p)$. The points with $g(x) < c$ and $h(x) > c$ form an open set around $p$, and on it the constant $c$ is allowed.

(c) A space with a distance that is not compact has [an unbounded continuous function](/read/dev.top.compact.tietze.two-thirds) $u$. Let $g = |u|$. Around each point $p$ there is an open set on which $g$ is at most $|u(p)| + 1$. But $g$ is not bounded above.
:::

:::write memory proof | From memory
Let the open sets $U_1, \dots, U_n$ cover a space with a distance. Construct continuous functions $\rho_1, \dots, \rho_n \ge 0$ with the sum $1$ such that the closure of the set where $\rho_i \ne 0$ lies in $U_i$. Then prove the theorem on local choices from convex sets for a compact space with a distance.
+++ hint
Begin with the distance from the outside of $U_i$.
+++
Let $a_i(x)$ be the smaller of $1$ and the distance of $x$ from the outside of $U_i$, and $a_i = 1$ if $U_i$ is the whole space. It is continuous and positive exactly on $U_i$. Let $a$ be the greatest of the $a_i$. It is continuous, and positive since the $U_i$ cover the space. Let $b_i = \max(0, a_i - \frac12 a)$. At each point some $a_i$ is equal to $a$, so $b_i > 0$, and the sum $b$ of all $b_i$ is positive. Let $\rho_i = \frac{b_i}b$. The points with $a_i \ge \frac12 a$ form a closed set. It contains all points with $\rho_i \ne 0$, and it lies in $U_i$ because $a > 0$.

Now let $X$ be compact, with convex sets $C_x$ and a local choice $s_p$ on an open $U_p$ around each point $p$. Finitely many of the $U_p$ cover $X$. Take weights for them, and let $s = \sum \rho_p s_p$, where a term is $0$ outside $U_p$. Each term is continuous on $U_p$, and it is $0$ on the open set of all points outside the closure of the set where $\rho_p \ne 0$. These two open sets cover $X$. So the term is continuous on $X$. The value $s(x)$ is an average of points of $C_x$, so it belongs to $C_x$.
:::

:::write higher-roots proof | Roots of higher order
Let $n \ge 2$. Show that there is no continuous function $w$ on the circle $|z| = 1$ with $w(z)^n = z$ for all $z$. Where does your proof fail if the circle is replaced by the circle without one point?
+++ hint
Compare $w$ at $z$ and at $\zeta z$, where $\zeta$ is the point of the circle that belongs to one $n$-th of the full angle.
+++
Let $\zeta = \cos \frac{2 \pi}n + i \sin \frac{2 \pi}n$. Then $\zeta^n = 1$ and $\zeta \ne 1$. Suppose that $w$ exists, and let $q(z) = \frac{w(\zeta z)}{w(z)}$. Then $q(z)^n = \frac{\zeta z}z = \zeta$. So $q$ has only finitely many possible values. It is continuous, and the circle is connected, so $q$ is a constant $c$ with $c^n = \zeta$. Now go once round in $n$ steps:
$$\begin{aligned} 1 = \frac{w(\zeta^n z)}{w(z)} &= q(\zeta^{n - 1} z) \cdots q(\zeta z) \, q(z) \\ &= c^n = \zeta. \end{aligned}$$
This is a contradiction.

On the circle without one point, $\zeta z$ may be the missing point, so $q$ is not defined everywhere. And there is a root there: let the angle of $z$ run between the two ends, and divide it by $n$.
:::
