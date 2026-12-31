---
id: dev.ana.duality.alaoglu.one-question-at-a-time
title: How does one get compactness back?
status: draft
commission: the reading "how-get-compactness-back" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.duality.alaoglu.one-question-at-a-time/checks/
mathematics: dev.ana.duality.alaoglu.one-question-at-a-time/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Let $w_n$ be the function that is $n$ on the interval from $0$ to $\frac1n$ and $0$ elsewhere. The area under its graph is $1$. Use it as an instrument for continuous functions $h$ on the interval from $0$ to $1$:

$$L_n(h) = \int_0^1w_n(t)\,h(t)\,dt = \text{the mean of } h \text{ between } 0 \text{ and } \tfrac1n .$$

For growing $n$ this tends to $h(0)$. So the instruments have a perfectly good limit: $L(h) = h(0)$, "look at the point $0$". But no function can do the same job. [The $w_n$ become higher and narrower without end][^needle], and no function $w$ satisfies $\int wh = h(0)$ for all continuous $h$.

[^needle]: ![needles]
  $w_1$, $w_2$, $w_4$, $w_8$. What they tend to is called the *Dirac measure* at $0$, or the delta function, though it is no function.

:::write guess line
Here one could see the limit at once. Now somebody gives you *any* sequence of linear instruments that never show more than $\max|h|$ in size. Must some of them, infinitely many, have a limit in this sense: that for every $h$ the reported numbers converge? Guess, and say what makes you doubt.
:::

## One question at a time

Think of the instruments as the rows of an endless table, and of the vectors as its columns. In the row of $L_n$ and the column of $h$ stands the number $L_n(h)$. In a single column all numbers are bounded, by $\max|h|$.

:::pause column
Look at one column only. What does the theorem of Bolzano and Weierstrass say about its numbers?
+++
There is a subsequence of rows for which the numbers of this column converge. The other rows we cross out. Infinitely many are left.
:::

Go to the second column. From the rows that are left choose again infinitely many for which the second column converges as well. The first one goes on converging, for crossing out rows does no harm to it. And so on, column by column.

But now comes the difficulty. After every step infinitely many rows are left, but after *all* steps [perhaps none][^none]: each row may be crossed out some day.

[^none]: For example if the $k$th step crosses out the $k$th row and keeps all later ones.

::live ana-banach/diagonal

:::pause diagonal
How does one get an endless list of rows that is good for all columns at once?
+++
Take the first row that is left after the first step, then a later row that is left after the second step, then a later one that is left after the third, and so on. From its $k$th member on, this list consists of rows that have survived the $k$th step. So in the $k$th column its numbers converge. The first $k - 1$ members may have survived this step or not. For convergence finitely many members at the beginning do not count.
:::

This is the *diagonal choice*. It serves countably many columns. The continuous functions are more than that. How do we get the others?

:::write dense proof | From many vectors to all
Let $x_1, x_2, \dots$ be vectors that come near to every vector of a normed space $X$. Let $f_k$ be linear functions on $X$ with $\|f_k\| \le 1$, such that $f_k(x_i)$ converges for each $i$. Show that $f_k(x)$ converges for every $x$ in $X$, and that the limit $f(x)$ is linear with $\|f\| \le 1$.
+++ hint
Take an $x_i$ near $x$. By how much can $f_k(x)$ and $f_k(x_i)$ differ?
+++
Let $\varepsilon > 0$, and choose $i$ with $\|x - x_i\| \le \varepsilon$. Then
$$\begin{aligned}|f_k(x) - f_l(x)| &\le |f_k(x - x_i)| + |f_k(x_i) - f_l(x_i)| \\ &\quad + |f_l(x_i - x)| \\ &\le 2\varepsilon + |f_k(x_i) - f_l(x_i)| .\end{aligned}$$
For large $k$ and $l$ the last term is less than $\varepsilon$. So the numbers $f_k(x)$ form a Cauchy sequence, and they converge. In the limit, $f(x + y) = f(x) + f(y)$, $f(tx) = tf(x)$, and $|f(x)| \le \|x\|$.
:::

The common bound $\|f_k\| \le 1$ was used twice: it gives a convergent part in each column, and it carries the convergence from the vectors $x_i$ to their neighbours.

If $f_k$ and $f$ are bounded linear functions on $X$ and $f_k(x) \to f(x)$ for all $x$ in $X$, one says that the $f_k$ converge to $f$ in the *weak-star* sense. So we have proved the second part of this theorem.

:::atom ana.duality.alaoglu | The theorem of Banach and Alaoglu
Let $X$ be a real normed space and $B^*$ the set of all $f \in X^*$ with $\|f\| \le 1$.

(a) $B^*$ is compact in the [weak-star topology][^topology].

(b) If $X$ has a countable dense subset, each sequence in $B^*$ has a subsequence $(f_k)$ and there is $f \in B^*$ with $f_k(x) \to f(x)$ for all $x \in X$.
:::

[^topology]: Near to $f$ are those $g$ with $|g(x_i) - f(x_i)| < \varepsilon$ for finitely many given vectors $x_1, \dots, x_m$. These sets take the place of the balls.

:::recall guess
This was your guess. For the continuous functions on $[0, 1]$ the answer is yes, since [the polynomials with fractions as coefficients][^poly] are a countable dense set. That the space matters is shown by an example below.
:::

[^poly]: By the theorem of Weierstrass a polynomial comes near to any continuous function, and its coefficients can be changed a little so that they are fractions.

::drills diagonal

## When there are too many questions

Part (a) needs no countable set. How can one prove it, if no diagonal reaches all columns?

An $f$ in $B^*$ is a function on $X$ with $|f(x)| \le \|x\|$, and it is linear. Forget for a moment that it is linear. Then $f$ is a choice of one number from the interval from $-\|x\|$ to $\|x\|$ for each $x$, that is, a point of the product of all these intervals. By the [theorem of Tychonoff][^tychonoff] this product is compact. And being linear is a list of equations, $f(x + y) = f(x) + f(y)$ and $f(tx) = tf(x)$, each of which looks at three numbers or two. For fixed $x$ and $y$ the number $f(x + y) - f(x) - f(y)$ changes continuously with these three coordinates. So the set where it is $0$ is closed, and so is the common part of all these sets. *The linear functions form a closed part of a compact space.* And near in the product means near at finitely many vectors, just as in the weak-star topology.

[^tychonoff]: A product of compact spaces is compact, however many factors there are. [Why are products of compact spaces compact?](/read/dev.top.compact.tychonoff.shoes-and-socks)

But compact need not mean that each *sequence* has a convergent part. Here is what can happen.

:::write coordinates proof | Questions that nobody has asked
On the space $\ell^\infty$ of all bounded sequences let $L_n(x) = x_n$: look at the $n$th place. Show that no subsequence $L_{n_1}, L_{n_2}, \dots$ converges in the weak-star sense.
+++ hint
The subsequence is given. Now choose an $x$ that is bad for it.
+++
Let $x$ be the sequence that has at the places $n_1, n_2, n_3, \dots$ the entries $1, -1, 1, -1, \dots$, and $0$ elsewhere. It is bounded, and $L_{n_k}(x) = \pm1$ does not converge.

Whatever rows one keeps, there is a column in which they jump. The space $\ell^\infty$ has so many columns that there is a spiteful one for every choice of rows.
:::

By (a) the ball is compact all the same. So these $L_n$ crowd around some limits: there are $f$ in $B^*$ such that for any finitely many bounded sequences some $L_n$, with $n$ as large as one likes, agrees with $f$ on them up to $\varepsilon$. (Otherwise each $f$ in the ball would have a neighbourhood that contains $L_n$ for only finitely many $n$. Finitely many of these cover the ball, and there would be only finitely many $n$.) Such an $f$ is a rule that gives a number to every bounded sequence, and to a convergent sequence it gives the limit, since $n$ may be as large as one likes. It respects products: take $x$, $y$ and $xy$ as the finitely many sequences, and use that every $L_n$ respects products. In return it cannot give the same number to *every* sequence and its shift, [as a Banach limit does](/read/dev.ana.duality.banach-limit.never-settles). For $a = (-1, 1, -1, 1, \dots)$ we have $a \cdot a = 1$, so $f(a)$ is $1$ or $-1$, and the shifted sequence $-a$ gets $-f(a)$.

But [no sequence of the $L_n$][^repeat] converges to $f$ in the weak-star sense.

::drills compact

[^repeat]: Also not one in which some $L_n$ come several times or in another order. Let $L_{m_1}, L_{m_2}, \dots$ converge to $f$. The sequence $e_j$ with $1$ at the place $j$ and $0$ elsewhere has the limit $0$, so $f(e_j) = 0$. So $L_{m_k}(e_j)$ is $1$ for only finitely many $k$, that is, each $j$ occurs only finitely often among the $m_k$. Then there is a part of the sequence with growing indices, and by the problem it does not converge.

## Two ways to be weak

Let $f_n$ and $f$ be bounded linear functions on $X$. They are at the same time vectors of the space $X^*$, and this space has its own measurements, the elements of $X^{**}$. So there are two ways to say that the $f_n$ converge whenever they are measured.

- *Weak-star:* $f_n(x) \to f(x)$ for all $x$ in $X$.
- *Weak:* $\psi(f_n) \to \psi(f)$ for all $\psi$ in $X^{**}$.

[Every $x$ is one of the $\psi$.](/read/dev.ana.operators.dual-norm.stick-in-the-dark) So the second asks for at least as much as the first. Does it ask for more?

:::atom ana.duality.false-weak-star | One might think
Let $X$ be a real Banach space, and let $f_1, f_2, \ldots \in X^*$ with $f_n(x) \to 0$ for all $x \in X$. Then $\psi(f_n) \to 0$ for all $\psi \in X^{**}$.
:::

:::pause tails
Let $X = \ell^1$. Its measurements are the bounded sequences of weights. Let $f_n = (0, \dots, 0, 1, 1, 1, \dots)$ with $n$ zeros. What does $f_n$ show at a vector $x$ of $\ell^1$? And what does a [Banach limit](/read/dev.ana.duality.banach-limit.never-settles) $\psi$ show at $f_n$, a measurement of $\ell^\infty$ that gives every convergent sequence its limit?
+++
$f_n(x) = x_{n + 1} + x_{n + 2} + \cdots$ is the tail of a convergent series and tends to $0$. So $f_n \to 0$ in the weak-star sense. But every $f_n$ is a sequence with the limit $1$, so $\psi(f_n) = 1$ for every $n$. The claim is false.
:::

The theorem of Banach and Alaoglu is about the weaker of the two. It says that the closed balls of *dual* spaces, spaces of the form $X^*$, are compact in the weak-star topology. Whether the closed ball of a space $X$ itself is compact, for the measurements of $X$, is [another question](/read/dev.ana.duality.reflexive.never-quite-one).

::drills star

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Go through the columns one after the other. For each choose, *among the rows that are still left*, infinitely many for which it converges. Then take one row from each stage, always a later one. This works for countably many columns.
- A common bound carries convergence from a dense set to all vectors.
- The closed unit ball of $X^*$ is compact in the weak-star topology, where one asks only for nearness at vectors of $X$. If $X$ has a countable dense set, every sequence in this ball has a convergent part. Without one this can fail.
- The limit may be of another kind than the members: from functions with area $1$ to the value at a point.
:::

## Problems

:::write chances proof | Every sequence of chances has a convergent part
Let $w_n \ge 0$ be functions on $[0, 1]$ with $\int_0^1w_n = 1$. Show that there are a subsequence and a linear $L$ on the continuous functions with $\int w_{n_k}h \to L(h)$ for every $h$, with $L(1) = 1$ and with $L(h) \ge 0$ for $h \ge 0$. What can happen to the total chance on the whole line, if one takes the continuous functions $h$ that tend to $0$ at both ends?
+++ hint
How large can $\bigl|\int w_nh\bigr|$ be?
+++
$\bigl|\int w_nh\bigr| \le \max|h| \cdot \int w_n = \max|h|$. So these are measurements in the unit ball, and the space of the continuous functions on $[0, 1]$ has a countable dense set. Part (b) gives $L$. The two properties hold for every $n$ and survive the limit. (By a theorem of Riesz, which we do not need here, $L$ is the integral with respect to a probability measure.)

On the line let $w_n = 1$ between $n$ and $n + 1$. For every $h$ that tends to $0$ the integrals tend to $0$. So the limit is $L = 0$: the whole mass has run away. There the constant function $1$ is not among the functions $h$, and nothing keeps the total.
:::

:::write plan proof | There is a best plan
Let $g_1, \dots, g_m$ be integrable functions on $[0, 1]$ and $c_1, \dots, c_m$ numbers. A *plan* is a bounded measurable function $w$ on $[0, 1]$ with $\int g_iw = c_i$ for all $i$. Suppose that there is a plan. Show that there is one with the least possible *strength* $\sup|w|$. (Here $\sup$ does not see sets of the length $0$. It is the smallest $C$ with $|w| \le C$ outside such a set.) You may use that the measurable functions $w$ of strength at most $C$ give by $g \mapsto \int wg$ exactly the measurements $f$ with $\|f\| \le C$ of the space of the integrable functions, and that this space has a countable dense set.
+++ hint
Take plans whose strengths tend to the infimum.
+++
Let $s$ be the infimum of the strengths, and $w_n$ plans with $\sup|w_n| \le s + \frac1n$. By (b), after division by $s + 1$, there are a subsequence and a bounded measurable $w$ with $\int w_{n_k}g \to \int wg$ for every integrable $g$. For $g = g_i$ all numbers of the sequence are $c_i$, so $\int wg_i = c_i$, and $w$ is a plan.

For every $k_0$ all later members lie in the ball with the radius $s + \frac1{n_{k_0}}$, and so does their limit, by the bound for the limit in the text. So $\bigl|\int wg\bigr| \le s\int|g|$ for every integrable $g$. Then $|w| \le s$ outside a set of the length $0$. For if the set $E$ where $|w| > s + \varepsilon$ had a positive length for some $\varepsilon > 0$, take $g = 1$ where $w > s + \varepsilon$, $g = -1$ where $w < -s - \varepsilon$, and $g = 0$ elsewhere. Then $\int wg \ge (s + \varepsilon)\int|g|$, a contradiction. So the strength of $w$ is at most $s$.

For the [cart that must arrive in one second](/read/dev.ana.duality.distance.cart-in-one-second) we have found this plan. The theorem says that there is one for any finite number of conditions of this kind, if they can be met at all.
:::

:::write needles proof | No function looks at one point
Show that there is no integrable function $w$ on $[0, 1]$ with $\int_0^1w(t)h(t)\,dt = h(0)$ for all continuous $h$.
+++ hint
Try functions $h$ with $h(0) = 1$ that live near $0$.
+++
Let $h_n(t) = 1 - nt$ for $t \le \frac1n$ and $0$ for larger $t$. Then $h_n(0) = 1$ and $0 \le h_n \le 1$. So $1 = \int wh_n \le \int_0^{1/n}|w|$ for every $n$. But for an integrable $w$ the integrals over shorter and shorter intervals tend to $0$: the functions that are $|w|$ up to $\frac1n$ and then $0$ tend to $0$ at every $t > 0$ and stay below $|w|$, so [their integrals tend to $0$](/atom/ana.measure.dominated). This is a contradiction.
:::
