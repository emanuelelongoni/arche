---
id: dev.ana.duality.banach-limit.never-settles
title: Can every bounded sequence have a limit?
status: draft
commission: the reading "limit-for-every-sequence" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.duality.banach-limit.never-settles/checks/
mathematics: dev.ana.duality.banach-limit.never-settles/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A lamp is off, on, off, on, and so on for ever. Is it on in the end? One is tempted to say: half on.

Suppose that you must give a number to every bounded sequence of numbers, and that you promise to be fair.

- *Sums:* the number of a sum is the sum of the numbers, and a factor in front of a sequence can be taken out.
- *Sizes:* a sequence without negative terms does not get a negative number, and the sequence $1, 1, 1, \dots$ gets $1$.
- *Shifts:* who begins to watch one second later gets the same number.

Write $L(x)$ for the number of the sequence $x$.

:::write guess line
Is there such a rule? And if so, what does it say about a lamp that is off for $1$ second, on for $2$, off for $4$, on for $8$, off for $16$, and so on, each time twice as long? Guess a number, or say why there is none.
:::

## What the promises force

:::pause half
Let $x = (0, 1, 0, 1, \dots)$. Compute $L(x)$ from the promises alone.
+++
One second later one sees $y = (1, 0, 1, 0, \dots)$, so $L(y) = L(x)$. The sum $x + y$ is the sequence of ones. So $L(x) + L(y) = 1$, and $L(x) = \frac12$.
:::

So for the first lamp there is no choice. In the same way every periodic sequence gets the average over a period. And a sequence with a limit in the usual sense [gets this limit][^usual]. So $L$ continues what one knows.

[^usual]: Let $|x_n - s| \le \varepsilon$ from some place on. Begin to watch there. Then both $x - s$ and $s - x$ are at most $\varepsilon$ everywhere, so $|L(x) - s| \le \varepsilon$. This holds for every $\varepsilon > 0$.

One familiar law gets lost. For the first lamp $x \cdot x = x$, since $0 \cdot 0 = 0$ and $1 \cdot 1 = 1$. A limit that respects products would give $L(x) = L(x)^2$, that is, $0$ or $1$. But fairness forces $\frac12$. *One cannot have the shift and the product at once.*

::drills forced

## The upper bound of the long averages

In place of $x$ one may take the average of $x$ and its shifts:
$$\frac{x + Sx + S^2x + \dots + S^{n-1}x}n , \qquad Sx = (x_2, x_3, x_4, \dots) .$$
All these sequences get the same number, so the average gets it too. Its $m$th term is $\frac1n(x_m + x_{m + 1} + \dots + x_{m + n - 1})$: the average over a [*window*][^window] of length $n$ that begins at $m$.

[^window]: ![window]
  The first lamp (above) and the second one. A window of $8$ seconds, at two places each. In the first lamp it always sees one half, in the second it can see everything or nothing.

::live ana-banach/lamp

:::pause window
What do you conclude about $L(x)$ if no window of length $1000$ has an average of more than $0.7$?
+++
Then $0.7$ minus the averaged sequence has no negative terms, so $L(x) \le 0.7$. One length of the window is enough for this, and it does not matter that the windows may begin anywhere.
:::

So for every $n$ the supremum of the averages over windows of length $n$ is an upper bound for $L(x)$. (There need not be a largest average: for $x_m = 1 - \frac1m$ the averages come as near to $1$ as you like and never reach it.) For longer windows [these bounds settle at a number][^fekete]. Call it

$$p(x) = \lim_{n \to \infty}\ \sup_{m \ge 1}\ \frac{x_m + \dots + x_{m + n - 1}}n .$$

[^fekete]: Let $s_n$ be the supremum of the sums over $n$ neighbouring places. Then $s_{n + k} \le s_n + s_k$. For such numbers $s_n$ that are bounded below by a multiple of $n$, the quotients $\frac{s_n}n$ tend to their infimum. This is called *Fekete's lemma*.

So $L(x) \le p(x)$. And from $-x$ one gets a lower bound, $L(x) \ge -p(-x)$, which is the limit of the *infima* of the window averages.

Now to the second lamp. Its blocks become as long as one likes. So for every $n$ there is a window of length $n$ in which it is on all the time, and another one in which it is off. Hence $p(x) = 1$ and $-p(-x) = 0$. So the windows give only $0 \le L(x) \le 1$ for this lamp. This we knew before, since all its terms lie between $0$ and $1$. Which of these numbers really occur, we still have to find out.

:::recall guess
This was your guess for the second lamp. If it was $\frac12$, or a number between $\frac13$ and $\frac23$, you have probably [averaged from the beginning][^begin]. If you said that there is no rule at all, read on.
:::

[^begin]: After $k$ blocks without light and $k$ with light, $4^k - 1$ seconds have gone by, and $2 + 8 + \dots = \frac23(4^k - 1)$ of them had light. So the average is exactly $\frac23$. After the next block without light, $4^k$ seconds long, it is $\frac23\cdot\frac{4^k - 1}{2\cdot4^k - 1}$. This is a little less than $\frac13$ and tends to $\frac13$. Within a block the average only falls or only rises. So it goes up and down for ever and does not settle either.

## Every number in between

It remains to see that such rules exist. Look at $p$. It is an old acquaintance: $p(x + y) \le p(x) + p(y)$, since the supremum of the averages of a sum is at most the sum of the two suprema, and $p(tx) = tp(x)$ for $t \ge 0$. It is a [sublinear bound](/read/dev.ana.measure.hahn-banach.price-of-a-pear).

*And every linear $L$ with $L \le p$ is a fair rule.* This is the heart of the matter. That sizes are respected is quickly seen. The surprise is the shift.

:::pause telescope
Let $z = x - Sx$. What is the average of $z$ over a window of length $n$? What follows for $p(z)$, and then for $L(z)$?
+++
Almost everything cancels: $z_m + \dots + z_{m + n - 1} = x_m - x_{m + n}$. This is at most $2\sup|x|$ in size, and divided by $n$ it goes to $0$. So $p(z) = 0$, and in the same way $p(-z) = 0$. Now $L(z) \le 0$ and $-L(z) \le 0$, so $L(z) = 0$ and $L(x) = L(Sx)$.
:::

So the fair rules are exactly the linear functions below $p$. [Which values they can have at a given $x$](/read/dev.ana.measure.hahn-banach.price-of-a-pear), is told by the theorem of Hahn and Banach, if one begins with the subspace $\{0\}$: exactly the numbers from $-p(-x)$ to $p(x)$. Each of them is the value of at least one rule. Two different rules may well agree on one sequence. For example, all of them agree on the lamp that is on every other second, and yet some give $0$ and others $1$ to the lamp whose times double.

:::atom ana.duality.almost-convergent | What all Banach limits agree on
A *Banach limit* is a linear $L : \ell^\infty \to \mathbb R$ on the bounded real sequences with $L(1, 1, \dots) = 1$, with $L(x) \ge 0$ if all $x_n \ge 0$, and with $L(x_2, x_3, \dots) = L(x_1, x_2, \dots)$. With $p$ as above:

(a) The numbers $L(x)$ for all Banach limits $L$ are exactly the numbers of the interval $[-p(-x),\ p(x)]$.

(b) All Banach limits have the same value $s$ at $x$ if and only if the averages $\frac1n(x_m + \dots + x_{m + n - 1})$ tend to $s$ for $n \to \infty$, uniformly in $m$.
:::

Sequences as in (b) are called *almost convergent*. This is a theorem of Lorentz. For the second lamp, every number from $0$ to $1$ is the value of some fair rule.

But do not ask to see one. Where the promises force a number, it is the limit of the averages over long windows. A whole rule, for all bounded sequences at once, comes here from [Zorn's lemma](/read/dev.ana.measure.hahn-banach.price-of-a-pear). This proof says that there is one, and it does not single one out.

::drills averages

## A measurement without weights

If somebody asks for a linear function of a sequence, one thinks of *weights*: numbers $y_1, y_2, \dots$, and
$$\varphi_y(x) = x_1y_1 + x_2y_2 + x_3y_3 + \cdots$$

:::pause weights
Can a Banach limit be given by weights?
+++
Let $e_n$ be the sequence that is $1$ at the place $n$ and $0$ elsewhere. The weight at the place $n$ would be $L(e_n)$. But $e_n$ has the usual limit $0$, so $L(e_n) = 0$. All weights would be $0$, and yet $L(1, 1, \dots) = 1$.
:::

So a Banach limit looks only at what happens at infinity. It is a measurement of $\ell^\infty$ that no finite part of the sequence influences.

On $c_0$, and on $\ell^p$ with $1 \le p < \infty$, only the measurement $0$ is like this. For a bounded linear function that is $0$ on all sequences that end with zeros is $0$ everywhere there, because each sequence $x$ is the limit of the sequences that one gets by cutting $x$ off.

:::write null proof | The measurements of null sequences
Let $c_0$ be the space of the sequences with the limit $0$, with $\sup|x_n|$ as length, and let $f$ be a bounded linear function on it. Put $y_n = f(e_n)$.

1. Show that $|y_1| + |y_2| + \dots + |y_N| \le \|f\|$ for every $N$.
2. Show that $f = \varphi_y$.
3. Where does the proof use that $x_n \to 0$?
+++ hint
For the first part, let $f$ measure a sequence of $N$ signs followed by zeros.
+++
1. Let $x_n$ be the sign of $y_n$ for $n \le N$, and $0$ after that. Then $\|x\| \le 1$, and $f(x) = |y_1| + \dots + |y_N|$.

2. So $\sum|y_n| \le \|f\|$, and $\varphi_y(x)$ converges for every bounded $x$. The functions $f$ and $\varphi_y$ agree on all $e_n$, and so on all sequences that end with zeros. Let $x$ be in $c_0$, and let $x^{(N)}$ be $x$ cut off after $N$ places. Then $\|x - x^{(N)}\| = \sup_{n > N}|x_n| \to 0$. As both functions are continuous, $f(x) = \varphi_y(x)$.

3. In the last step. For $x = (1, 1, 1, \dots)$ each sequence that ends with zeros has at least the distance $1$ from $x$, and the continuity of $f$ and $\varphi_y$ says nothing about $x$.
:::

:::atom ana.duality.sequence-spaces | The measurements of sequences
For $1 \le p < \infty$ let $\ell^p$ be the space of the real sequences with $\|x\|_p = \bigl(\sum|x_n|^p\bigr)^{1/p} < \infty$, and let $\frac1p + \frac1q = 1$, with $q = \infty$ for $p = 1$. Then $y \mapsto \varphi_y$ is a linear bijection from $\ell^q$ to $(\ell^p)^*$ that preserves norms, and in the same way $\ell^1$ corresponds to $(c_0)^*$. But there are $\varphi \in (\ell^\infty)^*$ that are not of the form $\varphi_y$ with $y \in \ell^1$.
:::

So in the chain $c_0,\ \ell^1,\ \ell^\infty$ each space after the first is the space of the measurements of the one before. The next one, the measurements of $\ell^\infty$, contains $\ell^1$, and it also contains the Banach limits.

::drills weights

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- There are fair limits for all bounded sequences. They respect sums, sizes and shifts, and not products.
- Where all of them agree, their value is the limit of the averages over long windows, uniformly in the place where the windows begin.
- Where the window averages leave an interval, every number in it is the value of some fair limit.
- A Banach limit is a measurement of $\ell^\infty$ without weights. On $c_0$ and on $\ell^p$ with $1 \le p < \infty$ all bounded linear measurements have weights.
:::

## Problems

:::write irrational proof | A lamp with an irrational rhythm
Let $\alpha$ be an irrational number. A lamp is on in the second $n$ if the fractional part of $n\alpha$ is less than $\frac14$. You may use that for every $\varepsilon > 0$ there is an $N$ such that for all $n \ge N$ and *every* starting point $\beta$ the share of the numbers $k = 1, \dots, n$ for which the fractional part of $\beta + k\alpha$ is less than $\frac14$ lies within $\varepsilon$ of $\frac14$. What do the Banach limits say about this lamp? And if $\alpha = \frac13$?
+++ hint
A window that begins later is the same rule with another starting point.
+++
The window of length $n$ that begins at $m$ consists of the seconds $m - 1 + k$ with $k = 1, \dots, n$, so $\beta = (m - 1)\alpha$. Its average lies within $\varepsilon$ of $\frac14$ for all $m$, if $n \ge N$. So the averages tend to $\frac14$ uniformly in $m$, and every Banach limit gives $\frac14$. The lamp is not periodic. For suppose that it had the period $d$. Then it would be the same in all the seconds $d, 2d, 3d, \dots$, always on or always off. But $d\alpha$ is irrational too, so by the same fact it is on in about a quarter of them. And all the same nothing is left to choose.

For $\alpha = \frac13$ the fractional parts are $\frac13, \frac23, 0, \frac13, \dots$ The lamp is on every third second, and the value is $\frac13$.
:::

:::write rare proof | Rare, but long
A lamp is off, except that for every $k \ge 1$ it is on during the $k$ seconds that follow the second $10^k$. Show that the average from the beginning, $\frac1n(x_1 + \dots + x_n)$, tends to $0$. Which values can Banach limits give? What does this say about the two ways to take an average?
+++ hint
How many seconds with light are there before the second $10^{k + 1}$?
+++
For $10^k \le n < 10^{k + 1}$ there were at most $1 + 2 + \dots + k \le k^2$ seconds with light. So the average is at most $\frac{k^2}{10^k}$, and this tends to $0$.

But for every $n$ there are windows of length $n$ with light all the time, so $p(x) = 1$, and windows without light, so $-p(-x) = 0$. All values from $0$ to $1$ occur. An average from the beginning forgets long blocks that come late, because the time before them is so much longer. A window that begins there sees nothing else. A sequence can have a limit of averages from the beginning and still leave the Banach limits free.
:::

:::write chance proof | A fair choice among all whole numbers
For a set $A$ of positive whole numbers let $x_n = 1$ if $n \in A$, and $x_n = 0$ otherwise, and put $P(A) = L(x)$ with a Banach limit $L$. Show that $P$ gives $1$ to the set of all numbers, that $P(A \cup B) = P(A) + P(B)$ for disjoint $A$ and $B$, and that a set and its shift by $1$ get the same number. What is $P$ of a single number? Why does this not contradict the fact that all numbers together have $P = 1$?
+++ hint
For which unions does the rule for sums say something?
+++
The three claims are the three promises, applied to sequences of zeros and ones: for disjoint sets the sequences add. (If $A$ is shifted upwards, the first place gets a $0$. After one step of the shift one has the sequence of $A$ again.)

A single number has $P = 0$, since its sequence has the usual limit $0$. So every finite set has $P = 0$. The set of all numbers is a union of infinitely many single numbers, and for infinite unions nothing was promised. If one asked for infinite sums too, there would be no such chance at all: infinitely many zeros would have to add up to $1$.
:::

For each number of an interval there is a rule with this value, although the proof does not show us the rule. [Convex sets](/read/dev.ana.duality.separation.last-entry) will show the same theorem from its geometric side.
