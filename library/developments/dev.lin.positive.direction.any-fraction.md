---
id: dev.lin.positive.direction.any-fraction
title: Why does the beginning not matter?
status: draft
commission: the reading "why-there-one-dominant-direction" of the inquiry "positive-matrices" in docs/proposals/levels (issue 3234)
mathematics: dev.lin.positive.direction.any-fraction/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.lin.invariant.lines.ten-times, dev.lin.invariant.field.quarter-turn]
---

Write down a fraction with a positive numerator and a positive denominator, for example $\frac{17}3$. Make a new one from it: *the new numerator is the old one plus twice the denominator, and the new denominator is the sum of the two.* This gives $\frac{23}{20}$, then $\frac{63}{43}$, then $\frac{149}{106}$. Go on.

After eight steps you have $\frac{12257}{8667} = 1.41421\ldots$ Somebody else began with $\frac1{100}$. After eight steps they have $\frac{82177}{58108} = 1.41421\ldots$

*Where does this number come from? And where has the beginning gone?*

:::write guess line | Write your guess
Is the beginning lost completely? Would every rule of this kind forget it?
:::

::live lin-positive/own-beginnings

## Two beginnings, compared

The rule is a matrix. It sends the column $x$ with the numerator above and the denominator below to $Ax$, with
$$A = \begin{pmatrix}1 & 2\\ 1 & 1\end{pmatrix} .$$

To see how a beginning is forgotten, take two of them and compare. Let $x = (17, 3)$ and $y = (1, 1)$, written as rows to save space. We look at the *ratios* $\frac{x_i}{y_i}$, coordinate by coordinate.

| step | $x$ | $y$ | upper ratio | lower ratio |
|---|---|---|---|---|
| 0 | 17, 3 | 1, 1 | 17 | 3 |
| 1 | 23, 20 | 3, 2 | 7.667 | 10 |
| 2 | 63, 43 | 7, 5 | 9 | 8.6 |
| 3 | 149, 106 | 17, 12 | 8.765 | 8.833 |

If the two ratios were equal, $x$ would be a multiple of $y$, and both fractions would be the same.

:::pause
What do the ratios do? Try to say why, with the first step: $\frac{23}3 = \frac{17 + 2 \cdot 3}{1 + 2 \cdot 1}$.
+++
They come closer together, and the new ones lie between the old ones. The new upper ratio is
$$\frac{17 + 2 \cdot 3}{1 + 2} = \frac13 \cdot 17 + \frac23 \cdot 3 .$$
*It is an average of the old ratios.*
:::

This is no accident. For all positive $x$ and $y$ and every matrix with positive entries,

$$\frac{(Ax)_i}{(Ay)_i} = \sum_j w_{ij}\,\frac{x_j}{y_j} .$$

The weights $w_{ij} = \frac{a_{ij}y_j}{(Ay)_i}$ are positive, and for each $i$ their sum is $1$. So every new ratio [lies between the least and the greatest of the old ones][^mix], and it is equal to one of these two only if all old ratios are equal.

[^mix]: ![mix]
  The least and the greatest ratio, step after step, for the matrix of the opening. Each new interval lies inside the old one.

::drills ratio

## How fast?

Let $m$ be the least and $M$ the greatest of the old ratios. "Strictly between" is not yet enough. The gap could shrink by less and less in each step, and stop at a positive number. We need a factor that is the same in every step. For a column $z$ let $\sigma(z)$ be the sum of its entries.

:::pause
Let $\alpha$ be the least and $\beta$ the greatest entry of $A$. The column $u = x - my$ has no negative entry. Bound $\frac{(Au)_i}{(Ay)_i}$ from below by something that does not depend on $i$.
+++
We have $(Au)_i \ge \alpha\,\sigma(u)$ and $(Ay)_i \le \beta\,\sigma(y)$. So each new ratio is at least $m + \frac\alpha\beta \cdot \frac{\sigma(u)}{\sigma(y)}$.
:::

So the lower end of the interval moves up by at least $\frac\alpha\beta \cdot \frac{\sigma(u)}{\sigma(y)}$. In the same way $w = My - x$ has no negative entry, and each new ratio is at most $M - \frac\alpha\beta \cdot \frac{\sigma(w)}{\sigma(y)}$. Now $u + w = (M - m)\,y$, so $\sigma(u) + \sigma(w) = (M - m)\,\sigma(y)$. Both ends of the interval move inwards, and together by at least $\frac\alpha\beta(M - m)$:

$$\text{new gap} \;\le\; \Bigl(1 - \frac\alpha\beta\Bigr) \cdot \text{old gap} .$$

For the matrix of the opening this promises the factor $\frac12$. In the table the gap goes from $14$ to $2.333$, to $0.4$ and to $0.069$, so the true factor is about $0.17$. The proof is careless, but its factor is the same in every step, and it is less than $1$.

This is the reason why the beginning does not matter. *A matrix with positive entries takes averages of ratios, and averaging again and again leaves only one value.*

## What remains

So far two columns come together. But where do they go? There is a trick: *compare the column with its own next step.* Let $x_k = A^kx_0$, and let $m_k$ and $M_k$ be the least and the greatest ratio of $x_{k+1}$ to $x_k$.

:::pause
For $17, 3$ the ratios are at first $\frac{23}{17} \approx 1.353$ and $\frac{20}3 \approx 6.667$, then $2.739$ and $2.150$, then $2.365$ and $2.465$. What must happen, and what does the limit mean?
+++
The intervals $[m_k, M_k]$ lie inside each other, and their lengths tend to $0$. So they close in on one number $\rho$. *In the end each step multiplies every coordinate by nearly $\rho$.* So the limit direction should be an eigenvector, and $\rho$ its eigenvalue.
:::

To be sure of the limit, divide the growth out: let $v_k = \rho^{-k}x_k$. From one step to the next each coordinate of $v_k$ is multiplied by $\frac{\text{ratio}}\rho$. This number differs from $1$ by at most a constant times $c^k$, with $c = 1 - \frac\alpha\beta$. The sum of these differences is finite. So the infinite product of the factors converges to a positive number, and $v_k$ tends to a column $v$ with positive entries. From $Av_k = \rho\,v_{k+1}$ we get $Av = \rho v$.

:::atom lin.positive.perron | Perron's theorem
Let $A$ be a real square matrix whose entries are all positive. There are a number $\rho > 0$ and a column $v$ with positive entries such that $Av = \rho v$.
:::

And there is only one such direction. If $Av = \rho v$ and $Aw = \rho'w$, both with positive entries, then in one step all ratios of $v$ to $w$ are multiplied by $\frac\rho{\rho'}$. They must stay between the old ones, so $\rho = \rho'$. Then the gap stays the same, and it must also shrink by the factor $c$. So it is $0$, and $v$ is a multiple of $w$.

Now the opening is solved. The direction that is kept has $x + 2y = \rho x$ and $x + y = \rho y$. Divide the two equations. For $t = \frac xy$ this says $t = \frac{t + 2}{t + 1}$, so $t^2 = 2$. *The only positive number that the rule leaves alone is $\sqrt2$, and this is no fraction of whole numbers at all.* The growth is $\rho = 1 + \sqrt2 \approx 2.414$.

:::figure cone
All directions with positive coordinates form a quarter of the plane. The matrix sends it into a smaller angle, this into a still smaller one, and so on. What is left in the end is one ray.
:::

::drills limit

## Is something larger hidden?

A matrix with positive entries also has [eigenvectors with negative or complex coordinates](/read/dev.lin.invariant.field.quarter-turn). They were never seen in our experiments, because we began with positive numbers. Could one of them have an eigenvalue larger than $\rho$?

First change the units. Measure the coordinate $i$ in units of $v_i$ and divide the matrix by $\rho$. The new matrix has the entries $b_{ij} = \frac{a_{ij}v_j}{\rho v_i}$. They are positive, and *every row has the sum $1$*, because $Av = \rho v$. The eigenvalues are those of $A$ divided by $\rho$.

So each coordinate of $Bz$ is an average of the numbers $z_j$, with positive weights. These may be complex now.

:::pause
Let $Bz = \lambda z$ with $z \ne 0$, and let $z_i$ be a coordinate with the greatest absolute value. Why is $|\lambda| \le 1$? When can $|\lambda| = 1$ happen?
+++
All $z_j$ lie in the disc with the radius $|z_i|$, and so does each average of them. As $\lambda z_i$ is an average, $|\lambda| \le 1$. If $|\lambda| = 1$, this average lies on the border of the disc. [An average of points of a disc, with positive weights, lies on the border only if all the points are equal][^disc]. Then all $z_j$ are the same number. So $z$ is a multiple of $(1, \ldots, 1)$, and $\lambda = 1$.
:::

[^disc]: ![disc]
  The average of several points of the disc lies inside. It reaches the border only if all points are at one place.

:::atom lin.positive.perron-dominant | The Perron eigenvalue dominates all others
Let $A$ have only positive entries, and let $Av = \rho v$ with $\rho > 0$ and $v$ positive. Every other complex eigenvalue $\lambda$ of $A$ satisfies $|\lambda| < \rho$. The number $\rho$ is a simple root of the characteristic polynomial, and all its eigenvectors are multiples of $v$.
:::

The text above gives the bound and the eigenvectors. That the root is simple is a little more, and [the proof](/atom/lin.positive.perron-dominant.proof) shows it.

For the matrix of the opening the other eigenvalue is $1 - \sqrt2 \approx -0.414$. Its quotient with $\rho$ is about $-0.17$. This is the factor from the table, and the sign says that the ratios change sides in each step.

There are [two more proofs of Perron's theorem](/atom/lin.positive.perron.comparison). One of them looks for the column with the best least ratio. The other one starts with the largest eigenvalue. Neither shows as directly how the start is forgotten.

::drills others

:::write whole-proof proof | The gap shrinks
Let $A$ be a matrix whose entries lie between $\alpha > 0$ and $\beta$, and let $x$ and $y$ be columns with positive entries. Let $m$ be the least and $M$ the greatest of the ratios $\frac{x_i}{y_i}$. Prove without looking back that any two of the ratios $\frac{(Ax)_i}{(Ay)_i}$ differ by at most $\bigl(1 - \frac\alpha\beta\bigr)(M - m)$.
+++ hint
Write $x = my + u$ and $x = My - w$ with columns $u$ and $w$ without negative entries.
+++
Let $u = x - my$ and $w = My - x$. All their entries are at least $0$, and $u + w = (M - m)y$. For a column $z$ without negative entries let $\sigma(z)$ be the sum of the entries. Then $\alpha\sigma(z) \le (Az)_i \le \beta\sigma(z)$. So for each $i$
$$\frac{(Ax)_i}{(Ay)_i} = m + \frac{(Au)_i}{(Ay)_i} \ge m + \frac{\alpha\,\sigma(u)}{\beta\,\sigma(y)}$$
and
$$\frac{(Ax)_i}{(Ay)_i} = M - \frac{(Aw)_i}{(Ay)_i} \le M - \frac{\alpha\,\sigma(w)}{\beta\,\sigma(y)} .$$
Any two ratios differ by at most the difference of the two bounds. This is
$$M - m - \frac\alpha\beta \cdot \frac{\sigma(u) + \sigma(w)}{\sigma(y)} .$$
As $\sigma(u) + \sigma(w) = (M - m)\,\sigma(y)$, it is $\bigl(1 - \frac\alpha\beta\bigr)(M - m)$.
:::

:::recall guess
The *direction* forgets the beginning completely, for every matrix with positive entries, because ratios are averaged in each step. The number $\sqrt2$ is the only positive one that this rule leaves alone. But the *size* does not forget: after many steps $17, 3$ leaves larger numbers than $1, 1$. [What the size remembers](/read/dev.lin.positive.bounds.ten-numbers) is one single number. And a rule with zeros or with negative entries may remember everything. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To see whether something is forgotten, start twice and compare.
- An average with positive weights lies strictly inside. To get a limit, one needs a factor that is the same in every step.
- If a process has a limit, compare each state with the next one.
- Choose the units so that the kept vector is $(1, \ldots, 1)$. Then the matrix takes averages.
:::

And if some entries are zero? A population of beetles shows [how much can go wrong, and how little is needed](/read/dev.lin.positive.zeros.three-year-beetles).

## Problems

:::write root proof | Other roots
Let $N > 1$ be a whole number. The rule is now $\frac pq \mapsto \frac{p + Nq}{p + q}$.

(a) Let $t = \frac pq > 0$, let $t'$ be the next fraction, and $s = \sqrt N$. Show that $t' - s = -\frac{s - 1}{t + 1}\,(t - s)$.

(b) Conclude that $t$ tends to $\sqrt N$ from every positive beginning, and that the fractions lie by turns below and above it.

(c) Is this a good way to calculate $\sqrt{100}$? What does the second eigenvalue say?
+++ hint
In (b) the factor is smaller than $s - 1$, which may be large. But after one step $t' > 1$. For the limit you may use Perron's theorem.
+++
(a) $t' - s = \frac{t + s^2 - s(t + 1)}{t + 1} = \frac{t(1 - s) - s(1 - s)}{t + 1} = \frac{(1 - s)(t - s)}{t + 1}$.

(b) The matrix $\begin{pmatrix}1 & N\\ 1 & 1\end{pmatrix}$ has positive entries. So the direction tends to the one positive direction that is kept. For it $t = \frac{t + N}{t + 1}$, so $t^2 = N$. As $s > 1$, the factor in (a) is negative, so $t - s$ changes its sign in each step (and stays $0$ if it is $0$, which needs $\sqrt N$ to be rational).

(c) No. The eigenvalues are $1 + 10$ and $1 - 10$. Near the limit the error is multiplied by $-\frac9{11} \approx -0.82$ in each step. One needs about twelve steps for one more decimal. For $N = 2$ the factor $-0.17$ gives three decimals in four steps. [Newton's method](/read/dev.ana.deriv.newton.what-was-dropped) is much faster for every $N$.
:::

:::write commute proof | Two matrices that commute
Let $A$ and $B$ be matrices of the same size with positive entries and $AB = BA$. Show that they keep the same positive direction.
+++ hint
Apply $A$ to $Bv$.
+++
Let $Av = \rho v$ with $v$ positive. Then $A(Bv) = B(Av) = \rho\,Bv$. The column $Bv$ has positive entries. There is only one positive direction that $A$ keeps, so $Bv = \sigma v$ with a number $\sigma > 0$. So $v$ is also the direction of $B$. *One can find the direction of a difficult matrix by looking for an easy one that commutes with it.*
:::

:::write no-other proof | No other eigenvector without a minus sign
Let $A$ have only positive entries, and let $x \ne 0$ be a column without negative entries and with $Ax = \mu x$. The entries of $x$ may be $0$. Show that $x$ is a multiple of the positive eigenvector $v$.

So every eigenvector of $A$ that is real and is not a multiple of $v$ has a positive and a negative coordinate.
+++ hint
What do you know about the entries of $Ax$?
+++
Some entry of $x$ is positive and none is negative. So all entries of $Ax$ are positive. As $Ax = \mu x$, the number $\mu$ is not $0$, and all entries of $x = \mu^{-1}Ax$ have the same sign as $\mu$. They are not negative, so $\mu > 0$ and all entries of $x$ are positive. There is only one positive direction that is kept. So $x$ is a multiple of $v$.

If a real eigenvector has no negative coordinate, or no positive one, then $x$ or $-x$ is of this kind.
:::
