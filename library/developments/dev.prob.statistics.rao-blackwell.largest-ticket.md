---
id: dev.prob.statistics.rao-blackwell.largest-ticket
title: How well can a parameter be estimated?
status: draft
commission: the reading "how-well-can-parameter-estimated" of the inquiry "statistics" in docs/proposals/levels (issue 1645)
checks: dev.prob.statistics.rao-blackwell.largest-ticket/checks/
mathematics: dev.prob.statistics.rao-blackwell.largest-ticket/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

A box contains tickets with the numbers $1, 2, 3, \dots$ up to a last number $N$, one of each. You draw four of them at random, without putting any back, and get $1$, $2$, $3$ and $30$. How large is $N$?

The average of all the numbers in the box is $\frac{N+1}{2}$. The average of [yours][^row] is $9$. So a reasonable person puts $\frac{N+1}{2} = 9$ and says $N = 17$.

[^row]: ![row]
  The four tickets on the line of all numbers. The box reaches at least to $30$.

But you hold the ticket with the number $30$ in your hand.

:::write guess line | Your rule
What would you say in place of $17$? Try to give a rule that works for any four tickets, and not only a number.
:::

## Right on average, and still foolish

The rule "twice the average, minus one" is not stupid. Suppose that the box holds $40$ tickets. Over many draws of four the answers of this rule have [the mean][^mean] $40$, and the same is true for every other $N$. Such a rule is called *unbiased*.

[^mean]: The *mean* of a random number is the sum of its possible values, each times its chance. Means may be added. One ticket has the mean $\frac{N+1}{2}$, and so has the average of four.

It is right on average, but it does not know what it does. For $N = 40$ it names a number below the largest ticket in about one of six draws, and then one can see from the draw that it is wrong.

We want to compare rules. A rule $S$ takes the data and gives a number. It must not use $N$, since we do not know $N$. We judge it by the mean of the squared error $(S - N)^2$, and we do this for each $N$ separately.

:::pause
Let $m$ be the mean of $S$ for a certain $N$. Express the mean of $(S - N)^2$ by the variance of $S$ and the number $m - N$.
+++
Write $S - N = (S - m) + (m - N)$. The product of the two parts has the mean $0$, because $m - N$ is a fixed number and $S - m$ has the mean $0$. So the mean of $(S - N)^2$ is *the variance plus the square of $m - N$*. The number $m - N$ is called the *bias*.
:::

For our rule and four tickets this mean is $\frac{(N+1)(N-4)}{12}$. For $N = 40$ this is $123$, so a typical error is about $11$.

## Which tickets still matter?

:::pause
Somebody tells you only that the largest of the four tickets is $30$. How much more would you learn about $N$ if you also heard the other three numbers?
+++
Nothing. If the largest is $30$, then the other three are [three random numbers below $30$][^count], and all choices are equally likely. This is true for $N = 30$ and for $N = 1000$ alike. You could draw three such numbers yourself.
:::

[^count]: Each set of four numbers from $1$ to $N$ has the same chance. This is so also among the sets with the largest number $30$, and none of these is excluded if $N \ge 30$.

So the largest ticket $M$ contains everything that the draw says about $N$. A summary of this kind is called *sufficient*: once it is known, the rest of the data has a law that does not depend on the unknown parameter.

But the rule "twice the average, minus one" does depend on the other three tickets. For $1, 2, 3, 30$ it says $17$, and for $27, 28, 29, 30$ it says $56$. These draws say the same about $N$, and the rule gives different answers. The difference is pure accident. Can we remove it?

Yes. [Average the answers][^fold] over all draws with the same largest ticket.

[^fold]: ![fold]
  Drawn for two tickets in place of four. Each column holds the answers for all draws with the same largest ticket. In place of a column we take its mean.

If the largest ticket is $M$, the other three are on average $\frac M2$, since they are random numbers from $1$ to $M - 1$. So the average of the four is on average $\frac14\left(M + 3 \cdot \frac M2\right) = \frac58 M$, and the rule becomes

$$2 \cdot \tfrac58 M - 1 = \tfrac54 M - 1 .$$

For the largest ticket $30$ it says $36.5$. This [can be seen][^gaps] without any calculation.

[^gaps]: ![gaps]
  Below $30$ there are $26$ numbers that were not drawn. They lie in four gaps, one before each ticket. A fifth gap lies beyond the last ticket, and we do not see it. Before the draw all five have the same law, since each way to split the $N - 4$ other tickets into five gaps in order belongs to exactly one draw. So estimate the fifth gap by the average of the four others, $\frac{26}{4} = 6.5$. This gives $30 + 6.5 = 36.5$.

What have we gained? The new rule is still right on average, because a mean may be taken in two steps. And in no column has the squared error become larger on average, for a simple reason. If numbers $s_1, \dots, s_k$ have the average $\bar s$, then for any $N$ the average of the $(s_i - N)^2$ is $(\bar s - N)^2$ *plus* the average of the $(s_i - \bar s)^2$. So nothing is lost for any $N$, although we do not know $N$.

For four tickets the mean of the squared error falls from $\frac{(N+1)(N-4)}{12}$ to $\frac{(N+1)(N-4)}{24}$. For every $N > 4$ it is halved, and for $N = 4$ both are $0$.

:::atom prob.statistics.rao-blackwell | Averaging improves an estimator
Let the observation $X$ take at most countably many values, let its law depend on an unknown parameter $\theta$, and let $T$ be sufficient. Let $S$ be a rule for estimating $g(\theta)$ whose square has a finite mean for all $\theta$, and let $\bar S$ be the mean of $S$ given $T$. Then $\bar S$ is a rule too, since it does not depend on $\theta$. For all $\theta$

(a) $\bar S$ and $S$ have the same mean.

(b) The mean of $(S - g(\theta))^2$ is the mean of $(\bar S - g(\theta))^2$ plus the mean of $(S - \bar S)^2$.
:::

Here one sees why the word "sufficient" is needed. If the law of the rest depended on $\theta$, then the average over it could contain $\theta$, and then we could not calculate it. A sufficient $T$ gives an average that we can use, for every rule $S$.

::drills average

::live prob-statistics/own-rule show=error

## Is there a limit?

One can always hope for a better rule. Is there a point at which this hope ends? Take a coin that shows heads with an unknown chance $\theta$, where $0 < \theta < 1$. After $n$ independent tosses one takes the share of heads. It is unbiased and has the variance $\frac{\theta(1-\theta)}{n}$. Could a cleverer rule be unbiased with a smaller variance?

Think of a small change of $\theta$. If the chances of the observations hardly change, then no rule can feel the change. So let us measure how strongly the chances react. For an observation $x$ with the chance $p_\theta(x) > 0$ let

$$\ell_\theta(x) = \frac{p_\theta'(x)}{p_\theta(x)} ,$$

where the derivative is taken for $\theta$. It is the relative change of the chance, and it is called the *score*. For one toss it is $\frac1\theta$ for heads and $-\frac{1}{1-\theta}$ for tails.

:::pause
What is the mean of the score of one toss? And what is the mean of its square?
+++
The mean is $\theta \cdot \frac1\theta - (1-\theta) \cdot \frac{1}{1-\theta} = 0$. The mean of the square is $\theta \cdot \frac{1}{\theta^2} + (1-\theta) \cdot \frac{1}{(1-\theta)^2} = \frac1\theta + \frac{1}{1-\theta} = \frac{1}{\theta(1-\theta)}$.
:::

The mean of the squared score is called the *information* $I(\theta)$. Suppose now that there are finitely many possible observations and that all their chances are positive and differentiable. Two sums are known for every $\theta$:

$$\sum_x p_\theta(x) = 1 , \qquad \sum_x S(x)\,p_\theta(x) = \theta .$$

The first holds for all laws, and the second says that $S$ is unbiased. Take the derivative of both. As $p_\theta' = \ell_\theta\,p_\theta$, the first gives that the score has the mean $0$, and the second that $S\ell_\theta$ has the mean $1$. Therefore $(S - \theta)\ell_\theta$ has the mean $1$ too. By [the inequality of Cauchy and Schwarz][^cauchy]

$$1 \le \operatorname{Var}(S) \cdot I(\theta) .$$

[^cauchy]: For random numbers $A$ and $B$ the square of the mean of $AB$ is at most the mean of $A^2$ times the mean of $B^2$. It is the statement that a cosine is at most $1$, in a space where the inner product is a mean.

*So no unbiased rule has a variance below $\frac{1}{I(\theta)}$.* For independent observations the chances are multiplied, so the scores are added. They have the mean $0$ and are independent, so the products have the mean $0$, and [the information is added][^add]. For $n$ tosses it is $\frac{n}{\theta(1-\theta)}$. The share of heads has exactly the smallest variance that an unbiased rule can have, and the search is over.

[^add]: The word fits: $n$ independent observations of the same kind contain $n$ times the information of one.

:::atom prob.statistics.cramer-rao | A lower bound for the variance
Let the chances or densities $p_\theta(x)$ be differentiable in $\theta$ on an open interval, let the set of the $x$ with $p_\theta(x) > 0$ be the same for all $\theta$, and suppose that the two sums above, or the integrals in their place, may be differentiated term by term. If $0 < I(\theta) < \infty$, then every unbiased estimator $S$ for $\theta$ whose square always has a finite mean satisfies $\operatorname{Var}_\theta(S) \ge \frac{1}{I(\theta)}$.
:::

::drills limit

## The tickets do not obey

With $n$ tosses the smallest variance of an unbiased rule falls like $\frac1n$. Now go back to the box, and draw $n$ tickets. For $n$ tickets the unbiased rule made from the largest ticket $M$ is $\frac{n+1}{n}M - 1$. Its variance is $\frac{(N+1)(N-n)}{n(n+2)}$. If $n$ is large, and $N$ is much larger still, this is nearly $\frac{N^2}{n^2}$. For a fixed large box it falls like $\frac{1}{n^2}$, as long as $n$ is small beside $N$. How can this be?

:::pause
Which assumption of the theorem does a box with an unknown last number violate? Think of the continuous version too: numbers that are spread evenly from $0$ to an unknown $\theta$.
+++
[The set of the possible observations depends on the parameter.][^edge] If a number $x$ has been observed, then all $\theta < x$ are excluded with certainty. A change of the chances that keeps the set of the possible observations could not do that. In the continuous version the integral of the density over $[0, \theta]$ is always $1$. But the integral of its derivative $-\frac{1}{\theta^2}$ over this interval is $-\frac1\theta$ and not $0$: one has forgotten that the edge moves too. For the box one cannot even differentiate, since $N$ is a whole number.
:::

[^edge]: ![edge]
  Two laws of the spread numbers, for two parameters. Between the two edges one of them is $0$ and the other is not.

For $n$ independent numbers that are spread evenly from $0$ to $\theta$, the rule $\frac{n+1}{n}M$ is unbiased, where $M$ is the largest number. Its variance is $\frac{\theta^2}{n(n+2)}$. So the bound is a law for models that change smoothly. An edge is much easier to find than a shade.

## Must one be right on average?

:::pause no
In an hour a telephone rings $X$ times, where $X$ has [the Poisson law][^poisson] with an unknown mean $\lambda > 0$. The numbers of calls in different hours are independent and have the same law. We want to know the chance $e^{-2\lambda}$ that the next two hours are quiet. It can be shown that exactly one rule that uses only $X$ is unbiased: say $1$ if $X$ is even, and $-1$ if $X$ is odd. Is it a good rule?
+++
It is absurd. If the telephone rang three times, it says that the chance is $-1$. If it rang a hundred times, it says that silence is certain. Say $0$ in place of $-1$, and the rule is better for every $\lambda$, though it is no longer right on average.
:::

[^poisson]: $X = k$ has the chance $e^{-\lambda}\frac{\lambda^k}{k!}$. That the rule is unbiased is the series of the exponential function: the mean of $(-1)^X$ is $e^{-\lambda} \cdot e^{-\lambda}$. It is the only one because the coefficients of a power series are determined by its values.

So "unbiased" is a property, and not a virtue. With the tickets too a small bias pays. The rule $\frac65 M - 1$ is a little too small on average. But its mean squared error is smaller than that of $\frac54 M - 1$, [for every $N \ge 9$][^sixfive].

[^sixfive]: For $N = 40$ it is about $59.4$ against $61.5$. For $N$ from $4$ to $8$ the unbiased rule is better. And no rule at all is the best one for all $N$: the constant rule $4$ makes no error for $N = 4$, and the constant rule $5$ makes none for $N = 5$. A rule that is as good as both would have to answer $4$ and also $5$ to the draw $1, 2, 3, 4$, which is possible in both boxes.

*What one should fear is the error, and the error has two parts.*

::live prob-statistics/own-rule show=everywhere

:::write whole-proof proof | The limit for finitely many outcomes
A model has finitely many possible observations $x$. For $\theta$ in an open interval their chances $p_\theta(x)$ are positive and differentiable in $\theta$. A rule $S$ has the mean $m(\theta)$, not necessarily $\theta$. Prove without looking back:

(a) The score has the mean $0$, and $m'(\theta)$ is the mean of $(S - m(\theta))\ell_\theta$.

(b) $\operatorname{Var}_\theta(S) \cdot I(\theta) \ge m'(\theta)^2$.

(c) What does (b) say about a rule that has a variance of $0$ for all $\theta$?
+++ hint
Differentiate $\sum p_\theta(x) = 1$ and $\sum S(x)p_\theta(x) = m(\theta)$. The sums are finite.
+++
(a) As the sums are finite, they may be differentiated term by term. With $p_\theta' = \ell_\theta p_\theta$ the first one gives $\sum \ell_\theta(x)p_\theta(x) = 0$, which is the mean of the score. The second gives $m'(\theta) = \sum S(x)\ell_\theta(x)p_\theta(x)$, the mean of $S\ell_\theta$. Subtract $m(\theta)$ times the mean of the score, which is $0$.

(b) By Cauchy and Schwarz the square of the mean of $(S - m(\theta))\ell_\theta$ is at most the mean of $(S - m(\theta))^2$ times the mean of $\ell_\theta^2$. These are $\operatorname{Var}_\theta(S)$ and $I(\theta)$.

(c) Then $m'(\theta) = 0$ for all $\theta$, so $m$ is constant. This is no surprise, since all chances are positive: a rule without variance gives the same answer for all data, and it learns nothing.
:::

:::recall guess
This was your rule at the beginning:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A rule is judged before the data are seen, for each possible value of the parameter. Its mean squared error is the variance plus the square of the bias.
- What does not depend on the parameter, given the rest, is noise that one can produce oneself. Average over it.
- If the possible observations are the same for all parameters, the two sums may be differentiated term by term and $0 < I(\theta) < \infty$, the information sets a limit for the variance of unbiased rules: $\frac{1}{I(\theta)}$. For $n$ independent observations of the same kind it is $\frac{1}{nI(\theta)}$.
- An edge that moves with the parameter can often be found much faster, as with the tickets.
:::

## Problems

:::write tickets-returned proof | Put the tickets back
Now each of the two tickets that you draw is put back before the next one is drawn. Let $M$ be the larger one of the two numbers $X_1$ and $X_2$, or their common value.

(a) Is $M$ still sufficient for $N$?

(b) Average the unbiased rule $2X_1 - 1$ over all draws with the same $M$. Write the result as a quotient of a difference of cubes and a difference of squares.

(c) Guess the rule for $n$ draws, and prove directly that it is unbiased.
+++ hint
How many ordered pairs have the largest number $m$? For (c), find the chance of $M = m$ and add up.
+++
(a) Yes. Each ordered pair of numbers from $1$ to $N$ has the chance $\frac{1}{N^2}$. Given $M = m$, all pairs with the largest number $m$ are equally likely, whatever $N \ge m$ is.

(b) There are $m^2 - (m-1)^2 = 2m - 1$ such pairs. In $m$ of them $X_1 = m$, and in the others $X_1$ takes each value from $1$ to $m - 1$ once. So the mean of $X_1$ is $\frac{m^2 + \frac{m(m-1)}{2}}{2m-1}$, and the rule becomes
$$\begin{aligned}
\frac{2m^2 + m(m-1)}{2m-1} - 1 &= \frac{3m^2 - 3m + 1}{2m-1} \\
&= \frac{m^3 - (m-1)^3}{m^2 - (m-1)^2} .
\end{aligned}$$

(c) The guess is $\frac{m^{n+1} - (m-1)^{n+1}}{m^n - (m-1)^n}$. The chance of $M = m$ is $\frac{m^n - (m-1)^n}{N^n}$. So the mean is $\frac{1}{N^n}\sum_{m=1}^{N}\left(m^{n+1} - (m-1)^{n+1}\right) = \frac{N^{n+1}}{N^n} = N$.
:::

:::write lifetimes proof | How long does it last?
The time until a lamp fails has the density $\frac1\theta e^{-t/\theta}$ for $t > 0$, with an unknown mean $\theta > 0$. One tests $n$ lamps, and their times $T_1, \dots, T_n$ are independent. You may differentiate under the integral. The variance of one time is $\theta^2$.

(a) Find the information of one lamp and the limit for unbiased rules from $n$ lamps. Is it reached?

(b) The smallest of the $n$ times has the same kind of law with the mean $\frac\theta n$. So $n$ times the smallest time is unbiased too. Compare its variance with the limit.

(c) Find the factor $c$ for which $c(T_1 + \dots + T_n)$ has the smallest mean squared error. Is this rule unbiased?
+++ hint
The score is the derivative of $-\ln\theta - \frac t\theta$. For (c) calculate variance and bias.
+++
(a) The score is $-\frac1\theta + \frac{t}{\theta^2} = \frac{t - \theta}{\theta^2}$, and the mean of its square is $\frac{\theta^2}{\theta^4} = \frac{1}{\theta^2}$. So the limit is $\frac{\theta^2}{n}$. The average of the times is unbiased and has this variance.

(b) A time with the mean $\frac\theta n$ has the variance $\frac{\theta^2}{n^2}$. Multiplied by $n$ it has the variance $\theta^2$, as if there were only one lamp. All the other lamps have been wasted.

(c) The sum has the mean $n\theta$ and the variance $n\theta^2$. So the mean squared error is $\theta^2\left(c^2n + (cn - 1)^2\right)$. It is smallest where $2cn + 2n(cn - 1) = 0$, so for $c = \frac{1}{n+1}$. This rule is too small on average, and it is better than the average for every $\theta$: the mean squared error is $\frac{\theta^2}{n+1}$ in place of $\frac{\theta^2}{n}$.
:::

:::write averaging-is-a-shadow proof | Averaging is a shadow
Let $\mathcal X$ be a finite set, and let each $x \in \mathcal X$ have a chance $p(x) > 0$, with the sum $1$. For functions $f, g$ from $\mathcal X$ to $\mathbb{R}$ let $\langle f, g\rangle = \sum p(x)f(x)g(x)$. The set $\mathcal X$ is divided into nonempty blocks, and $U$ is the space of the functions that are constant on each block.

(a) Show that $\langle\ ,\ \rangle$ is an inner product. What is $\langle f, 1\rangle$?

(b) For a function $S$ let $\bar S(x)$ be the mean of $S$ over the block of $x$, with the weights $p$. Show that $\bar S$ is the orthogonal projection of $S$ onto $U$.

(c) Read off the theorem on averaging. Where in this picture is the parameter, and what does "sufficient" mean?
+++ hint
Show that $S - \bar S$ is perpendicular to the function that is $1$ on one block and $0$ elsewhere.
+++
(a) It is linear in each variable and symmetric, and $\langle f, f\rangle = \sum p(x)f(x)^2$ is positive unless $f = 0$, since all $p(x) > 0$. The number $\langle f, 1\rangle$ is the mean of $f$.

(b) $\bar S$ lies in $U$. Let $u$ be $1$ on a block $B$ and $0$ elsewhere. On $B$ the function $\bar S$ has the constant value $\frac{\sum_B p(x)S(x)}{\sum_B p(x)}$. So $\langle S, u\rangle = \sum_B p(x)S(x) = \langle\bar S, u\rangle$. These functions $u$ span $U$, so $S - \bar S$ is perpendicular to $U$.

(c) A constant function $g$ lies in $U$. So $\bar S - g$ lies in $U$ and is perpendicular to $S - \bar S$, and Pythagoras gives $\|S - g\|^2 = \|\bar S - g\|^2 + \|S - \bar S\|^2$. With $u = 1$ one gets that the means of $S$ and $\bar S$ agree. The weights $p$ can change with the parameter, and with them the inner product and the projection. Sufficient means that the projection onto $U$ is the same for all parameters.
:::
