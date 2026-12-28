---
id: dev.prob.line.gauss-markov.two-stones
title: Why squares?
status: draft
commission: the reading "why-least-squares" of the inquiry "straight-line" in docs/proposals/levels (issue 1645)
checks: dev.prob.line.gauss-markov.two-stones/checks/
mathematics: dev.prob.line.gauss-markov.two-stones/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

You have two stones and a balance with two pans. The balance shows [by how much the left pan is heavier][^balance], but each time with an error. The error does not depend on what lies in the pans. It has the [mean $0$ and the variance $\sigma^2 > 0$][^variance], and the errors of two weighings are uncorrelated.

There is time for two weighings. You could weigh the first stone and then the second one. Then each weight is known with the variance $\sigma^2$.

[^balance]: ![balance]
  Both stones may lie in the same pan, or one in each. Then the balance shows the sum or the difference of the two weights.

[^variance]: The variance of a random number $Z$ is the mean of $(Z - m)^2$, where $m$ is the mean of $Z$. It says how far $Z$ strays. Two numbers with the means $m$ and $m'$ are *uncorrelated* if the mean of $(Z - m)(Z' - m')$ is $0$. Independent numbers with finite variances are.

:::write guess line | A better plan?
Can two weighings tell you *both* weights with a smaller variance than $\sigma^2$? What would you put into the pans?
:::

## Both stones, both times

Put both stones into the left pan, and then one into each pan. If the weights are $\beta_1$ and $\beta_2$, the balance shows

$$Y_1 = \beta_1 + \beta_2 + \varepsilon_1, \qquad Y_2 = \beta_1 - \beta_2 + \varepsilon_2 ,$$

where $\varepsilon_1$ and $\varepsilon_2$ are the errors.

:::pause
How do you find $\beta_1$ from $Y_1$ and $Y_2$? What is the variance of your answer?
+++
Take $\frac12Y_1 + \frac12Y_2$. This is $\beta_1 + \frac12\varepsilon_1 + \frac12\varepsilon_2$. The mean of the square of the error is $\frac14\sigma^2 + \frac14\sigma^2 = \frac12\sigma^2$, since the mean of $\varepsilon_1\varepsilon_2$ is $0$. For $\beta_2$ take $\frac12Y_1 - \frac12Y_2$. It has the same variance.
:::

The variance is halved, for *both* stones. The balance has not become better, and you have not worked longer. Where does the gain come from?

::live prob-line/own-plan show=alone

## Uncertainty is a length

Each estimate so far was a sum of the results with certain factors. Call these factors the *weights* of the estimate, and write them as a vector $a$. Let there be $n$ results $Y_1, \dots, Y_n$ with errors as above. The estimate is $a_1Y_1 + \dots + a_nY_n$ with fixed weights, and it differs from its mean by $a_1\varepsilon_1 + \dots + a_n\varepsilon_n$. If the mean is the number that one wants to know, this is the error of the estimate. When it is squared, the products of different errors have the mean $0$. What remains is

$$\text{variance} = \sigma^2\,(a_1^2 + \dots + a_n^2) = \sigma^2\,\|a\|^2 .$$

*So the uncertainty of an estimate, its standard deviation, is $\sigma$ times the length of its list of weights.* For one stone at a time the list for $\beta_1$ was $(1, 0)$. With both stones it was $\left(\frac12, \frac12\right)$, and [this is shorter][^shorter].

[^shorter]: ![shorter]
  Two lists of weights. The first one has the length $1$, the second one $\frac{1}{\sqrt2}$.

This also explains why one repeats a measurement. The average of $n$ results has the weights $\frac1n, \dots, \frac1n$, and the squared length is $n \cdot \frac{1}{n^2} = \frac1n$.

::drills lengths

## A third weighing

Now there is time for a third weighing, and you put only the first stone on the balance: $Y_3 = \beta_1 + \varepsilon_3$. There are now several ways to find $\beta_1$. You could still take $\frac12Y_1 + \frac12Y_2$, or simply $Y_3$. Or you could mix the two.

Which weights $a = (a_1, a_2, a_3)$ are allowed? The estimate should be *unbiased*: whatever the true weights of the stones are, its mean should be $\beta_1$. The mean of $a_1Y_1 + a_2Y_2 + a_3Y_3$ is

$$(a_1 + a_2 + a_3)\,\beta_1 + (a_1 - a_2)\,\beta_2 .$$

So we need $a_1 + a_2 + a_3 = 1$ and $a_1 - a_2 = 0$. The solutions are the vectors $(s, s, 1 - 2s)$ for all numbers $s$. They form a line in space.

:::pause
Which point of this line is nearest to the origin? What do you see if you compare the direction of the line with the columns $(1, 1, 1)$ and $(1, -1, 0)$, which say how $\beta_1$ and $\beta_2$ enter the three results?
+++
The squared length is $2s^2 + (1 - 2s)^2 = 6s^2 - 4s + 1$. It is least for $s = \frac13$. So the shortest list is $\left(\frac13, \frac13, \frac13\right)$, and the variance is $\frac13\sigma^2$. The line has the direction $(1, 1, -2)$, and this is perpendicular to both columns.
:::

This is no accident. The two conditions say which products $a$ has with the two columns. If one walks along the line, these products do not change. So one walks at a right angle to both columns, and to [the plane that they span][^plane]. The line meets this plane in one point, and *the point where a line crosses a plane at a right angle is the point of the line nearest to any point of the plane*, so also to the origin.

[^plane]: ![plane]
  The plane $W$ is spanned by the two columns. All unbiased lists of weights end on the upright line. The shortest one, $a_0$, lies in the plane.

## The shortest weights

Now for any number of results. Let $X$ be the matrix whose columns say how the unknown numbers $\beta_1, \dots, \beta_p$ enter the results. Then $Y = X\beta + \varepsilon$. The errors have the mean $0$ and the same variance $\sigma^2$, and any two of them are uncorrelated. Let $W$ be the space that the columns span, and let $P$ be the [orthogonal projection][^projection] onto $W$. We want to estimate a combination $\lambda^{\mathsf T}\beta = \lambda_1\beta_1 + \dots + \lambda_p\beta_p$, for example one of the $\beta_i$, or a difference.

[^projection]: $Pv$ is the point of $W$ that is nearest to $v$, and $v - Pv$ is perpendicular to $W$. See [How is the shadow of a vector computed?](/read/dev.lin.nearest.shadow.stick-and-table)

The mean of $a^{\mathsf T}Y$ is $a^{\mathsf T}X\beta$. It is $\lambda^{\mathsf T}\beta$ for every $\beta$ exactly if $X^{\mathsf T}a = \lambda$. We suppose that there is [at least one such $a$][^estimable].

[^estimable]: Otherwise there is no linear unbiased estimate. If both stones always lie together in the left pan, only their sum can be found. No $a$ gives $\beta_1$, for one gram more in the first stone and one less in the second one would change nothing.

Take any allowed $a$. The difference $a - Pa$ is perpendicular to all columns of $X$, so $X^{\mathsf T}(a - Pa) = 0$. So [$Pa$ is allowed too][^allowed]. By Pythagoras $\|a\|^2 = \|Pa\|^2 + \|a - Pa\|^2$, and so $Pa$ is shorter than $a$, unless $a = Pa$.

[^allowed]: $X^{\mathsf T}Pa = X^{\mathsf T}a - X^{\mathsf T}(a - Pa) = \lambda - 0$.

Could two people who start with different allowed lists end at different points of $W$? Let $a_0$ and $a_1$ both be allowed and lie in $W$. Then $X^{\mathsf T}(a_0 - a_1) = \lambda - \lambda = 0$, so $a_0 - a_1$ is perpendicular to $W$. But it also lies in $W$. So it is $0$. *There is one shortest list, and everybody finds it.*

And what does this list calculate? Let $b$ be a best solution of $Xb = Y$ in the sense of [least squares][^least], so that $Xb = PY$. Since $a_0$ lies in $W$, it has the same product with $Y$ as with $PY$:

$$a_0^{\mathsf T}Y = a_0^{\mathsf T}PY = a_0^{\mathsf T}Xb = \lambda^{\mathsf T}b .$$

[^least]: The system $Xb = Y$ has no solution as a rule. One takes the $b$ for which $\|Y - Xb\|$ is least, and then $Xb$ is the shadow $PY$ of $Y$. See [Which solution is best when none exists?](/read/dev.lin.nearest.best.three-points)

So the shortest weights are those of the method of least squares.

:::atom prob.line.gauss-markov | The shortest weights
Let $Y = X\beta + \varepsilon$, where the errors have the mean $0$ and the same variance $\sigma^2$, and any two of them are uncorrelated. Let $X^{\mathsf T}a = \lambda$ for at least one $a$, and let $b$ be a least squares estimate.

(a) $a^{\mathsf T}Y$ has the mean $\lambda^{\mathsf T}\beta$ for every $\beta$ exactly if $X^{\mathsf T}a = \lambda$.

(b) Exactly one of these $a$ lies in the space $W$ spanned by the columns of $X$. Call it $a_0$. Then $\lambda^{\mathsf T}b = a_0^{\mathsf T}Y$.

(c) (Gauss and Markov) For all $a$ with $X^{\mathsf T}a = \lambda$

$$\operatorname{Var}(a^{\mathsf T}Y) = \sigma^2\|a_0\|^2 + \sigma^2\|a - a_0\|^2 .$$

So among all unbiased estimates that are linear in $Y$, the one by least squares has the least variance.
:::

When one looks for the best solution of a system without a solution, squares are [a choice][^earlier] that makes the calculation easy. Here they have a reason. The variance of a weighted sum of uncorrelated numbers with the same variance $\sigma^2$ is $\sigma^2$ times a sum of squares, and so it is a squared length in the sense of Pythagoras. *The right angle in the space of the data comes from errors that are uncorrelated and have the same variance.*

[^earlier]: One could also take the residuals, the results minus the heights of the line, and make the sum of their absolute values least. As a rule this gives another line.

::drills shortest

::live prob-line/own-plan show=shortest

## Where should one measure?

A straight line $y = c + dx$ is such a model. At the places $x_1, \dots, x_n$ one measures the heights $Y_i = c + dx_i + \varepsilon_i$, with errors as before and $\sigma > 0$. Let $\bar x$ be the average of the places, $x_i' = x_i - \bar x$, and $S = \sum x_i'^2$. We suppose that the places are not all equal, so $S > 0$.

:::pause
The vectors $(1, \dots, 1)$ and $x' = (x_1', \dots, x_n')$ are perpendicular and span $W$. Which multiple of $x'$ is an allowed list of weights for the slope $d$? What is its squared length?
+++
The mean of $\sum a_iY_i$ is $c\sum a_i + d\sum a_ix_i$. For $a = tx'$ the first sum is $0$, and the second one is $t\sum x_i'x_i = t\sum x_i'^2 = tS$. So $t = \frac1S$. The list $\frac1Sx'$ lies in $W$, so it is the shortest one. Its squared length is $\frac{1}{S^2} \cdot S = \frac1S$.
:::

So the slope is known with the variance $\frac{\sigma^2}{S}$, and *the factor $\frac1S$ is known before a single height has been measured*. It depends on the places only. Put them far apart. If the places must lie between $-1$ and $1$ and their number $n$ is even, the surest slope comes from [half of them at each end][^ends], with $S = n$.

[^ends]: Always $S \le \sum x_i^2 \le n$, since $\bar x$ is the number for which $\sum (x_i - \bar x)^2$ is least.

But then one never sees what happens in between, and whether the heights lie on a line at all. The theorem takes it for granted that the model is true. It does not test it.

The height of the fitted line above a place $x$ is the average $\bar Y$ of the heights plus $x - \bar x$ times the slope. So the weight of $Y_i$ is $\frac1n + \frac{(x - \bar x)x_i'}{S}$. This list lies in $W$ and is unbiased, so it is the shortest. Its two parts are perpendicular, since the sum of the $x_i'$ is $0$. So their squared lengths add up to

$$\frac1n + \frac{(x - \bar x)^2}{S} .$$

The line is surest above the centre of the places, and [farther out it becomes less and less sure][^trumpet].

[^trumpet]: ![trumpet]
  The band shows the height of the line with its standard deviation on both sides, for five places. The band is narrowest above the centre. The standard deviation is the root of the variance.

::drills places

::live prob-line/own-places

## What if the estimate is not linear?

The theorem compares only estimates of the form $a^{\mathsf T}Y$. This is easily forgotten.

:::pause no
Three results have independent errors, each spread evenly over the interval from $-1$ to $1$. All three measure the same unknown number $m$. Is their average the best unbiased estimate of $m$?
+++
Take the middle between the smallest and the largest result. It is unbiased as well, because the errors are symmetric about $0$. The average has the variance $\frac19$. For the middle [one finds][^middle] $\frac1{10}$, which is less. Errors with a sharp border show it best at the ends.
:::

[^middle]: This takes an integral over the pairs of a smallest and a largest value. The calculation stands with [the example](/atom/prob.line.false-best.witness).

The middle between the smallest and the largest is not a weighted sum with fixed weights. Which of the three results gets the weight $\frac12$ depends on the results. So the theorem does not speak about it.

If the errors are independent and all have the same normal law, nothing of this kind can happen.

:::atom prob.line.normal-best | For normal errors nothing unbiased is better
If the errors are independent and normal with the same variance $\sigma^2 > 0$, then each unbiased estimate of $\lambda^{\mathsf T}\beta$ that has a finite variance for every $\beta$, linear or not, has at least the variance of $\lambda^{\mathsf T}b$, for every $\beta$.
:::

Its proof needs a new idea: a limit for *every* unbiased rule. The idea is that one can only find out what makes a difference to the chances of the results.

::drills best

:::write whole-proof proof | The shortest list of weights
Let $X$ be a real matrix with $n$ rows, let $W$ be the space spanned by its columns, and let $\lambda = X^{\mathsf T}a$ for some $a \in \mathbb{R}^n$. Prove without looking back:

(a) There is a vector $a_0 \in W$ with $X^{\mathsf T}a_0 = \lambda$.

(b) There is only one.

(c) If $X^{\mathsf T}a = \lambda$ and $a \ne a_0$, then $\|a\| > \|a_0\|$.

What does this say about estimates, and which property of the errors is used for that?
+++ hint
Project $a$ onto $W$. What is perpendicular to $W$ has the product $0$ with every column of $X$.
+++
(a) Let $a_0$ be the orthogonal projection of $a$ onto $W$. Then $a - a_0$ is perpendicular to all columns of $X$, so $X^{\mathsf T}a_0 = X^{\mathsf T}a = \lambda$.

(b) If $a_1 \in W$ also satisfies $X^{\mathsf T}a_1 = \lambda$, then $a_0 - a_1$ lies in $W$ and is perpendicular to all columns of $X$, so to $W$. So it is perpendicular to itself, and $a_0 = a_1$.

(c) The projection of $a$ is a vector as in (a), so it is the only one, $a_0$. By Pythagoras $\|a\|^2 = \|a_0\|^2 + \|a - a_0\|^2 > \|a_0\|^2$.

The estimate $a^{\mathsf T}Y$ is unbiased for $\lambda^{\mathsf T}\beta$ exactly if $X^{\mathsf T}a = \lambda$, because the errors have the mean $0$. Its variance is $\sigma^2\|a\|^2$, because they are uncorrelated and have the same variance. So the weights $a_0$ give the least variance.
:::

:::recall guess
This was your plan for the two stones:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the errors are uncorrelated and have the same variance, the standard deviation of a weighted sum is $\sigma$ times the length of the list of weights.
- All unbiased lists have the same shadow on the space of the model. This shadow is the shortest of them, and it belongs to least squares.
- The variance of the least squares estimate is a multiple of $\sigma^2$. The plan of the experiment decides which multiple, before the results are there.
- Ask what was compared. "Best" means here: among the linear unbiased estimates.
:::

## Problems

:::write four-stones proof | Four stones
There are four stones and four weighings, on the balance from the beginning.

(a) Find a plan after which each of the four weights can be estimated with the variance $\frac14\sigma^2$.

(b) In a plan with $n$ weighings let $x$ be the column that says where the first stone lies: $1$ for left, $-1$ for right, $0$ for not used. Show that no linear unbiased estimate of its weight has a variance below $\frac{1}{n}\sigma^2$.

(c) Three stones and three weighings, with $\sigma > 0$: show that no plan has an unbiased list with the variance $\frac13\sigma^2$ for each of the three stones.
+++ hint
(a) Look for four perpendicular columns that contain only $1$ and $-1$. (b) What is $a^{\mathsf T}x$? Use the inequality of Cauchy and Schwarz. (c) When does equality hold in (b)? Which products can two columns with three entries $\pm1$ have?
+++
(a) Put all four stones on the balance each time, with the signs
$$\begin{pmatrix} 1 & 1 & 1 & 1 \\ 1 & 1 & -1 & -1 \\ 1 & -1 & 1 & -1 \\ 1 & -1 & -1 & 1 \end{pmatrix} .$$
A row is a weighing, a column is a stone. The columns are perpendicular and have the squared length $4$. So a quarter of the first column is an allowed list for the first stone, with the squared length $\frac{1}{16} \cdot 4 = \frac14$. The same holds for the others.

(b) An unbiased list $a$ has the product $1$ with $x$. So $1 = (a^{\mathsf T}x)^2 \le \|a\|^2\|x\|^2 \le n\|a\|^2$.

(c) By (b) equality needs that the column has no $0$, so $\|x\|^2 = 3$, and that $a$ is a multiple of $x$, so $a = \frac13x$. An unbiased list for the first stone has the product $0$ with the columns of the others. So the columns would have to be perpendicular. But the product of two columns with three entries $\pm1$ is a sum of three odd numbers, so it is not $0$. *Whether a plan is good depends on numbers, and not only on skill.*
:::

:::write bad-instrument proof | A good instrument and a bad one
Two instruments measure the same number $m$. Their errors are uncorrelated with the mean $0$, but the first one has the variance $1$ and the second one the variance $4$.

(a) Compare the first instrument alone with the average of both.

(b) Find the best linear unbiased estimate. Is it worth while to look at the bad instrument at all?

(c) Now let there be $n$ results $Y_i = m + \varepsilon_i$, where the errors have the mean $0$ and the known variances $v_i > 0$, and any two are uncorrelated. Show that $\sum \frac{Y_i}{v_i} \Big/ \sum \frac{1}{v_i}$ is the linear unbiased estimate of $m$ with the least variance, and that this variance is $1 \Big/ \sum \frac{1}{v_i}$.
+++ hint
Divide each result by something, so that all errors have the same variance.
+++
(a) The variances are $1$ and $\frac{1 + 4}{4} = \frac54$. So the average is worse than the good instrument alone.

(c) Put $Z_i = \frac{Y_i}{\sqrt{v_i}}$. The error of $Z_i$ has the variance $1$, and $Z_i$ has the mean $x_im$ with $x_i = \frac{1}{\sqrt{v_i}}$. This is a model with one column $x$ and errors of equal size. A linear estimate from the $Z_i$ is also one from the $Y_i$, and the other way round. The shortest list lies on the line of $x$, and its product with $x$ is $1$. So it is $\frac{x}{\|x\|^2}$. Here $\|x\|^2 = \sum \frac{1}{v_i}$. The estimate is $\frac{1}{\|x\|^2}\sum x_iZ_i$, as claimed, and its variance is $\frac{1}{\|x\|^2}$.

(b) For $v_1 = 1$ and $v_2 = 4$ this is $\frac45Y_1 + \frac15Y_2$ with the variance $\frac45$. So even a bad instrument helps, if one listens to it a little.
:::

:::write lines-that-cross proof | Two ways to know a line
At the places $-1$, $0$, $1$ one measures the heights of a line $y = c + dx$. The errors are as in the text, with $\sigma > 0$.

(a) Find the weights of the least squares estimates of $c$ and of $d$.

(b) Show that these two estimates are uncorrelated.

(c) Now let the places be $0$, $1$, $2$. Find the weights for the height above $0$. Are the estimates of this height and of the slope still uncorrelated? What is their covariance, and what does its sign say about the two errors?
+++ hint
Two sums $a^{\mathsf T}Y$ and $a'^{\mathsf T}Y$ are uncorrelated exactly if $a^{\mathsf T}a' = 0$, provided $\sigma > 0$. Why?
+++
(a) For $c$ the weights are $\left(\frac13, \frac13, \frac13\right)$, for $d$ they are $\left(-\frac12, 0, \frac12\right)$. Both lie in the space spanned by $(1, 1, 1)$ and $(-1, 0, 1)$, and they satisfy the conditions.

(b) The mean of the product of the errors $a^{\mathsf T}\varepsilon$ and $a'^{\mathsf T}\varepsilon$ is $\sigma^2a^{\mathsf T}a'$, because only the products $\varepsilon_i\varepsilon_i$ have a mean different from $0$. Here $a^{\mathsf T}a' = 0$.

(c) The height above $0$ is the height above the centre $1$ minus the slope. So its weights are $\left(\frac13, \frac13, \frac13\right) - \left(-\frac12, 0, \frac12\right) = \left(\frac56, \frac13, -\frac16\right)$. The product with $\left(-\frac12, 0, \frac12\right)$ is $-\frac5{12} - \frac1{12} = -\frac12$. So the covariance is $-\frac12\sigma^2$. The error of the height at $0$ is the error of the height at $1$ minus the error of the slope. The first of these is uncorrelated with the error of the slope. So the covariance is minus the variance of the slope, and the product of the two errors is negative on average. This is a statement about a mean. How likely each sign is depends on the law of the errors.
:::
