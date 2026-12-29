---
id: dev.prob.line.residual.three-angles
title: How does one measure the noise with the same data?
status: draft
commission: the reading "how-noise-is-measured" of the inquiry "straight-line" in docs/proposals/levels (issue 1645)
checks: dev.prob.line.residual.three-angles/checks/
mathematics: dev.prob.line.residual.three-angles/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Somebody measures the three angles of a triangle in the plane, each once, and finds $61$, $52$ and $70$ degrees. Together they are $183$ degrees. The true angles are not known, and nothing was measured twice. Suppose that the three errors have the mean $0$, the same [variance $\sigma^2$][^variance], and are uncorrelated.

[^variance]: The variance is the mean of the square of the error. *Uncorrelated* means that the product of two different errors has the mean $0$. Then a sum $a_1\varepsilon_1 + \dots + a_n\varepsilon_n$ of errors has the variance $\sigma^2\|a\|^2$. See [Why squares?](/read/dev.prob.line.gauss-markov.two-stones)

:::write guess line | How good is the instrument?
Can one estimate $\sigma^2$ from these three numbers? What would you say?
:::

## A direction that the angles do not reach

Whatever the true angles are, their sum is $180$. So the sum of the three results, minus $180$, is the sum of the three errors. It contains nothing else:

$$183 - 180 = 3 = \varepsilon_1 + \varepsilon_2 + \varepsilon_3 .$$

:::pause
What is the mean of $(\varepsilon_1 + \varepsilon_2 + \varepsilon_3)^2$? Which estimate of $\sigma^2$ do you get from this?
+++
The sum has the weights $(1, 1, 1)$ and the variance $3\sigma^2$. So $\frac13(\varepsilon_1 + \varepsilon_2 + \varepsilon_3)^2$ has the mean $\sigma^2$. Here it is $\frac{9}{3} = 3$. So we estimate the standard deviation of one measurement as $\sqrt3 \approx 1.7$ degrees.
:::

What we know of the errors does not tell us how far this estimate strays from $\sigma^2$. But it is [right on average][^onaverage], and it needs nothing that we do not know.

[^onaverage]: Measure many triangles with this instrument, and let the three errors of one triangle be independent of those of the others and have the same joint law each time. Then the average of the estimates tends to $\sigma^2$, by the law of large numbers. The triangles need not be equal.

Let us draw what happened. Subtract $60$ from each result, so that the true values have the sum $0$. The results become $Y = (1, -8, 10)$, a point in space. The true values are a point of the plane $W$ of all vectors with the sum $0$. The point $Y$ [does not lie in this plane][^plane]. Its shadow is $(0, -9, 9)$, and $(1, 1, 1)$ sticks out. The squared length of this vector is $3$, our estimate.

[^plane]: ![plane]
  The unknown truth $\mu$ lies somewhere in the plane. The part $Y - PY$ that sticks out does not depend on where.

*The model is a subspace. What is perpendicular to it cannot come from the truth, so it is noise.*

## Dividing by the right number

Now for any number of dimensions. Let $Y = \mu + \varepsilon$ in $\mathbb{R}^n$, where the unknown $\mu$ lies in a known subspace $W$ of the dimension $r < n$. Let $P$ be the orthogonal projection onto $W$. The vector $Y - PY$ is called the *residual*. Since $\mu - P\mu = 0$, it is

$$Y - PY = \varepsilon - P\varepsilon .$$

How long is it? A first guess: there are $n$ errors with the variance $\sigma^2$, so its squared length should be about $n\sigma^2$.

:::pause
Test this with two measurements $Y_1$ and $Y_2$ of one length $m$. Let each error be $1$ or $-1$ with the chance $\frac12$, independently, so that $\sigma^2 = 1$. The space $W$ consists of the vectors $(m, m)$. Calculate the squared length of the residual for the four cases. What is its mean?
+++
$PY$ has the average as both entries. If the errors agree, the residual is $0$. If they differ, it is $(1, -1)$ or $(-1, 1)$, with the squared length $2$. The mean is $1$, and not $2$.
:::

The point $PY$ is at most as far from $Y$ as the true point $(m, m)$ is, since it is the nearest point of $W$. The estimate takes over the part of the noise that lies in $W$, and [only the rest is left][^rest].

[^rest]: ![rest]
  The noise $\varepsilon$ is split into a part in $W$, which the estimate takes over, and a part at right angles to it, which one can see.

Choose an orthonormal basis $u_1, \dots, u_{n-r}$ of the space perpendicular to $W$. The coordinates of the residual are $u_1^{\mathsf T}\varepsilon, \dots, u_{n-r}^{\mathsf T}\varepsilon$, because $P\varepsilon$ is perpendicular to all $u_i$. Each is a weighted sum of the errors with weights of the length $1$. So each has the variance $\sigma^2$, and there are $n - r$ of them. *The squared length of the residual has the mean $(n - r)\sigma^2$.* The number $n - r$ is called the number of its *degrees of freedom*. We divide by it, and write

$$s^2 = \frac{\|Y - PY\|^2}{n - r} .$$

For a plain average $W$ is a line, so one divides by $n - 1$. For a straight line through $n > 2$ points, not all at the same place, one divides by $n - 2$.

::drills freedom

## The two parts know nothing of each other

Here are five measurements that we shall keep. The numbers are invented. At the places $-2, -1, 0, 1, 2$ the heights are $1, 3, 2, 5, 4$. Least squares gives the line $y = 3 + 0.8x$. [Its residuals][^five] are $-0.4$, $0.8$, $-1$, $1.2$, $-0.6$, and the sum of their squares is $3.6$. So $s^2 = \frac{3.6}{3} = 1.2$.

[^five]: ![five]
  Five measured heights and their line. Is the slope real, or could a horizontal line have given such points?

The slope is estimated with the variance $\frac{\sigma^2}{10}$, since the places have the sum $0$ and their squares the sum $10$, so that the weights are the places divided by $10$. We do not know $\sigma^2$, but we can put $s^2$ in its place. So we estimate the standard deviation of the slope as $\sqrt{0.12} \approx 0.35$. Compared with it, the slope $0.8$ is large: it is $2.31$ times as large.

But one has to be careful. We have used the same data twice, for the slope and for the noise. Could it be that a lucky estimate comes together with a small $s$?

:::pause yes
Take the two measurements with errors $\pm1$ again. You hear that the average is wrong by $1$. Does this tell you anything about the residual?
+++
If the average is wrong by $1$, both errors are $1$, or both are $-1$. So the residual is $0$. The part in $W$ and the part that sticks out are uncorrelated, and still the average, if it is wrong, tells you the whole residual. If it is right, it tells you the length of the residual.
:::

So right angles alone are not enough. We now suppose that the errors are [independent and normal][^normal]. Then $\frac1\sigma\varepsilon$ has the density

[^normal]: A *standard normal* variable has the density $\frac{1}{\sqrt{2\pi}}e^{-x^2/2}$. An error is normal here if it is $\sigma$ times such a variable, with $\sigma > 0$. The joint density of independent variables is the product of their densities.

$$\frac{1}{(2\pi)^{n/2}}\,e^{-\frac12(x_1^2 + \dots + x_n^2)} = \frac{1}{(2\pi)^{n/2}}\,e^{-\frac12\|x\|^2} .$$

Look at both sides. On the left stands a product, so the coordinates are independent. On the right there is only the length of $x$. *The density does not know which axes we have chosen.* So we may turn the axes: an orthogonal matrix keeps lengths and volumes. In the new axes the density has the same form, and so the new coordinates are again independent and standard normal.

Now choose axes that suit the question. Take an orthonormal basis of $W$, and complete it by an orthonormal basis of the space perpendicular to $W$. The part in $W$ uses the first coordinates, and the residual uses the others. So the two parts are independent.

:::atom prob.line.split | Perpendicular parts of a normal vector
Let $Z$ have $n$ independent standard normal coordinates, and let $\mathbb{R}^n$ be the sum of subspaces that are perpendicular to each other. Then the orthogonal projections of $Z$ onto these subspaces are independent. In every orthonormal basis of a subspace the coordinates of its projection are again independent and standard normal.
:::

This rested on a density that does not change under rotations. [Such a density is rare][^only] among independent errors. For other uncorrelated errors with the same variance the two parts are still uncorrelated, but nothing more is promised.

[^only]: Let $n \ge 2$. If the coordinates of a random vector are independent and its law does not change under any orthogonal change of the axes, then the coordinates are normal with the mean $0$ and the same variance, or all of them are $0$. This is a theorem named after [Maxwell](/atom/prob.gaussian.maxwell).

::drills two-parts

## A quotient without an unknown

The slope is one case of an estimate with weights $a_0 \ne 0$ in $W$. Its error is $a_0^{\mathsf T}\varepsilon$, with the standard deviation $\sigma\|a_0\|$. So $Z = \frac{a_0^{\mathsf T}\varepsilon}{\sigma\|a_0\|}$ is standard normal. But we do not know $\sigma$, and use $s$:

$$T = \frac{a_0^{\mathsf T}\varepsilon}{s\,\|a_0\|} = \frac{Z}{s/\sigma} .$$

(Only with the chance $0$ is $s = 0$, since $\frac{(n-r)s^2}{\sigma^2}$ is the sum of the squares of at least one standard normal variable. In this case put $T = 0$.)


What is the law of this number? Multiply all errors by $10$, or by any other positive number. Then $Z$ is the same as before, and $s$ and $\sigma$ are multiplied by this number. *So the law of $T$ does not depend on $\sigma$.* It depends only on the number $k = n - r$ of degrees of freedom: $Z$ is standard normal, $\frac{ks^2}{\sigma^2}$ is the sum of the squares of $k$ standard normal variables, and by the last theorem all of them are independent. One can put this law in a table, once and for all.

It is called the *$t$ law* with $k$ degrees of freedom. William Gosset found it in 1908, when he worked for a brewery, and published it under the name Student. In this table stands a number $c$ for which $T$ lies between $-c$ and $c$ with the chance $0.95$, up to an error of less than $0.001$. The last column is for the case that one knows $\sigma$ and divides by it, so there $Z$ stands in place of $T$:

| $k$ | $1$ | $2$ | $3$ | $4$ | $10$ | $30$ | $\sigma$ known |
|---|---|---|---|---|---|---|---|
| $c$ | $12.71$ | $4.30$ | $3.18$ | $2.78$ | $2.23$ | $2.04$ | $1.96$ |

For the slope we have $k = 3$. Before the measurement the chance is $0.95$, up to this small error, that the absolute value of the error of the slope is at most $3.18 \cdot s\|a_0\|$. For our data this bound is about $3.18 \cdot 0.35 \approx 1.1$. So we answer with an interval of the level $0.95$, up to rounding: *from $-0.3$ to $1.9$*. The method, used with the exact number $c$, is right with the chance $0.95$, [whatever the true line and the true $\sigma$ are][^level].

[^level]: The chance belongs to the method, before the data are there. The true slope is a fixed number in this model and has no law. So the one interval from $-0.3$ to $1.9$ either contains it or not.

So the slope could be $0$, although the points seem to rise. With $\sigma$ known one would take $1.96$. The rest is the price for not knowing it.

:::atom prob.line.residual | What is left over measures the noise
Let $Y = X\beta + \varepsilon$ with $n$ results, and let $r < n$ be the dimension of the space $W$ spanned by the columns of $X$. Let $s^2 = \frac{\|Y - PY\|^2}{n - r}$.

(a) If the errors have the mean $0$ and the same variance $\sigma^2$ and are uncorrelated, then $s^2$ has the mean $\sigma^2$.

(b) If they are independent and normal, then $PY$ and $s^2$ are independent.

(c) Let $\lambda \ne 0$, let $a_0 \in W$ with $X^{\mathsf T}a_0 = \lambda$, and let $b$ be a least squares estimate. If the errors are independent and normal, then
$$\frac{\lambda^{\mathsf T}b - \lambda^{\mathsf T}\beta}{s\,\|a_0\|}$$
has the $t$ law with $n - r$ degrees of freedom, for every $\beta$ and every $\sigma > 0$.
:::

::drills intervals

::live prob-line/own-points show=slope

## Why the numbers in the table are larger

On average $\frac{s^2}{\sigma^2}$ is $1$. Sometimes it is smaller, and then $|T|$ becomes larger. Sometimes it is larger, and then $|T|$ becomes smaller. Do the two not cancel?

They do not. Let $c > 0$. For a fixed value $q > 0$ of $\frac{s^2}{\sigma^2}$ the chance of $|T| \le c$ is $G(q) = P(|Z| \le c\sqrt q)$. The [graph of $G$ is bent downwards][^bent]. So it lies [below its tangent][^tangent] at $q = 1$, except at the point $q = 1$ itself. The mean of $q$ is $1$, and at $1$ the tangent has the height $G(1)$. So the mean height of the tangent is $G(1)$, and the mean of $G$ is less, since $q$ is not constant.

[^bent]: ![bent]
  The chance that $|T|$ is at most $c$, for a given $q$. The dot halfway between two points of the graph lies below the graph.

[^tangent]: The slope of $G$ is $G'(q) = \frac{c}{\sqrt{2\pi q}}\,e^{-c^2q/2}$ for $q > 0$, and this decreases strictly when $q$ grows.

:::atom prob.line.student | The price of not knowing the noise
Let $T$ have the $t$ law with $k$ degrees of freedom, and let $Z$ be standard normal. For every $c > 0$

$$P(|T| > c) > P(|Z| > c) ,$$

and for $k \to \infty$ the left side converges to the right side. The density of $T$ is a constant times $\left(1 + \frac{t^2}{k}\right)^{-\frac{k+1}{2}}$.
:::

With thirty degrees of freedom the difference is small. With one it is enormous: the density falls only like $\frac{1}{t^2}$, and [the law has no mean][^cauchy].

[^cauchy]: For $k = 1$ the density is $\frac{1}{\pi(1 + t^2)}$. The integral of $\frac{|t|}{1 + t^2}$ is infinite.

:::write whole-proof proof | Counting the noise
Let $W$ be a subspace of $\mathbb{R}^n$ of the dimension $r < n$, let $\mu \in W$ and $Y = \mu + \varepsilon$, and let $P$ be the orthogonal projection onto $W$. Prove without looking back:

(a) $Y - PY$ does not depend on $\mu$.

(b) If the errors have the mean $0$ and the same variance $\sigma^2$ and are uncorrelated, then $\|Y - PY\|^2$ has the mean $(n - r)\sigma^2$.

(c) If the errors are independent and normal with the mean $0$ and the same variance $\sigma^2 > 0$, then $PY$ and $Y - PY$ are independent.
+++ hint
Choose an orthonormal basis of $W$, and complete it to one of $\mathbb{R}^n$.
+++
(a) $Y - PY = (\mu - P\mu) + (\varepsilon - P\varepsilon)$, and $P\mu = \mu$.

(b) Let $u_{r+1}, \dots, u_n$ be an orthonormal basis of the space perpendicular to $W$. The squared length of $\varepsilon - P\varepsilon$ is the sum of the squares of $u_i^{\mathsf T}\varepsilon$ for $i > r$. Each of these $n - r$ numbers has the mean $0$ and the variance $\sigma^2\|u_i\|^2 = \sigma^2$.

(c) Complete the basis by an orthonormal basis $u_1, \dots, u_r$ of $W$. The density of $\varepsilon$ is a function of $\|x\|$ alone. So the coordinates $u_i^{\mathsf T}\varepsilon$ have the joint density $(2\pi\sigma^2)^{-n/2}e^{-\|y\|^2/(2\sigma^2)}$. This is a product, so they are independent. $PY = \mu + P\varepsilon$ is made from the first $r$ of them, and $Y - PY$ from the others.
:::

:::recall guess
This is what you said about the instrument:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the true values belong to the model, what is perpendicular to the model is noise, whichever point of the model they are.
- The estimate takes over the noise in the space of the model. So divide by the number of dimensions that are left.
- Uncorrelated is a right angle. Independent is more, and for the two parts it comes from the round density of normal errors.
- Look for a quotient in which the unknown cancels. Its law can be written into a table.
:::

## Problems

:::write two-groups proof | Two groups
In one group one has measured $3, 5, 7$, and in another one $8, 10, 12$. The numbers are invented. Suppose that all six results are independent and normal with the same unknown variance $\sigma^2 > 0$. Let the means be $m_1$ and $m_2$.

(a) What is the space $W$, what is its dimension, and what is $PY$?

(b) Find $s^2$, and an interval for $m_2 - m_1$ by a method that is right with the chance $0.95$, up to the rounding of the table.

(c) Somebody treats the two groups separately and uses only the second group for the noise in $m_2$. Which number of the table must be used then? What has one lost?
+++ hint
Which vectors in $\mathbb{R}^6$ are constant on each group? What are the shortest weights for the difference?
+++
(a) $W$ consists of all vectors $(x, x, x, y, y, y)$, and its dimension is $2$. The projection replaces each result by the average of its group: $PY = (5, 5, 5, 10, 10, 10)$.

(b) The residual is $(-2, 0, 2, -2, 0, 2)$ with the squared length $16$. So $s^2 = \frac{16}{4} = 4$ with $4$ degrees of freedom. The weights for the difference are $-\frac13$ three times and $\frac13$ three times, with the squared length $\frac23$. So the interval is $5 \pm 2.78 \cdot 2 \cdot \sqrt{\frac23}$, about from $0.5$ to $9.5$.

(c) Three results of one group leave $2$ degrees of freedom, and the number is $4.30$ in place of $2.78$. One pays more for not knowing $\sigma$. Taking both groups together is right only if both have the same variance, and this was assumed.
:::

:::write next-measurement proof | The next measurement
Take the five heights $1, 3, 2, 5, 4$ at the places $-2, -1, 0, 1, 2$ with the line $y = 3 + 0.8x$ and $s^2 = 1.2$. The errors are independent and normal with the mean $0$ and the same variance $\sigma^2 > 0$. Now the height above the place $3$ is to be measured, with a new independent error of the same kind. The true line is supposed to hold there too.

(a) What does the line say about the height above $3$? What is the variance of this estimate, as a multiple of $\sigma^2$?

(b) Let $V$ be the new result. What is the variance of the difference between $V$ and the height of the fitted line?

(c) Find an interval for $V$, by a method that is right with the chance $0.95$, up to the rounding of the table.

(d) Suppose that one measures $b$ times at each of the five places, always with independent errors of the same kind. Does the length of the interval in (c) tend to $0$ for $b \to \infty$? And that of the interval for the height of the true line above $3$?
+++ hint
Above $x$ the fitted height has the variance $\left(\frac15 + \frac{x^2}{10}\right)\sigma^2$.
+++
(a) $3 + 0.8 \cdot 3 = 5.4$. The variance is $\left(\frac15 + \frac{9}{10}\right)\sigma^2 = 1.1\,\sigma^2$.

(b) The new error is uncorrelated with the old ones. So the variances add up, and the result is $2.1\,\sigma^2$.

(c) The difference, divided by $\sigma\sqrt{2.1}$, is standard normal. It is independent of $s$, because it is made from $PY$ and the new error, and $s$ is made from the residual. So the quotient with $s$ has the $t$ law with $3$ degrees of freedom. The interval is $5.4 \pm 3.18 \cdot \sqrt{1.2 \cdot 2.1}$, about $5.4 \pm 5.0$.

(d) The variance of the fitted height is now $\frac{1.1\,\sigma^2}{b}$. There are $5b - 2$ degrees of freedom, so $\frac{s^2}{\sigma^2}$ has the law of the average of $5b - 2$ squares of independent standard normal variables. By the law of large numbers the chance that $s$ differs from $\sigma$ by more than a given amount tends to $0$ for $b \to \infty$. The number of the table tends to that of the normal law, about $1.96$. So the interval for the true line has a length that tends to $0$, in the same sense. For the difference between $V$ and the fitted height the variance is $\left(1 + \frac{1.1}{b}\right)\sigma^2$, since the new error keeps its variance. So the length of the interval for $V$ tends to about $2 \cdot 1.96\,\sigma$, and not to $0$. (With a small $s$ a single interval can be short by accident.)
:::

:::write counted-by-trace proof | Each result has a share
Let $P$ be the matrix of the orthogonal projection of $\mathbb{R}^n$ onto a subspace $W$ of the dimension $r$, so that $P^{\mathsf T} = P$ and $P^2 = P$. Let $h_i$ be the $i$-th entry on its diagonal.

(a) Show that $h_i$ is the squared length of the $i$-th column of $P$, and that $0 \le h_i \le 1$.

(b) Show that $h_1 + \dots + h_n = r$.

(c) The errors have the mean $0$ and the same variance $\sigma^2$ and are uncorrelated. Show that the $i$-th entry of the residual has the variance $(1 - h_i)\sigma^2$.

(d) What does it mean if $h_i = 1$? Find such a case for a straight line through points.
+++ hint
(a) Compare the diagonal entries of $P$ and of $P^{\mathsf T}P$. (b) The sum of the diagonal entries does not depend on the basis.
+++
(a) $P = P^{\mathsf T}P$, and the $i$-th diagonal entry of $P^{\mathsf T}P$ is the squared length of the $i$-th column. So $h_i = \sum_j P_{ji}^2 \ge P_{ii}^2 = h_i^2$. From $h_i \ge h_i^2$ follows $0 \le h_i \le 1$.

(b) The trace of a matrix is the sum of its eigenvalues, counted with multiplicity. In an orthonormal basis that begins with one of $W$, the map $P$ has a diagonal matrix with $r$ entries $1$ and $n - r$ entries $0$.

(c) The residual is $(I - P)\varepsilon$, and $I - P$ is the projection onto the space perpendicular to $W$. Its $i$-th entry is a sum of the errors whose weights are the $i$-th row of $I - P$. As in (a) the squared length of this row is the diagonal entry $1 - h_i$.

(d) Then the $i$-th entry of the residual is always $0$, and the fit passes through the $i$-th result, whatever it is. This happens for a line if all other places are equal and only this one is different: for the places $0, 0, 0, 4$ only the last result decides how high the line is above $4$. *Such a result cannot be checked by the others.*
:::
